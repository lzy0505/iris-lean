# aibench: an Iris proof mode front end for AI provers

Tooling to (1) turn every Iris proof of this repository into a benchmark task, (2) measure how an AI
agent (the `codex` CLI) proves them, and (3) an AI-oriented way of driving the Iris proof mode (IPM) that
replaces "edit the file, rebuild, read the errors".

Nothing here changes the library: final proofs are ordinary IPM tactic scripts that compile in the
unmodified files.

## Benchmark

`mkbench.py` replaces the tactic proof of every declaration that uses IPM tactics by `by sorry`
(863 tasks: packages `Iris` and `IrisITree`) in a copy of the repository. A task is solved when the file
with only that proof changed compiles without errors, without `sorry`/axioms in the declaration, and with
all other text unchanged (`run.py`, function `check`).

Metrics per solved task: wall time (harness preparation + agent session + check of the final proof) and
token cost `(input - cached) + 0.1*cached + 8*output`. `stats.py` reports both, also restricted to tasks
without API rate-limit errors (`--no429`).

The baseline arm (`arms/base`) gives codex the sorried checkout and a `./lean-check` command.

## The AI proof mode (arm `h7`)

The agent never edits files. It gets the statement, the proof state at the `sorry`, a short IPM syntax
table and a ranked extract of relevant definitions and lemma statements (`ctxpack.py`), and one tool:

    ./ip <<'EOF'
    iintro H
    first | iapply foo $$ H | iapply bar $$ H
    iframe
    EOF

`ip` sends the script to a resident Lean process (`ipx/IpX.lean`) that has the file elaborated up to the
declaration and runs the script step by step against the goal (0.1-1 s instead of a file build):

* **Self-repairing steps.** Unknown lemma names are replaced by the closest existing one (including the
  Rocq names recorded by `@[rocq_alias]`, and Iris lemmas shadowed by core ones); `iintro x` for `∀`;
  `⊣⊢` lemmas given to `rw`/`irewrite`; missing `unfold`/`imodintro`/`imod H`; `⟨H, _⟩` on `∧`;
  ill-typed side-condition arguments are replaced by `(by rfl/simp/omega/grind)` when that works.
  Every repair is validated by running it and reported back.
* **Choice points.** `first | a | b` backtracks over the rest of the script, so alternatives are tried in
  one call.
* **Finishing.** Goals left at the end of the script or of a `·` block, and failing tails of blocks, are
  closed by `iassumption`/`iframe`/`simp`/`omega`/… or by the proof search `ibubble` of
  [ISTA-PLV/bubble](https://github.com/ISTA-PLV/bubble) (built unmodified against this repository). The
  search is called as `ibubble?`; the script it reports is spliced in, goal permutations are rewritten to
  core tactics, and the result is rechecked in an engine that does not import Bubble.
* **Reports made for the next step.** The innermost failing line with the state before it (also inside
  `have … := by`, `cases … with`), up to three independent errors, why each `first` alternative failed,
  and the statements of the lemmas named in the failing line.
* **Edits instead of rewrites.** `@17!` replaces one step, `@17` everything from a line, `@17+`/`@+`
  insert/append; the tool keeps the script.
* `./ip -s 'inv alloc' 'wp fupd'` searches declarations by name/statement tokens.

When a script proves the goal, the tool writes the (repaired, expanded) proof into the file and the
session is ended.

## Results (codex, `gpt-6.2-sol`, same reasoning effort in both arms, 2026-12-31)

All 863 tasks, per solved task:

| | solved | wall | cost units | tokens | output tokens | check of final proof |
|---|---|---|---|---|---|---|
| baseline (`arms/base`) | 860/863 | 51.1 s (median 42 s) | 59.9k | 267k | 1611 | 105 ms |
| AI proof mode (`arms/h7`) | 863/863 | 23.2 s (median 11 s) | 25.2k | 94k | 595 | 113 ms |
| reduction | | **54.6 %** | **57.9 %** | 64.8 % | 63 % | |

The baseline run had API rate-limit errors (HTTP 429) in 119 tasks, the new run in none; without those
tasks the reductions are 51.8 % (wall) and 57.9 % (cost). A baseline re-run on 120 random test tasks,
executed concurrently with the new arm (no 429 in either), gives 50.3 % (wall) and 53.9 % (cost).

| split | tasks | wall reduction (no-429 tasks) | cost reduction (no-429 tasks) |
|---|---|---|---|
| dev (used to design the mode and fit the context ranker) | 100 | 48.7 % (51.9 %) | 55.3 % (58.2 %) |
| validation (used once, for a prompt A/B) | 150 | 62.6 % (59.9 %) | 63.1 % (62.8 %) |
| test (never looked at) | 613 | 53.8 % (49.8 %) | 57.1 % (56.6 %) |

Ablation on the 120 concurrently measured test tasks: without the `ibubble` finisher (only the cheap
closers) the reductions are 48.8 % (wall) and 51.3 % (cost); with it 50.3 % and 53.9 %.

Notes. 95 % of the tasks are faster than in the baseline; the slowest 10 % of the tasks carry 43 % of the
remaining time and are about as slow as in the baseline (99 s vs 108 s) — these need a lemma or an idea
the model does not find, and single runs of them vary between 10 s and 150 s. One-time setup that is not
part of the per-task time: declaration index (seconds), building Bubble (about a minute), building `ipx`.
Seven tasks (`IrisITree/Effects/*`) have reference proofs that the checker rejects in the sorried tree
(`simp only [h]` of a handler whose proof fields are `sorry` makes Lean report `sorry`); both arms have to
find another proof for them.

## Would a new script notation help? (measurements, codex runs of `arms/h7`)

Where a task's cost goes: output tokens are 19 % of the cost and 51 % of the wall time; script text is
about 40 % of the output tokens. 34 % of the tasks (4 or more model calls) carry 72 % of the wall time; they
are long proofs in which on average 7.5 *different* steps fail one after the other (the same step fails
twice in a row in only 14 % of the cases).

| question | measurement | result |
|---|---|---|
| shorter keywords | exact output-token counts of 60 winning scripts, variants | 1-character keywords: -6 % script tokens (about 1 % wall). `iintro`/`iapply` cost 2 tokens, `imodintro` 3, plain English words 1 |
| no bookkeeping lines (intro, destruct, frame, modality) | same | -25 % script tokens at most (about 5 % wall, 2 % cost); `$$` resource lists: 8 %; non-ASCII symbols: 7 % |
| context introduced and named by the tool (`aipm/`: `inorm?`, Bubble's normaliser) | first scripts | the leading intro lines are 5 % of the script; 19 of 516 first failures are in them |
| decisions-only scripts ("name the lemmas, search does the rest") | `sketcheval.py`: `ibubble` given the lemmas the reference proof names | solves 58 of 863 tasks (6.7 %); without lemmas 17 |
| what fails | 1827 failed checks classified | content, not form: lemma conclusion does not match the goal, premise/argument has another form, definition not unfolded, modality/mask mismatch; syntax 2 %; pattern nesting hardly ever |
| faster tactics | `refcheckx.py` with per-tactic timing | a reference proof elaborates in 94 ms (9.4 ms per tactic): 0.4 % of a task |
| drop a failing step when the rest works (`IPX_SKIP=1`) | `replay.py` on all 2685 logged scripts | 18 more accepted (1 % of the failed ones), +0.1 s engine time per check: off by default |
| keep checking after a failing `have h : T := …` (on) | same | a second error is reported for 5 % (validation set: 11 %) of the failed checks, +0.03 s per check |

Conclusion: with this model the remaining cost is deciding what to do (which lemma, what the state looks
like after a step), not writing it down; a different surface notation is bounded by a few percent.

## Layout

| file | purpose |
|---|---|
| `mkbench.py`, `Extract.lean` | build the sorried tree and `tasks.json` |
| `run.py`, `posthoc.py`, `stats.py` | run an arm with codex, verify, summarise |
| `arms/` | prompts and hooks (`base`, intermediate designs `h1`-`h6`, measured final `h7`; `h8` = `h7` + multi-error wording) |
| `ipx/` | the stepwise engine (Lean) |
| `ip.py`, `iplib.py`, `ipsearch.py` | the `./ip` tool |
| `ctxindex.py`, `ctxpack.py` | declaration index and context ranking (weights fitted on 100 dev tasks only) |
| `replay.py`, `refcheckx.py`, `trycand.py` | no-AI regression checks: replay logged scripts, check all reference proofs |
| `sketcheval.py`, `normprobe.py`, `aipm/` | notation experiments (no AI): lemma-list sketches; tool-introduced flat context |
| `agents.py` | agent back ends: `codex` (default), `agy` (untested) |

## Reproducing

1. Extract the proofs: run `Extract.lean` (`lake env lean --run`) on every source file of `Iris` and
   `IrisITree`, then `mkbench.py <repo> <extract_Iris> <extract_IrisITree> <tree>` writes the sorried copy
   and `<tree>/tasks.json`; build both packages in `<tree>`.
2. For the finisher, copy the `Bubble/` package of ISTA-PLV/bubble next to `Iris/` in `<tree>`, make its
   lakefile require `iris` by path (`../Iris`), set its toolchain to the one of this repository and build.
3. `lake build` in `ipx/` and `iptool/`; `python3 -c "import ctxindex; ctxindex.build('<tree>')"`.
4. Run and compare:

       python3 run.py --arm base --tree <tree> --out results/base --all --jobs 4
       python3 run.py --arm h7   --tree <tree> --out results/h7   --all --jobs 4
       python3 stats.py results/base results/h7 --common

`refcheckx.py <tree>` runs every reference proof through the engine, `replay.py` re-runs the scripts
logged by earlier agent runs (regression checks without AI).
