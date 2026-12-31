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

## A notation specialised for AI and separation logic (arm `n1`): built and A/B-tested

The measurements above bound the gain of a new notation at a few percent. This section is the test of that
prediction: the notation was built in full and compared with the current mode (`h8`) by codex runs.

### Design

Three steps replace the bookkeeping of a separation-logic proof (introduction, destructuring patterns,
`□`/pure/spatial sorting, modality elimination, the order of resources). The engine expands them into plain
proof-mode tactics, so final proofs contain no new syntax and compile as fast as before
(`aipm/AiPM/Flow.lean` is syntax only; the semantics is in `ipx/IpX.lean`).

| step | meaning | expands to |
|---|---|---|
| `use T : R… as N…` | apply lemma/hypothesis `T` to the goal, spending the hypotheses `R…` on its premises; with `as`, the remaining goal is introduced and `N…` name what that adds | `iapply T $$ R…` (resources also tried in other orders or as one group when the error is about them; `wp_apply` on WP goals), then intro lines |
| `get T : R… as N…` | the same, but the conclusion of `T` is added to the context; `get H as a b` destructs `H` | `icases`/`ihave … := T $$ R…`, or `imod` when the result is under a modality the goal can eliminate |
| `flat N…` | introduce the goal (∀, →, -∗) | `iintro …` |

* **Names without patterns.** `N…` are plain identifiers in order of appearance, for variables, pure facts and
  hypotheses alike; there is no `%`, `#` or `⟨⟩`. Their number selects how far to destruct: the shallowest
  reading in which every piece has a name (also through definitions, by `iunfold`). Pure pieces go to the Lean
  context and persistent ones to the persistent context automatically. When the names fit no reading the
  error lists the pieces.
* **Flat start state.** The goal is introduced and destructed completely before the first step (`H1`…,
  `h1`…, binder names for variables), and the prompt shows that state. A script that starts with its own
  introduction, or that fails and names none of the introduced hypotheses, runs on the goal as stated.
* **Resource flow in error messages.** The engine tracks per goal which hypotheses disappeared at which
  line; a later use reports "hypothesis `H` is not in the context of this goal any more: L5 `…` used it up or
  gave it to another goal".
* Classic tactics remain available and can be mixed with the steps.

### Checks without AI

`flowtrans.py` rewrites the reference proofs mechanically into the three steps (2813 lines in 808 proofs);
`IPX_NOENTER=1 IPX_FLOW=1 TRANS=1 refcheckx.py` runs them: 753 of the 808 translated proofs are accepted
(the rest are mostly translation artefacts, e.g. a shallow pattern rewritten as too few names). The control
path is unchanged (863 of 863 reference proofs accepted by the engine, 856 by the final check, as before).

### Result: the notation is slower and costlier than the current mode

Paired codex runs, both arms at the same time on the same tasks, per task solved by both
(`abstats.py`; 95 % bootstrap interval of the paired difference; cost units as above):

| run | arm | solved | wall s | cost units | failed checks | model calls | tool time s | first script accepted |
|---|---|---|---|---|---|---|---|---|
| dev, first version (98 pairs) | `h8` | 100/100 | 30.5 | 25.0k | 2.21 | 3.89 | 2.6 | 43 % |
| | `n1` | 98/100 | 33.9 | 29.4k | 2.38 | 4.58 | 4.0 | 37 % |
| dev, after fixes (100 pairs) | `h8` | 100/100 | 25.4 | 25.2k | 1.98 | 3.80 | 1.6 | 40 % |
| | `n1` | 100/100 | 31.1 | 30.6k | 2.66 | 4.78 | 3.1 | 35 % |
| **held-out (299 pairs)** | `h8` | 300/300 | 30.9 | 26.6k | 2.24 | 4.03 | 2.1 | 38 % |
| | `n1` | 300/300 | 34.0 | 28.4k | 2.28 | 4.22 | 3.5 | 32 % |

Held-out differences `n1` − `h8`: wall +3.2 s (+10 %, interval [+0.4, +6.2]), cost +1.8k (+7 %,
[−0.1k, +3.8k]), tool time +1.4 s [+0.7, +2.2]; failed checks and model calls do not differ
(+0.04 [−0.22, +0.30], +0.19 [−0.19, +0.56]). On the 188 pairs in which neither run hit a rate limit:
wall +17 % [+1.0 s, +7.9 s], cost +11 % [+0.1k, +5.7k]. The 300 held-out tasks are a random sample of the
613 test tasks, run once, after all changes to the notation (one pair is left out: an infrastructure
failure in the control run); the two dev failures of the first version were
a harness bug (fixed), not unsolved proofs.

What the logs show (second dev run, 100 tasks):

* The model takes the notation up without trouble: it uses the new steps in 83 % of the tasks (16 % of all
  script lines), and first scripts are shorter (188 vs 234 characters, 7.1 vs 9.6 lines).
* It does not get more right: the first script is accepted in 35 % of the tasks against 40 %, and there are
  2.66 failed checks per task against 1.98. Winning scripts are not shorter (473 vs 420 characters).
* The new steps fail for the same reasons as the lines they replace: of 58 failures on a `use`/`get`/`flat`
  line, 14 are a lemma that does not match the goal, 13 an unknown name, 12 a premise of another form;
  only 10 are names that fit no reading.
* What the tool hides, the model has to look up: checks that only display the state (a partial script, no
  error) go from 0.06 to 0.27 per task, and names used in classic lines that do not exist from 11 to 23
  (tool-given names such as `H1` versus the model's own habit).
* The engine does more work per check (name-count search, resource orders): 3.1 s tool time per task
  against 1.6 s, after two rounds of optimisation.

Conclusion: the notation does not pay. On held-out tasks it needs as many attempts as the current mode and
is about 10 % slower, most of it engine time for the naming search and the rest a lower first-script
acceptance. The model writes proof-mode patterns reliably; taking them away removes little text and makes
the state after each step less predictable for it. `n1` stays in the repository as a measured negative
result; `h8` remains the proof mode to use.

## Hints for a failing apply step (arm `h9`): lemma suggestions and mismatch explanations, A/B-tested

Two additions to the failure report of the current mode (`h8`), both in `ipx/IpX.lean` and switched on by
the request field `hints` (`"s"`, `"e"`; env `IPX_HINTS` for the no-AI tools). Nothing in them knows
particular lemmas or connectives beyond entailment, wand, ∀ and the list of modalities.

* **Lemmas that apply to the goal** (`s`). When `iapply`/`iexact`/`wp_apply T` fails because `T` does not
  fit the goal or does not exist, the report lists up to four library lemmas that do apply at that line.
  A discrimination tree of the conclusions of all project lemmas usable at the task (built on first use,
  about 4000 entries) gives the candidates; a candidate is shown when `iapply` really accepts it and it
  covers at least half of the goal's project-specific symbols. Also listed: lemmas after which the failing
  step itself applies (`[after iapply wpi_bind this step applies]`), lemmas that conclude the goal under a
  modality (`⊢ |==> steps_lb 0` for the goal `steps_lb 0`), and, on program goals, lemmas about a subterm
  that `wp_apply` accepts.
* **Where lemma and goal differ** (`e`). The conclusion of `T` is compared with the goal, and each premise
  with the hypothesis given for it, the way the proof mode's instances do (no unfolding); the report names
  the first subterm that differs and the connectives around it. Special cases: the two are equal by
  definition (the report names the definition; when unfolding it alone makes the step work, the tool
  inserts `iunfold d` / `iunfold d at H` itself), a leading modality on one side only, a hypothesis that
  fits another premise, one hypothesis given for a `∗` premise.

Example: `ihave #Hlb := lb_own_get γ (DFrac.own 1) n $$ Hauth` fails with an `IntoWand` error; the report
adds "`Hauth` does not fit premise 1 …: the premise has `γ ↪●MN n`, `Hauth` has `iOwn γ (●MN n)` — these are
equal by definition, but the proof mode does not unfold definitions when it matches (`iunfold
Iris.MonoNat.auth_own` …)".

### Without AI (`hinteval.py`: failed checks logged by three dev runs of `h8`, replayed)

| | |
|---|---|
| failed checks replayed | 652 |
| first error on an apply-like step | 244 (37 %) |
| with an explanation | 52 (8 %) |
| with lemma suggestions | 13 (2 %); in 6 a suggested lemma is one the winning script went on to use |
| accepted now (definition unfolded by the tool) | 7 (1 %) |
| engine time per check | 960 ms → 985 ms |

Suggesting lemmas at every failing step, not only apply steps (`hints` with `a`), was measured on 420 failed
checks and left off: suggestions for 47, a lemma the winning script later used in 6, +190 ms per check.

Why the reach is small: of the 383 lemmas that winning scripts contain and first scripts did not, 30 % are
applied to a proof-mode goal; 35 % are used in Lean-level steps, 14 % in rewrites, 14 % forward on
hypotheses. And the failing line is where the script stops, which is usually not the line where the
missing lemma is needed.

### With AI

Paired codex runs of `h8` and `h9` at the same time on the same tasks, per task solved by both (`abstats.py`):

| run | arm | solved | wall s | cost units | failed checks | model calls | first script accepted |
|---|---|---|---|---|---|---|---|
| dev (100 pairs; before the automatic unfold) | `h8` | 100/100 | 30.0 | 27.4k | 2.32 | 4.26 | 33 % |
| | `h9` | 100/100 | 30.7 | 26.3k | 2.23 | 4.08 | 38 % |
| **held-out (299 pairs)** | `h8` | 300/300 | 31.3 | 25.7k | 2.05 | 3.73 | 42 % |
| | `h9` | 300/300 | 32.8 | 27.2k | 2.18 | 3.96 | 43 % |

Held-out differences `h9` − `h8` with 95 % bootstrap intervals: wall +1.5 s [−0.9, +4.0], cost +1.5k
[−0.5k, +3.8k], failed checks +0.13 [−0.10, +0.36], model calls +0.23 [−0.07, +0.56]; none is
distinguishable from zero, and the dev run points the other way on cost. The held-out tasks are the 300 of
the notation A/B, used for no tuning; one pair is left out for an infrastructure failure.

Why there is no gain:

* The hints are rare. On held-out a hint appears in 42 of 652 failed checks (6 %; 38 explanations, 7 with
  suggestions), in 33 of 300 tasks; the tool unfolded a definition by itself in 4 checks.
* The model repairs this class of error alone. In the control dev runs, a failure on which a hint would
  have been shown is gone at the next check in 46 of 47 cases; with the hint shown, in 24 of 32. The
  hinted failures that stay are the ones where the model keeps the same lemma and tries to make it fit.
* Tool time is the one difference that is distinguishable from zero: +0.8 s per task [+0.2, +1.6] on
  held-out (2.1 s → 2.8 s). The replay puts the hint computation itself at +25 ms per failed check, so
  most of this is not explained by it (more failed checks account for about 0.15 s; the rest was not
  traced).

Conclusion: lemma suggestions and mismatch explanations at the failing step do not move the benchmark;
`h9` is kept as a measured result and `h8` stays the default. What limits the suggestions is not the
matching (a suggested lemma was one the proof later used in about half of the cases where suggestions
appeared in the replay) but how seldom the failing line is the place where a lemma is missing.

## Layout

| file | purpose |
|---|---|
| `mkbench.py`, `Extract.lean` | build the sorried tree and `tasks.json` |
| `run.py`, `posthoc.py`, `stats.py` | run an arm with codex, verify, summarise |
| `arms/` | prompts and hooks (`base`, intermediate designs `h1`-`h6`, measured final `h7`; `h8` = `h7` + multi-error wording; `h9`, `n1`: see above) |
| `ipx/` | the stepwise engine (Lean) |
| `ip.py`, `iplib.py`, `ipsearch.py` | the `./ip` tool |
| `ctxindex.py`, `ctxpack.py` | declaration index and context ranking (weights fitted on 100 dev tasks only) |
| `replay.py`, `refcheckx.py`, `trycand.py` | no-AI regression checks: replay logged scripts, check all reference proofs |
| `sketcheval.py`, `normprobe.py`, `aipm/` | notation experiments (no AI): lemma-list sketches; tool-introduced flat context; `aipm/AiPM/Flow.lean`: syntax of `use`/`get`/`flat` |
| `arms/n1`, `flowtrans.py`, `abstats.py` | the notation arm, the translator of reference proofs into it, paired comparison of two runs |
| `arms/h9`, `hinteval.py` | `h8` + hints for failing apply steps; no-AI replay of logged failures with the hints on |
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

The notation A/B: copy `aipm/` to `<tree>/AiPM` and build it there, then run both arms at the same time on
the same ids and compare them pairwise:

       python3 run.py --arm h8 --tree <tree> --out results/ab_h8 --ids ids.txt --jobs 5 &
       python3 run.py --arm n1 --tree <tree> --out results/ab_n1 --ids ids.txt --jobs 5 &
       python3 abstats.py results/ab_h8 results/ab_n1            # add --no429 to drop rate-limited tasks
       IPX_NOENTER=1 IPX_FLOW=1 TRANS=1 python3 refcheckx.py <tree> 16 out.json   # translated reference proofs

The hints A/B is the same with `--arm h9` in place of `n1`; `python3 hinteval.py <tree> results/ab_h8`
replays the failed checks of a run with the hints on (no AI).
