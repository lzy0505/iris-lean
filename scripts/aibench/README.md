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

The baseline arm (`arms/base`) gives codex the sorried checkout and a `./lean-check` command. Whether the
comparison is fair (stop rule, hidden proofs, accounting) is examined in "Fairness audit" below.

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

## Fairness audit of the benchmark (2027-01-01)

What was checked, and what came out:

| question | finding |
|---|---|
| Can an agent read the hidden proofs? | No access in any logged command: all commands of the baseline run, the final run and two held-out runs (about 14 000) were scanned for the original checkout, `tasks.json` (holds the reference proofs), git history, other workspaces, result directories, session logs, parent directories and the web. |
| Does the prompt context of the AI mode use hidden proofs? | No. The declaration index is built from the sorried tree (no task has a proof body in it); "uses in proofs" features see only the proofs that stay in the tree, which the baseline can read as well. The ranker weights were fitted on the 100 dev tasks. |
| Same model, effort, sandbox, time limit, final check? | Yes (`gpt-6.2-sol`, effort high, from the codex configuration; `run.py` now records both in every result and takes `--model`/`--effort`). |
| Is all harness time counted? | Yes: workspace and prompt preparation (context pack, engine start) and the check of the final proof are part of the wall time of both arms. One-time setup (index, building Bubble and `ipx`) is not. |
| Are accepted proofs real proofs? | Yes. `realcheck.py` re-checks every accepted proof in the original library (all other proofs present, no `sorry`): baseline 860 of 860, AI mode full run 863 of 863, held-out run 300 of 300. |
| **Stop rule** | Unequal: the AI mode's session is ended when the tool has a verified proof, the baseline went on to write a closing message (2.8 s, 5.4 % of its wall time in old logs). Fixed below: arm `bs` is the baseline with the same rule (the harness watches the file and ends the session when it verifies). |
| **Token log of a killed session** | In about 1 % of AI-mode sessions the log lacked the usage of the last model call (8 of 863; 4 of them had no usage at all and were left out of the averages): about 0.2 % of the tokens. `run.py` now counts a missing call like the last recorded one (`imputed_calls`). |
| Rate limits, time of day | The full runs of the two arms were not concurrent and only the baseline had rate-limit errors. Already handled by the paired concurrent runs; the comparison below is another one. |

Four arms at the same time on 120 fresh held-out tasks (never used before; every arm solved all of them),
per task; reductions against the original baseline with 95 % paired bootstrap intervals (`fairstats.py`):

| arm | wall s | cost units | wall reduction | cost reduction |
|---|---|---|---|---|
| `base` (original baseline) | 48.0 | 59.1k | | |
| `bs` = `base` + same stop rule | 47.7 | 56.1k | 0.7 % [−5.1, 6.3] | 5.2 % [−0.6, 10.6] |
| `bsc` = `bs` + the AI mode's prompt context (proof state, tactic cheat sheet, context pack) | 39.5 | 45.5k | 17.7 % [11.7, 23.5] | 23.1 % [16.5, 29.1] |
| `h8` (AI mode) | 23.5 | 23.0k | 51.0 % [45.5, 56.4] | 61.2 % [57.7, 64.5] |

| comparison | tasks | wall reduction | cost reduction |
|---|---|---|---|
| `h8` vs `bs` (same stop rule), all tasks | 119 | 50.7 % [45.0, 56.2] | 59.0 % [55.8, 62.2] |
| `h8` vs `bs`, tasks without rate-limit errors | 94 | 55.6 % [49.7, 61.4] | 58.8 % [55.3, 62.4] |
| `h8` vs `bsc` (same stop rule and same prompt context), without rate-limit errors | 89 | 47.0 % [40.6, 52.9] | 49.9 % [44.8, 54.4] |

So the stop rule does not change the result (its effect is not measurable), the 50 % holds against the
baseline under equal conditions, and of the gain about 15-20 points come from what the prompt contains
and the rest from the proof tool. Against a baseline that is handed the same context the reduction is
just under 50 %.

## Proofs of similar theorems (arms `h10`, `bsl`): the leave-one-out rule

In the benchmark every proof is hidden. Under a leave-one-out rule (only the proof asked for is hidden)
an agent can look at how similar theorems are proved:

* `bsl` = `bs` with a directory `ref/`: the sources with all other proofs put back (`simproofs.py`).
* `h10` = `h8` with the statements and proofs of the three most similar theorems in the prompt
  (similarity: idf-weighted overlap of statement tokens, name parts, same file; weights fixed a priori).
  Without AI, on the dev tasks: the three proofs contain 50 % of the lemma-like names of the reference
  proof (three random proofs: 11 %).

Four arms at the same time on the other 121 unused held-out tasks (all solved by every arm), per task:

| arm | wall s | cost units | model calls |
|---|---|---|---|
| `bs` (all proofs hidden) | 49.6 | 50.1k | 7.2 |
| `bsl` (other proofs readable) | 39.5 | 33.3k | 5.0 |
| `h8` (all proofs hidden) | 28.0 | 21.8k | 3.1 |
| `h10` (three similar proofs shown) | 26.2 | 19.0k | 2.4 |

| comparison | wall reduction | cost reduction |
|---|---|---|
| `h10` vs `h8`: what the shown proofs add | 6.6 % [−5.2, 17.0] | 12.9 % [5.8, 19.6] |
| `bsl` vs `bs`: what readable proofs give the baseline | 20.3 % [13.3, 26.7] | 33.5 % [27.4, 39.3] |
| `h10` vs `bsl`: both under the leave-one-out rule | 33.7 % [23.8, 43.1] | 42.9 % [36.5, 48.1] |
| `h8` vs `bs`: both with all proofs hidden (as above) | 43.5 % [36.6, 50.4] | 56.4 % [52.1, 60.2] |

With the similar proofs the AI mode writes 31 % fewer output tokens, has 31 % fewer failed checks and 22 %
fewer model calls, and its first script is accepted in 60 % of the tasks instead of 44 %. This is the
first addition since `h7` with a measurable effect on cost; on wall time it is not distinguishable from
zero in this run, which had rate-limit errors in a third of the sessions of every arm (on the 59 pairs
without them: wall 24.0 % [13.5, 35.3], cost 14.4 % [5.6, 23.4]).

The baseline gains more from visible proofs than the AI mode (every `bsl` session read `ref/`, 2.8
commands per task), so under the leave-one-out rule the AI mode's advantage is smaller: a third less
wall time and 43 % less cost, not a half. `h10` is not the default because it changes what the benchmark
hides; it is the arm to use when other proofs may be shown.

## Another model: Claude Sonnet 5.6 through Claude Code subagents (2027-01-01)

Does the gain carry over to a different model and agent harness?  `bs` (baseline with the same stop rule)
and `h8` (AI mode), 40 held-out tasks (the first 40 of the fairness run), one session per task and arm,
both arms of a task at the same time.

**Harness.**  The Claude Code binary refuses headless runs started from inside an app session, so the model
runs as a subagent of the operator session (`--agent sub`, see `agents.Sub`): `run.py` prepares the
workspace, applies its usual stop rule and final check; the subagent is told to read the arm's prompt from
a file and to work in the workspace; wall time and tokens are taken from the subagent's transcript
(`subusage.py`: from the prompt to the stop time, model calls completed by then).  Consequences that differ
from the codex runs:

- Every model call carries the subagent's own context (system prompt, tool definitions, session context):
  29k input tokens on the first call of a session before the task is even read, in both arms.  Cost units
  therefore have a floor of roughly 30k per session that neither arm controls.  (Cache writes are counted
  as uncached input.)
- Reading the prompt file is one extra model call in both arms.
- The subagent is not sandboxed; it is told to stay inside the workspace, and `subusage.py` lists every
  tool call that names a path outside it: none in 80 sessions.

| | solved | wall s | cost units | model calls | output tokens |
|---|---|---|---|---|---|
| `bs`, mean over the 39 tasks both solved | 39/40 | 39.2 | 63.5k | 5.0 | 1983 |
| `h8`, mean | 40/40 | 27.6 | 62.4k | 4.3 | 1597 |
| reduction [95 % paired bootstrap] | | 29.6 % [1.6, 67.9] | 1.6 % [-20.6, 19.1] | 14 % [-13, 37] | 20 % [-20, 51] |
| `bs`, median | | 13.8 | 52.7k | 4 | 1458 |
| `h8`, median | | 7.0 | 38.9k | 2 | 599 |
| tasks where `h8` is lower | | 35 of 39 | 30 of 39 | 28 of 39 | 36 of 39 |

- **Wall time:** the AI mode is faster on 35 of 39 tasks and halves the median, but the mean reduction is
  30 % with an interval from 2 % to 68 %.  One task (`heaplangEH_partial_adequate_inv_eq`) took about ten
  minutes in both arms (586 s and 16 calls with `bs`, 623 s and 35 calls with `h8`) and carries 38 % of the
  baseline's total time; without it (a post hoc cut) the means are 24.8 s and 11.9 s, a 52 % reduction.
- **Cost:** no reduction that this sample can show.  The harness floor is more than half of a typical
  session's cost in both arms (uncached input per session: 30.0k `bs`, 32.4k `h8`), and the AI mode's
  prompt is larger (19 kB against 1.2 kB).  At the median the cost is 26 % lower.
- **Solved:** the AI mode solved all 40.  The baseline's one failure is the subagent's own (a shell command
  that never wrote the file, reported as success).
- 22 of 40 AI-mode sessions were done with the first script (two model calls: read the prompt, run `./ip`).
- All 79 accepted proofs are valid in the original library (`realcheck.py`).

So with this model the direction holds (faster on nine tasks in ten, fewer calls, fewer output tokens), but
the 50 % reduction of the codex runs is not reproduced on the means: wall time is 30 % lower with a wide
interval, cost is unchanged under this harness.  The sample is 40 tasks and one run per arm.

Sonnet 5.6 is not a weaker model on this benchmark.  The same 39 tasks in the codex fairness run
(`gpt-6.2-sol`, high effort; a different harness, so only a rough comparison):

| mean (median) | wall s | cost units | model calls |
|---|---|---|---|
| codex `bs` | 52.7 (44.3) | 58.2k (47.7k) | 8.1 |
| codex `h8` | 23.0 (12.9) | 22.5k (14.1k) | 3.3 |
| Sonnet `bs` | 39.2 (13.8) | 63.5k (52.7k) | 5.0 |
| Sonnet `h8` | 27.6 (7.0) | 62.4k (38.9k) | 4.3 |

The Sonnet baseline is already much faster than the codex baseline on the typical task, which leaves the
AI mode less time to save; its cost is held up by the harness floor.

The run with a weaker codex model (`gpt-5.6-luna`, 60 tasks) hit the usage limit of the codex account before any
task finished; its two-task smoke test showed only that the model works in both arms and is far slower
(`bi_rtc_right`: `bs` 114 s, `h8` 71 s; `wpi_step`: `bs` gave up after 51 s, `h8` solved it in 585 s).

**A rule of the final check that was wrong.**  Two baseline sessions of this run were first rejected with
"prefix changed": the proof started on the line after `:=`, which removed the blank that follows `:=` in
the sorried file.  `run.verify` now ignores blanks lost before a hole; the two sessions were replayed with
the stop rule (`subreverify.py`) and count as solved above.  The full codex baseline had two rejections
with that reason; one of them is accepted under the corrected rule (baseline 861 of 863 instead of 860),
the other still is not.  No AI-mode run is affected (the tool writes the proof itself).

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
| `arms/bs`, `arms/bsc` | baseline with the AI mode's stop rule; the same plus its prompt context |
| `arms/h10`, `arms/bsl`, `simproofs.py` | leave-one-out rule: AI mode with proofs of similar theorems; baseline with the other proofs readable |
| `realcheck.py`, `fairstats.py` | accepted proofs re-checked in the original library; several concurrent arms compared with intervals |
| `agents.py` | agent back ends: `codex` (default), `agy` (untested), `sub` (Claude Code subagents driven by the operator session) |
| `subwait.py`, `subbatch.py`, `subusage.py`, `subreverify.py` | the `sub` back end: per-task waiter, batch start/finish, usage and wall time from subagent transcripts, replay of rejected sessions under a corrected check |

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

Fairness run (four arms at once; any subset works) and the check of accepted proofs in the original library:

       for a in base bs bsc h8; do python3 run.py --arm $a --tree <tree> --out results/fair_$a --ids ids.txt --jobs 3 & done; wait
       python3 fairstats.py results/fair_base results/fair_bs results/fair_bsc results/fair_h8 [--no429]
       python3 realcheck.py <tree> <original checkout, built> results/fair_h8 results/fair_base

Leave-one-out rule: the same with the arms `bs bsl h8 h10`.  Another model: add `--model NAME [--effort E]`.

Claude Code subagents as the agent (run from a Claude Code session; `T` = that session's `subagents/`
transcript directory): per batch of tasks,

       python3 subbatch.py start <tree> results/son batch.txt bs h8     # prints ARM OUTDIR WORKSPACE per task
       # spawn one subagent per line: "Read OUTDIR/prompt.txt and carry out the task; the workspace is WORKSPACE; ..."
       python3 subbatch.py finish results/son batch.txt T bs h8         # after all subagents returned
       python3 subreverify.py <tree> T results/son_bs                   # only for runs made before the check was corrected
       python3 fairstats.py results/son_bs results/son_h8

The hints A/B is the same with `--arm h9` in place of `n1`; `python3 hinteval.py <tree> results/ab_h8`
replays the failed checks of a run with the hints on (no AI).
