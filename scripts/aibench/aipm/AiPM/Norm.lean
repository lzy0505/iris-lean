/-
`inorm?`: bring a proof-mode goal into flat form and report the script that does it.

Introduces all leading `∀`/`-∗`/`→`, destructs `∗`, `∃`, pure and persistent hypotheses (the
normalisation phase of ISTA-PLV/bubble's `ibubble`, without its simp and search), then prints the
equivalent plain IPM tactics after the marker `INORM_SCRIPT`, one per line.
-/
module

public meta import Bubble

public meta section

namespace AiPM

open Lean Elab Tactic Meta Iris Bubble Bubble.Search

syntax (name := inormTac) "inorm?" : tactic

@[tactic inormTac]
meta def evalINorm : Tactic := fun stx => do
  let (goal, _) ← ProofMode.startProofMode (← getMainGoal)
  goal.withContext do
    let ref ← IO.mkRef (#[] : Array (TSyntax `tactic))
    let obs : NormStepObserver := fun _ _ tac _ _ => ref.modify (·.push tac)
    let (res, remaining) ← normalizeGoalMVar goal 0 80 false {} (some obs)
    let mut lines : Array String := #[]
    for t in ← ref.get do
      lines := lines.push ((← PrettyPrinter.ppTactic t).pretty 100000)
    logInfoAt stx m!"INORM_SCRIPT\n{"\n".intercalate lines.toList}"
    match res with
    | .proved => replaceMainGoal remaining.toList
    | .changed g => replaceMainGoal (g :: remaining.toList)
    | .unchanged => replaceMainGoal (goal :: remaining.toList)

end AiPM
