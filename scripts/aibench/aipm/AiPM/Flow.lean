/-
Syntax of the flow steps. They have no elaborator of their own: the proof tool (`ipx`) runs them and
writes the plain IPM tactics they stand for into the proof.

  use T : R… as N…     apply lemma/hypothesis `T` to the goal, spending the hypotheses `R…` on its premises
                        (the tool matches them); the first remaining goal is introduced and destructed
                        completely, `N…` naming the new variables and hypotheses in order of appearance
  get T : R… as N…     obtain the conclusion of `T` from `R…` (eliminating its modality when the goal
                        allows it) and destruct it completely, `N…` naming the pieces in order
  flat N…              introduce the goal and destruct what it introduces completely, `N…` naming the
                        pieces in order
-/
module

public meta import Lean
public meta import Iris.ProofMode

public meta section

namespace AiPM

open Lean Elab Tactic

declare_syntax_cat flowRes
syntax ident : flowRes
syntax "%" term:max : flowRes
syntax "[" ("-")? (colGt ppSpace frameIdent)* (" //")? " ]" : flowRes
syntax "[>" ("-")? (colGt ppSpace frameIdent)* (" //")? " ]" : flowRes
syntax "[#" (colGt ppSpace frameIdent)* (" //")? " ]" : flowRes
syntax "[" "$" "]" : flowRes
syntax "[>" "$" "]" : flowRes
syntax "[#" "$" "]" : flowRes

syntax (name := flowUse) &"use " term (" : " (colGt flowRes)+)? (" as " (colGt binderIdent)+)? : tactic
syntax (name := flowGet) &"get " term (" : " (colGt flowRes)+)? (" as " (colGt binderIdent)+)? : tactic

syntax (name := flowFlat) &"flat" (colGt ppSpace binderIdent)* : tactic

@[tactic flowUse, tactic flowGet, tactic flowFlat]
meta def evalFlow : Tactic := fun stx =>
  throwErrorAt stx "`use`/`get`/`flat` steps are only available as steps of the script itself or of a `·` block (not inside `have … := by`, `case … =>`, `<;>`)"

end AiPM
