import Lean

/-!
`exact_reverting e` closes a goal by the exact term `e` after reverting the
whole local context, so the type of `e` is compared against the full
statement of the theorem being proved.
-/

open Lean Elab Tactic Meta

/-- Revert every hypothesis of the goal, then close it with `exact e`, so
`e`'s type is compared against the theorem's full ∀-type. -/
elab "exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let fvars ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isAuxDecl || d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars
  replaceMainGoal [g']
  evalTactic (← `(tactic| exact $e))
