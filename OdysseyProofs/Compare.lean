import Lean

open Lean Meta Elab Command

/-- Verify both dependent types and every axiom used in either compiled proof. -/
elab "audit_level " game:ident " against " reference:ident : command => liftTermElabM do
  let lhs ← getConstInfo game.getId
  let rhs ← getConstInfo reference.getId
  unless ← isDefEq lhs.type rhs.type do
    throwError "Standalone proof {rhs.name} has a different statement from {lhs.name}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [lhs.name, rhs.name] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unapproved axiom {axiomName} in {name}"
