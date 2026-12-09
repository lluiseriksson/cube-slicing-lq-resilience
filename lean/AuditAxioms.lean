import Lean
import CubeSlicingLqResilience

open Lean

def forbiddenAxioms : List Name :=
  [`sorryAx, `Classical.choice, `Lean.ofReduceBool, `Lean.trustCompiler]

def auditModule : MetaM Unit := do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut bad : List (Name × Name) := []
  for (declName, cinfo) in env.constants.map₁.toList do
    if declName.getRoot == `CubeSlicingLqResilience then
      match cinfo with
      | ConstantInfo.thmInfo _ =>
        audited := audited + 1
        let axioms ← Lean.collectAxioms declName
        for ax in axioms do
          if forbiddenAxioms.contains ax then
            bad := (declName, ax) :: bad
      | _ => pure ()
  IO.println s!"LEAN_VERIFIED={bad.isEmpty} (theorems_audited={audited}, zero_bad_axioms={bad.isEmpty})"
  if !bad.isEmpty then
    for (dn, ax) in bad do
      IO.println s!"BAD_AXIOM: {dn} uses {ax}"
    throwError "Axiom audit failed"

#eval auditModule
