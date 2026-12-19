import Proofs
import Specs
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

open Lean

/-- Only these standard kernel axioms are permitted in the specification/proof TCB. -/
def allowedAxioms : NameSet :=
  ({} : NameSet).insert `propext |>.insert `Classical.choice |>.insert `Quot.sound

/-- Strip Lean's `_private.<module>.0` encoding for namespace checks and diagnostics. -/
def userName (declName : Name) : Name :=
  if isPrivateName declName then privateToUserName declName else declName

/-- The private-user namespace of an auxiliary declaration's parent (if any). -/
def baseName? (declName : Name) : Option Name :=
  match declName with
  | .str parent _ => some (userName parent)
  | .num parent _ => some (userName parent)
  | .anonymous => none

/-- Select by defining module, not just raw name: private declarations have mangled names. -/
def isAuditedDeclaration (env : Environment) (declName : Name) : Bool :=
  match env.getModuleIdxFor? declName with
  | none => false
  | some moduleIdx =>
      match env.header.moduleNames[moduleIdx.toNat]? with
      | some moduleName =>
          (moduleName == `Proofs || moduleName == `Specs ||
            Name.isPrefixOf `Proofs moduleName || Name.isPrefixOf `Specs moduleName) &&
          (Name.isPrefixOf `VSqlite.Proofs (userName declName) ||
            Name.isPrefixOf `VSqlite.Specs (userName declName) ||
            (baseName? declName).any fun parent =>
              Name.isPrefixOf `VSqlite.Proofs parent || Name.isPrefixOf `VSqlite.Specs parent)
      | none => false

run_meta do
  let env ← getEnv
  for root in #[`Proofs, `Specs] do
    unless (env.getModuleIdx? root).isSome do
      throwError "Axiom audit did not import the required `{root}` library root"

  let declarations := env.constants.map₁.fold (init := #[]) fun names declName _ =>
    if isAuditedDeclaration env declName then names.push declName else names
  let declarations := declarations.qsort Name.lt

  if declarations.isEmpty then
    throwError "Axiom audit found no declarations; refusing an empty verification result"

  let mut violations : Array (Name × Array Name) := #[]
  for declName in declarations do
    let axioms ← Lean.collectAxioms declName
    let nonStandard := axioms.filter fun axiomName => !allowedAxioms.contains axiomName
    unless nonStandard.isEmpty do
      violations := violations.push (declName, nonStandard)

  let nonStandardCount := violations.foldl (init := 0) fun count (_, axioms) => count + axioms.size
  IO.println s!"AXIOM_AUDIT: {declarations.size} declarations checked, {nonStandardCount} non-standard axioms"
  IO.println "AXIOM_AUDIT_WHITELIST: propext, Classical.choice, Quot.sound"
  unless violations.isEmpty do
    for (declName, axioms) in violations do
      IO.eprintln s!"AXIOM_AUDIT_VIOLATION: {userName declName} ({declName}) depends on: {String.intercalate ", " (axioms.toList.map toString)}"
    throwError "Axiom audit failed: {violations.size} declaration(s) depend on non-standard axioms"
  IO.println "Axiom audit passed: all transitive dependencies are in the kernel-only whitelist."
