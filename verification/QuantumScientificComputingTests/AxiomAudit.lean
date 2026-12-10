import QuantumScientificComputing
import Lean.Util.CollectAxioms

/-!
# Compile-time axiom audit for every theorem in the library

Every theorem whose defining module lies in the library is accepted only when
its transitive axiom dependencies are contained in the standard whitelist. The
audit fails the build otherwise.
-/

run_cmd
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let libPrefix : Lean.Name := `QuantumScientificComputing
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    if let .thmInfo _ := info then
      match env.getModuleIdxFor? name with
      | none => pure ()
      | some idx =>
        let mod := env.header.moduleNames[idx.toNat]!
        if libPrefix.isPrefixOf mod then
          audited := audited + 1
          for ax in (← Lean.collectAxioms name) do
            unless allowed.contains ax do
              throwError "Unexpected axiom {ax} in {name}."
  Lean.logInfo m!"Axiom audit passed for {audited} theorems."
