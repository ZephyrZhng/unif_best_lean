module

import Lean
import UnifBest

/-!
Check the transitive axioms of declarations in every project module imported
by UnifBest. Checking module membership also covers private definitions and
lemmas declared outside the main namespace. Auditing a proposition checks its
definition only. A proof is a separate declaration.
-/

open Lean

#check (UnifBest.CapacityStatement : Prop)
#check (UnifBest.moment_theorem : UnifBest.MomentStatement)
#print axioms UnifBest.moment_theorem
#print axioms UnifBest.entropy_sharp
#print axioms UnifBest.IsNoise.plateau_flat
#print axioms UnifBest.Plateau.counterexample
#check (UnifBest.RegularityStatement : Prop)

run_elab do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let header := (← getEnv).header
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`UnifBest).isPrefixOf mod then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on {ax}"
        checked := checked + 1
  if checked == 0 then
    throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} declarations."
