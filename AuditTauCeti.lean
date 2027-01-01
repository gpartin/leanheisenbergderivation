import LeanHeisenbergDerivation.TauCetiComparison
import Mathlib.Util.AssertNoSorry

open Lean Elab Command

/- Tau Ceti and Physlib have an overlapping imported LinearPMap declaration.
   Audit this independent comparison in a fresh Lean process; the original
   Physlib audit remains unchanged. Both use the same pinned action. -/
run_cmd do
  let env ← getEnv
  for h : idx in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[idx]
    if (`LeanHeisenbergDerivation).isPrefixOf mod then
      let decls := env.header.moduleData[idx]!.constNames
      for n in decls do
        unless (env.find? n).isSome do throwError "missing declaration {n}"
        for ax in (← Lean.collectAxioms n) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{n} depends on unapproved axiom {ax}"
      logInfo m!"AUDITED_MODULE {mod}"

#check C19Heisenberg.TauCetiComparison.compressed_formalAdjoint
#print axioms C19Heisenberg.TauCetiComparison.compressed_formalAdjoint
#check C19Heisenberg.TauCetiComparison.composed_image
#print axioms C19Heisenberg.TauCetiComparison.composed_image
#check C19Heisenberg.TauCetiComparison.commutator_expectation
#print axioms C19Heisenberg.TauCetiComparison.commutator_expectation
#check C19Heisenberg.TauCetiComparison.mean_inner_eq
#print axioms C19Heisenberg.TauCetiComparison.mean_inner_eq
#check C19Heisenberg.TauCetiComparison.centered_commutator_from_products
#print axioms C19Heisenberg.TauCetiComparison.centered_commutator_from_products
#check C19Heisenberg.TauCetiComparison.teschl_native_bound
#print axioms C19Heisenberg.TauCetiComparison.teschl_native_bound
#check C19Heisenberg.TauCetiComparison.robertson_schrodinger
#print axioms C19Heisenberg.TauCetiComparison.robertson_schrodinger
#check C19Heisenberg.TauCetiComparison.nontrivial_witness
#print axioms C19Heisenberg.TauCetiComparison.nontrivial_witness
