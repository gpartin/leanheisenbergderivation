import LeanHeisenbergDerivation
import Mathlib.Util.AssertNoSorry

open Lean Elab Command

#check LeanDirac.substrate_action
#check LeanEinstein.Stage1.equations_of_motion
#check LeanEinstein.Stage1.incident_is_native
#check LeanEinstein.spring_empty_force_pair
#check LeanDirac.c19_second_moment_isotropic
#check C19Heisenberg.spring_derivative
#check C19Heisenberg.unit_slope_iff
#check C19Heisenberg.commutator
#check C19Heisenberg.spike_response

/- Check every declaration in every imported local module, including helpers. -/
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

#print axioms C19Heisenberg.spring_derivative
#print axioms C19Heisenberg.response_affine
#print axioms C19Heisenberg.commutator
#print axioms C19Heisenberg.spike_response
