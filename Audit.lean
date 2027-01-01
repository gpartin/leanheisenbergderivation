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
#check C19Heisenberg.packetOf
#print axioms C19Heisenberg.packetOf
#check C19Heisenberg.Packet.symmetric
#print axioms C19Heisenberg.Packet.symmetric
#check C19Heisenberg.Packet.heisenberg
#print axioms C19Heisenberg.Packet.heisenberg
#check C19Heisenberg.Packet.spring_eq
#print axioms C19Heisenberg.Packet.spring_eq
#check C19Heisenberg.Packet.native_bound
#print axioms C19Heisenberg.Packet.native_bound
#check C19Heisenberg.bound_limit
#print axioms C19Heisenberg.bound_limit
#check C19Heisenberg.continuum
#print axioms C19Heisenberg.continuum
#check C19Heisenberg.limiting_spreads
#print axioms C19Heisenberg.limiting_spreads
#check C19Heisenberg.cube_long_wave
#print axioms C19Heisenberg.cube_long_wave
#check C19Heisenberg.cube_bound_limit
#print axioms C19Heisenberg.cube_bound_limit
#check C19Heisenberg.momentum_character
#print axioms C19Heisenberg.momentum_character
#check C19Heisenberg.finite_spacing_gap
#print axioms C19Heisenberg.finite_spacing_gap
#check C19Heisenberg.local_bond_identity
#print axioms C19Heisenberg.local_bond_identity
#check C19Heisenberg.native_flux
#print axioms C19Heisenberg.native_flux
#check C19Heisenberg.current_error
#print axioms C19Heisenberg.current_error
#check C19Heisenberg.momentum_error
#print axioms C19Heisenberg.momentum_error
#check C19Heisenberg.scaled_error
#print axioms C19Heisenberg.scaled_error
#check C19Heisenberg.momentum_limit
#print axioms C19Heisenberg.momentum_limit
#check C19Heisenberg.spinor_readings
#print axioms C19Heisenberg.spinor_readings
#check C19Heisenberg.dirac_momentum
#print axioms C19Heisenberg.dirac_momentum
#check C19Heisenberg.electron_gap
#print axioms C19Heisenberg.electron_gap
#check C19Heisenberg.electron_limit
#print axioms C19Heisenberg.electron_limit
#check C19Heisenberg.hamiltonian_limit
#print axioms C19Heisenberg.hamiltonian_limit
#check C19Heisenberg.spectral_error
#print axioms C19Heisenberg.spectral_error
#check C19Heisenberg.spectral_bound
#print axioms C19Heisenberg.spectral_bound
#check C19Heisenberg.same_native_state
#print axioms C19Heisenberg.same_native_state
#check C19Heisenberg.represents_momentum
#print axioms C19Heisenberg.represents_momentum
#check C19Heisenberg.unique_momentum
#print axioms C19Heisenberg.unique_momentum
#check C19Heisenberg.four_component
#print axioms C19Heisenberg.four_component
#check C19Heisenberg.intensity_eq
#print axioms C19Heisenberg.intensity_eq
#check C19Heisenberg.dirac_uncertainty
#print axioms C19Heisenberg.dirac_uncertainty
#check C19Heisenberg.bell_variance
#print axioms C19Heisenberg.bell_variance
#check C19Heisenberg.axial_bound
#print axioms C19Heisenberg.axial_bound
#check C19Heisenberg.bell_long
#print axioms C19Heisenberg.bell_long
#check C19Heisenberg.sharp
#print axioms C19Heisenberg.sharp
#check C19Heisenberg.optimal
#print axioms C19Heisenberg.optimal
#check C19Heisenberg.rest_eq
#print axioms C19Heisenberg.rest_eq
#check C19Heisenberg.dirac_sharp
#print axioms C19Heisenberg.dirac_sharp
#check C19Heisenberg.unique_gain
#print axioms C19Heisenberg.unique_gain
#check C19Heisenberg.current_ambiguity
#print axioms C19Heisenberg.current_ambiguity

#check C19Heisenberg.PhyslibComparison.robertson_schrodinger
#print axioms C19Heisenberg.PhyslibComparison.robertson_schrodinger
#check C19Heisenberg.PhyslibComparison.positive_imported_bound
#print axioms C19Heisenberg.PhyslibComparison.positive_imported_bound

#check C19Heisenberg.PhyslibComparison.nontrivial_witness
#print axioms C19Heisenberg.PhyslibComparison.nontrivial_witness

#check C19Heisenberg.TauCetiComparison.compressed_formalAdjoint
#print axioms C19Heisenberg.TauCetiComparison.compressed_formalAdjoint
#check C19Heisenberg.TauCetiComparison.composed_image
#print axioms C19Heisenberg.TauCetiComparison.composed_image
#check C19Heisenberg.TauCetiComparison.commutator_expectation
#print axioms C19Heisenberg.TauCetiComparison.commutator_expectation
#check C19Heisenberg.TauCetiComparison.teschl_native_bound
#print axioms C19Heisenberg.TauCetiComparison.teschl_native_bound
#check C19Heisenberg.TauCetiComparison.nontrivial_witness
#print axioms C19Heisenberg.TauCetiComparison.nontrivial_witness

#check C19Heisenberg.TauCetiComparison.centered_commutator_from_products
#print axioms C19Heisenberg.TauCetiComparison.centered_commutator_from_products
#check C19Heisenberg.TauCetiComparison.robertson_schrodinger
#print axioms C19Heisenberg.TauCetiComparison.robertson_schrodinger
