import LeanHeisenbergDerivation.Current
import LeanDirac.CanonicalSpectralExactChain
import LeanDirac.C19Fourier

/-! Momentum carried by the free spectral spinor, using the existing
Dirac density, current, and spatial derivative on the same state. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open Complex (I)

/-- Compatibility name for the shared reference-mass dispersion. -/
def shellEnergy (k : LatticeMomentum) : ℝ := tangentEnergy k

theorem shell_square (k : LatticeMomentum) :
    shellEnergy k ^ 2 = chi0 ^ 2 + (c19ContinuumSpeed * k 0) ^ 2 +
      (c19ContinuumSpeed * k 1) ^ 2 + (c19ContinuumSpeed * k 2) ^ 2 := by
  simpa only [shellEnergy, chi0] using tangent_square_continuum k

theorem shell_pos (k : LatticeMomentum) : 0 < shellEnergy k := by
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 19) (tangent_lower k)

def spinor (k : LatticeMomentum) (q : UniformCell2) : CubicalCell4 :=
  canonicalSpectralMomentumReadout chi0 (shellEnergy k) k
    (nativePhaseOfFrequencyAmplitudes (shellEnergy k) q (fun _ => 0))

theorem spinor_readings (k : LatticeMomentum) (q : UniformCell2) (a : Axis) :
    cubicalCell4Density (spinor k q) = shellEnergy k * uniformCell2Density q ∧
    cubicalDiracCurrent a (spinor k q) = 12 * k a * uniformCell2Density q := by
  have he := (shell_pos k).ne'
  have hp : 0 < shellEnergy k + chi0 := add_pos (shell_pos k) (by unfold chi0; norm_num)
  constructor
  · unfold spinor canonicalSpectralMomentumReadout
    rw [canonical_spectral_readout_positive_phase _ _ _ _ _ he]
    exact normalized_positive_frequency_density _ _ _ _ _ hp (shell_square k) q
  · have h : uniformNativePositiveAxisFlux k a q =
        cubicalDiracCurrent a (spinor k q) + finiteC19CurrentRemainder k a q :=
      (canonical_spectral_positive_phase_has_native_density_current
        chi0 (shellEnergy k) k he hp (shell_square k) a q).2
    rw [native_flux, current_error] at h
    linarith

/-- Recover the spatial wave number from current per charge times E/c². -/
theorem dirac_momentum (k : LatticeMomentum) (q : UniformCell2) (a : Axis)
    (hq : 0 < uniformCell2Density q) :
    shellEnergy k * cubicalDiracCurrent a (spinor k q) /
      (c19ContinuumSpeed ^ 2 * cubicalCell4Density (spinor k q)) = k a := by
  obtain ⟨hd, hj⟩ := spinor_readings k q a
  rw [hd, hj, c19_continuum_speed_square]
  have := shell_pos k
  field_simp

theorem electron_gap (a : Axis) (q : UniformCell2) (hq : 0 < uniformCell2Density q) :
    let k := along a (Real.pi / 2)
    waveMomentum k a < shellEnergy k * cubicalDiracCurrent a (spinor k q) /
      (c19ContinuumSpeed ^ 2 * cubicalCell4Density (spinor k q)) := by
  dsimp only
  rw [dirac_momentum _ _ _ hq, (finite_spacing_gap a).1]
  exact (finite_spacing_gap a).2

theorem electron_limit (k : LatticeMomentum) (a : Axis) (q : UniformCell2)
    (hq : 0 < uniformCell2Density q) :
    Tendsto (fun t : ℝ =>
      let p : LatticeMomentum := fun b => t * k b
      (waveMomentum p a - shellEnergy p * cubicalDiracCurrent a (spinor p q) /
        (c19ContinuumSpeed ^ 2 * cubicalCell4Density (spinor p q))) / t)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (momentum_limit k a).sub (tendsto_const_nhds (x := k a))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [dirac_momentum _ _ _ hq, div_sub' ht'.ne']

/-- Directly compare to the three inputs of cubicalStandardHamiltonian.
The same derived speed converts all three lattice wave numbers. -/
theorem hamiltonian_limit (k : LatticeMomentum) (a : Axis) :
    Tendsto (fun t : ℝ =>
      ((c19ContinuumSpeed * (waveMomentum (fun b => t * k b) a / t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (if a = 0 then uniformContinuumPx k else
        if a = 1 then uniformContinuumPy k else uniformContinuumPz k)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    ((momentum_limit k a).const_mul c19ContinuumSpeed)
  fin_cases a <;> exact h

variable {M : Type} [Fintype M]

/-- The comparison uses the actual four components in position space.
No identification of squared amplitudes with probabilities is needed. -/
theorem spectral_error (m : ℝ) (E : M → ℝ) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (a : Axis) (x : Site) (j : Fin 4) :
    momentum a (fun y => finiteSpectralDiracField m E k phase y j) x -
      (-I) * finiteSpectralDiracSpatialDerivative a m E k phase x j =
    ∑ i, ((waveMomentum (k i) a - k i a : ℝ) : ℂ) * cubicLatticeCharacter (k i) x *
      canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j := by
  let z := fun i => canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j
  have hm : momentum a (fun y => finiteSpectralDiracField m E k phase y j) x =
      ∑ i, momentum a (fun y => cubicLatticeCharacter (k i) y * z i) x := by
    simp only [momentum, response_formula, finiteSpectralDiracField, finiteFourierSynthesis,
      Finset.mul_sum, Finset.sum_div, z]
    rw [Finset.sum_comm]
  rw [hm, finiteSpectralDiracSpatialDerivative, finiteFourierSpatialDerivative,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentum_character, Complex.ofReal_sub]
  dsimp only [z]
  linear_combination (k i a : ℂ) * cubicLatticeCharacter (k i) x *
    canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j * Complex.I_sq

theorem spectral_bound (m : ℝ) (E : M → ℝ) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (a : Axis) (x : Site) (j : Fin 4)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ i b, |k i b| ≤ r) :
    ‖momentum a (fun y => finiteSpectralDiracField m E k phase y j) x -
      (-I) * finiteSpectralDiracSpatialDerivative a m E k phase x j‖ ≤
    4 / 3 * r ^ 3 * ∑ i, ‖canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j‖ := by
  rw [spectral_error, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hu : ‖cubicLatticeCharacter (k i) x‖ = 1 := by
    rw [cubicLatticeCharacter, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (momentum_error (k i) a r hr (hk i)) (norm_nonneg _)


/-- One field and one native history input. Retain the Dirac derivation's
finite-spacing time remainder as well as the spatial measurement error. -/
theorem same_native_state (k : M → LatticeMomentum) (phase : M → UniformTwoChannelPhase)
    (a : Axis) (x : Site) (j : Fin 4)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ i b, |k i b| ≤ r) :
    let E := fun i => shellEnergy (k i)
    let F := finiteSpectralDiracField chi0 E k phase
    let D := fun b => finiteSpectralDiracSpatialDerivative b chi0 E k phase x
    finiteSpectralNativeTimeDerivative chi0 E k phase x j =
      cubicalDiracTimeDerivative chi0 (F x) D j +
        finiteSpectralMappedC19Remainder chi0 E k phase x j ∧
    ‖momentum a (fun y => F y j) x - (-I) * D a j‖ ≤
      4 / 3 * r ^ 3 * ∑ i, ‖canonicalSpectralMomentumReadout chi0 (E i) (k i) (phase i) j‖ := by
  intro E F D
  constructor
  · exact congrFun (finite_spectral_native_c19_obeys_position_dirac_with_remainder
      chi0 E k phase (fun i => (shell_pos (k i)).ne')
      (fun i => (add_pos (shell_pos (k i)) (show 0 < chi0 by unfold chi0; norm_num)).ne')
      (fun i => shell_square (k i)) x) j
  · exact spectral_bound chi0 E k phase a x j r hr hk

end C19Heisenberg
