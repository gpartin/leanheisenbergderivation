import LeanHeisenbergDerivation.Symbol
import LeanDirac.PositiveFrequencyCurrentBridge

/-! The same observable measured through the transverse action current.
The flux is a phase-charge flux. Its normalization matters. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open Complex (I)

/-- Directed moment of the transverse phase current with bond counting. -/
def flux (a : Axis) (f : Field) (x : Site) : ℝ :=
  -1 / 2 * ∑ d : Dir, (c19Coord a d : ℝ) *
    uniformNativeOutwardBondCurrent (c19Weight d) (f x) (f (infiniteC19Neighbor x d))

/-- Pointwise, before any frequency decomposition, including interference. -/
theorem local_bond_identity (a : Axis) (f : Field) (x : Site) :
    flux a f x =
    12 * (star (f x) * momentum a f x).re := by
  rw [flux, momentum, response_formula]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [uniformNativeOutwardBondCurrent, uniformScalarPhasePair, Complex.mul_re,
    Complex.mul_im]
  ring

theorem native_flux (k : LatticeMomentum) (a : Axis) (q : UniformCell2) :
    uniformNativePositiveAxisFlux k a q = 12 * waveMomentum k a * uniformCell2Density q := by
  rw [uniform_native_positive_axis_flux_eq_finite_c19, finiteC19PositiveAxisFlux,
    waveMomentum, mul_div_cancel₀ _ (by norm_num : (12:ℝ) ≠ 0)]

theorem current_error (k : LatticeMomentum) (a : Axis) (q : UniformCell2) :
    finiteC19CurrentRemainder k a q =
      12 * (waveMomentum k a - k a) * uniformCell2Density q := by
  have h := native_flux k a q
  rw [uniform_native_positive_axis_flux_eq_finite_c19,
    finite_c19_flux_is_continuum_plus_remainder] at h
  linarith

/-- The same estimate for all three axes. The unit spin is just a witness
to cancel a common factor in an identity valid for arbitrary amplitudes. -/
theorem momentum_error (k : LatticeMomentum) (a : Axis)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ b, |k b| ≤ r) :
    |waveMomentum k a - k a| ≤ 4 / 3 * r ^ 3 := by
  let q : UniformCell2 := fun j => if j = 0 then 1 else 0
  have hq : uniformCell2Density q = 1 := by
    simp [uniformCell2Density, q]
  have h := finite_c19_current_remainder_bound k a q r hr hk
  rw [current_error, hq, mul_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12)] at h
  linarith

theorem scaled_error (k : LatticeMomentum) (a : Axis) (r : ℝ)
    (hr : 0 ≤ r) (hk : ∀ b, |k b| ≤ r) {t : ℝ} (ht : 0 < t) :
    |waveMomentum (fun b => t * k b) a / t - k a| ≤ 4 / 3 * r ^ 3 * t ^ 2 := by
  have h := momentum_error (fun b => t * k b) a (t * r) (by positivity) (by
    intro b
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hk b) ht.le)
  rw [div_sub' ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h.trans_eq (by ring)

theorem momentum_limit (k : LatticeMomentum) (a : Axis) :
    Tendsto (fun t : ℝ => waveMomentum (fun b => t * k b) a / t)
      (𝓝[>] 0) (𝓝 (k a)) := by
  let r := ‖k‖
  have h : Tendsto (fun t : ℝ => 4 / 3 * r ^ 3 * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 2).const_mul (4 / 3 * r ^ 3)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq]
  exact scaled_error k a r (norm_nonneg _) (fun b => by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm k b) ht

end C19Heisenberg
