import LeanHeisenbergDerivation.Packet

/-! The finite-spacing correction and its long-wavelength limit. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

theorem coord_range : ∀ a : Axis, ∀ d : Dir, -1 ≤ c19Coord a d ∧ c19Coord a d ≤ 1 := by
  decide

def weight (a : Axis) (d : Dir) : ℝ := c19Weight d * (c19Coord a d : ℝ) ^ 2

theorem weight_bounds (a : Axis) (d : Dir) : 0 ≤ weight a d ∧ weight a d ≤ c19Weight d := by
  have hw := (c19_weight_positive d).le
  have hc : (c19Coord a d : ℝ) ^ 2 ≤ 1 := by
    have hl : (-1 : ℝ) ≤ c19Coord a d := by exact_mod_cast (coord_range a d).1
    have hu : (c19Coord a d : ℝ) ≤ 1 := by exact_mod_cast (coord_range a d).2
    nlinarith
  exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_of_le_one_right hw hc⟩

theorem weight_sum (a : Axis) : ∑ d : Dir, weight a d = 12 := by
  have h := second a a
  rw [ite_eq_left (rfl : a = a)] at h
  simp only [weight, sq, ← mul_assoc]
  exact_mod_cast h

def rough (s : Finset Site) (a : Axis) (f : Field) : ℝ :=
  ∑ d, weight a d * massSq s (fun x => f (shift d x) - f x)

theorem rough_scale (s : Finset Site) (a : Axis) (f : Field) (z : ℂ) :
    rough s a (fun x => z * f x) = Complex.normSq z * rough s a f := by
  simp only [rough, ← mul_sub, mass_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Packet
variable (p : Packet)

def changeSq (d : Dir) : ℝ :=
  massSq p.s (fun x => p.f (shift d x) - p.f x)

/-- Directed bond differences, without a kinetic or potential prefactor. -/
def energy : ℝ := ∑ d : Dir, c19Weight d * p.changeSq d

def directional (a : Axis) : ℝ := rough p.s a p.f

def correlation (d : Dir) : ℝ :=
  ∑ x ∈ p.s, (p.f (shift d x) * conj (p.f x)).re

theorem change_nonneg (d : Dir) : 0 ≤ p.changeSq d :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem directional_bounds (a : Axis) : 0 ≤ p.directional a ∧ p.directional a ≤ p.energy := by
  change 0 ≤ (∑ d : Dir, weight a d * p.changeSq d) ∧
    (∑ d : Dir, weight a d * p.changeSq d) ≤ p.energy
  exact ⟨Finset.sum_nonneg fun d _ => mul_nonneg (weight_bounds a d).1 (p.change_nonneg d),
   Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (weight_bounds a d).2
     (p.change_nonneg d)⟩

theorem shift_unit (d : Dir) :
    ∑ x ∈ p.s, Complex.normSq (p.f (shift d x)) = 1 := by
  simpa only [one_mul, p.unit] using translate_sq p d (fun _ => 1)

theorem change_eq (d : Dir) : p.changeSq d = 2 - 2 * p.correlation d := by
  simp only [changeSq, massSq, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, shift_unit, unit, correlation]
  ring

theorem weighted_overlap (a : Axis) :
    12 * (p.dot p.f (overlap a a p.f)).re =
      ∑ d : Dir, weight a d * p.correlation d := by
  have h : (12 : ℂ) * p.dot p.f (overlap a a p.f) =
      ∑ d : Dir, (weight a d : ℂ) * ∑ x ∈ p.s, p.f (shift d x) * conj (p.f x) := by
    simp only [dot, overlap, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [weight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
    change _ = _ * (p.f (infiniteC19Neighbor x d) * conj (p.f x))
    ring
  have hr := congrArg Complex.re h
  simpa [Complex.re_sum, Complex.mul_re, correlation] using hr

/-- The expectation is real because the centered commutator is skew. -/
theorem overlap_real (a : Axis) : (p.dot p.f (overlap a a p.f)).im = 0 := by
  have h := p.centered_identity a
  have hs : ∀ u v : Field, p.dot v u = conj (p.dot u v) := by
    intro u v
    simp only [dot, map_sum, map_mul, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hs (p.centered (position a)) (p.centered (momentum a))] at h
  have hr := congrArg Complex.re h
  simpa using hr.symm

theorem exact_overlap (a : Axis) :
    p.dot p.f (overlap a a p.f) = ((1 - p.directional a / 24 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h : p.directional a = 2 * (∑ d : Dir, weight a d) -
        2 * ∑ d : Dir, weight a d * p.correlation d := by
      change (∑ d : Dir, weight a d * p.changeSq d) = _
      simp only [change_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [weight_sum, ← p.weighted_overlap] at h
    linarith
  · exact p.overlap_real a

theorem heisenberg (a : Axis) : |1 - p.directional a / 24| / 2 ≤ p.product a := by
  simpa only [p.exact_overlap a, Complex.norm_real, Real.norm_eq_abs] using p.uncertainty a

/-- One finite-spacing estimate for all axes, valid even for rough packets. -/
theorem energy_bound (a : Axis) : 1 / 2 - p.energy / 48 ≤ p.product a := by
  linarith [(p.directional_bounds a).2, le_abs_self (1 - p.directional a / 24), p.heisenberg a]

end Packet

/-- Long wavelengths mean vanishing total squared neighbor difference at unit norm. -/
def LongWave (p : ℕ → Packet) := Tendsto (fun n => (p n).energy) atTop (𝓝 0)

theorem bound_limit {p : ℕ → Packet} (h : LongWave p) (a : ℕ → Axis) :
    Tendsto (fun n => |1 - (p n).directional (a n) / 24| / 2) atTop (𝓝 (1/2)) := by
  have hd : Tendsto (fun n => (p n).directional (a n)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze h (fun n => ((p n).directional_bounds (a n)).1)
      (fun n => ((p n).directional_bounds (a n)).2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hd.div_const 24)).abs.div_const 2

theorem continuum {p : ℕ → Packet} (h : LongWave p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Axis, 1/2 - ε ≤ (p n).product a := by
  have he : ∀ᶠ n in atTop, (p n).energy < 48 * ε :=
    (show Tendsto _ _ _ from h).eventually (gt_mem_nhds (by positivity : 0 < 48 * ε))
  filter_upwards [he] with n hn a
  linarith [(p n).energy_bound a]

end C19Heisenberg
