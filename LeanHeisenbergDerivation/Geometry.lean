import C19Core
import C19Core.Stationarity
import C19Core.Extensions.Incident
import C19Core.Extensions.Stencil

/-! Spatial readout of the V3.7 χ spring. All identities are pointwise on ℤ³. -/

noncomputable section
namespace C19Heisenberg
open LeanDirac
open Stage1Native.SharedAction (infiniteGeometry)
open Complex (I)

abbrev Site := InfiniteCubicSite
abbrev Field := Site → ℂ
abbrev Axis := Fin 3

/-- One copy of the positive spatial difference operator in the native spring. -/
def stiffness (f : Field) : Field :=
  Stage1Native.scalarC19Laplacian infiniteGeometry f

/-- The infinite incident and stencil APIs agree site by site. -/
theorem stiffness_expansion (f : Field) (x : Site) :
    stiffness f x = ∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (f x - f (infiniteC19Neighbor x d)) := by
  rfl

/-- Both directed copies contribute. No restriction on Ψ is needed for this summand. -/
theorem spring_derivative (q : LeanEinstein.V37Substrate.State Site) (x : Site)
    (v : LeanEinstein.V37Substrate.C3) :
    HasDerivAt (fun t => LeanEinstein.chiSpatialIncidentEnergy infiniteGeometry q.chi x
      (Stage1Native.c3Line (q.chi x) v t))
      (2 * Stage1Native.c3RealPair (fun j => stiffness (fun y => q.chi y j) x) v) 0 := by
  have h := LeanEinstein.chi_spatial_incident_hasDerivAt infiniteGeometry q.chi x v
  rw [LeanEinstein.spring_empty_force_pair] at h
  exact h

def position (a : Axis) (f : Field) : Field := fun x => (x a : ℂ) * f x

/-- The commutator X L − L X before normalization. -/
def response (a : Axis) (f : Field) : Field :=
  fun x => position a (stiffness f) x - stiffness (position a f) x

theorem response_formula (a : Axis) (f : Field) (x : Site) :
    response a f x = ∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (c19Coord a d : ℂ) * f (infiniteC19Neighbor x d) := by
  unfold response position
  rw [stiffness_expansion, stiffness_expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [infiniteC19Neighbor, Int.cast_add]
  ring

theorem first (a : Axis) :
    ∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) = 0 := by
  simp_rw [c19_weight_is_integer_weight, Complex.ofReal_intCast]
  have h := c19_first_moment_zero a
  unfold c19FirstMoment at h
  exact_mod_cast h

theorem second (a b : Axis) :
    ∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) * (c19Coord b d : ℂ)
      = if a = b then 12 else 0 := by
  simp_rw [c19_weight_is_integer_weight, Complex.ofReal_intCast]
  have h := c19_second_moment_isotropic a b
  unfold c19SecondMoment at h
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢
    exact_mod_cast h
  · rw [ite_eq_right hab] at h ⊢
    exact_mod_cast h

/-- Probe any coordinate ramp with arbitrary offset and slope. -/
theorem response_affine (a b : Axis) (offset slope : ℂ) (x : Site) :
    response a (fun y => offset + slope * (y b : ℂ)) x =
      if a = b then 12 * slope else 0 := by
  rw [response_formula]
  calc
    _ = (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ)) *
          (offset + slope * (x b : ℂ)) +
        (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) * (c19Coord b d : ℂ)) *
          slope := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [infiniteC19Neighbor, Int.cast_add]
      ring
    _ = _ := by rw [first, second]; split <;> ring

/-- Unique calibration within scalar multiples of this response. -/
theorem unit_slope_iff (a : Axis) (x : Site) (s : ℂ) :
    s * response a (fun y => (y a : ℂ)) x = 1 ↔ s = 1 / 12 := by
  have h := response_affine a a 0 1 x
  simp only [one_mul, zero_add, ite_true, mul_one] at h
  rw [h, eq_div_iff (by norm_num : (12 : ℂ) ≠ 0)]

/-- Proposed momentum in lattice units. The factor -i is the complex wave convention. -/
def momentum (a : Axis) (f : Field) : Field := fun x => -I * response a f x / 12

/-- The position and momentum observables commute with complex scalar multiplication. -/
theorem operator_mul (a : Axis) (A : Field → Field) (hA : A = position a ∨ A = momentum a)
    (f : Field) (z : ℂ) (x : Site) : A (fun y => z * f y) x = z * A f x := by
  rcases hA with rfl | rfl
  · simp only [position]
    ring
  · have h : response a (fun y => z * f y) x = z * response a f x := by
      rw [response_formula, response_formula, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [momentum, h]
    ring

/-- Position and momentum sample translated values. -/
def overlap (a b : Axis) (f : Field) : Field := fun x =>
  (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) * (c19Coord b d : ℂ) *
    f (infiniteC19Neighbor x d)) / 12

theorem commutator (a b : Axis) (f : Field) (x : Site) :
    position a (momentum b f) x - momentum b (position a f) x = I * overlap a b f x := by
  simp only [position, momentum, overlap, response_formula]
  simp only [← mul_div_assoc, ← sub_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [infiniteC19Neighbor, Int.cast_add]
  ring

theorem constant_response (a b : Axis) (c : ℂ) (x : Site) :
    overlap a b (fun _ => c) x = if a = b then c else 0 := by
  unfold overlap
  rw [← Finset.sum_mul, second]
  split <;> ring

/-- A spike contributes nothing to the diagonal commutator at its own site. -/
theorem spike_response (a : Axis) (x : Site) :
    overlap a a (fun y => if y = x then 1 else 0) x = 0 := by
  unfold overlap
  suffices ∀ d : C19Neighbor, infiniteC19Neighbor x d ≠ x by simp [this]
  intro d he
  have hz : ∀ b, c19Coord b d = 0 := by
    intro b
    exact add_left_cancel (show x b + c19Coord b d = x b + 0 by
      rw [add_zero]; exact congrFun he b)
  exact (by decide : ∀ d : C19Neighbor, ¬ (∀ b, c19Coord b d = 0)) d hz

end C19Heisenberg
