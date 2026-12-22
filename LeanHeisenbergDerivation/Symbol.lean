import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LeanHeisenbergDerivation.Limit

/-! Character test of the existing position–stiffness commutator. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac
open Complex (I)

def waveMomentum (k : LatticeMomentum) (a : Axis) : ℝ :=
  (∑ d : Dir, c19Weight d * (c19Coord a d : ℝ) * Real.sin (c19PhaseAngle k d)) / 12

private theorem even_part (k : LatticeMomentum) (a : Axis) :
    ∑ d : Dir, c19Weight d * (c19Coord a d : ℝ) * Real.cos (c19PhaseAngle k d) = 0 := by
  let g := fun d : Dir => c19Weight d * (c19Coord a d : ℝ) * Real.cos (c19PhaseAngle k d)
  have odd : ∀ d, g (reverseDir d) = - g d := by
    intro d
    have hp : c19PhaseAngle k (c19Reverse d) = -c19PhaseAngle k d := by
      simp [c19PhaseAngle, c19_reverse_coord, Finset.sum_neg_distrib]
    change g (c19Reverse d) = - g d
    simp [g, hp, c19_reverse_coord, c19_reverse_weight]
  have h := reverseDir.sum_comp g
  simp_rw [odd, Finset.sum_neg_distrib] at h
  change ∑ d, g d = 0
  linarith

theorem momentum_character (k : LatticeMomentum) (a : Axis) (z : ℂ) (x : Site) :
    momentum a (fun y => cubicLatticeCharacter k y * z) x =
      (waveMomentum k a : ℂ) * (cubicLatticeCharacter k x * z) := by
  have hr : response a (fun y => cubicLatticeCharacter k y * z) x =
      (((∑ d : Dir, c19Weight d * (c19Coord a d : ℝ) * Real.cos (c19PhaseAngle k d) : ℝ) : ℂ)
        + I * (12 * (waveMomentum k a : ℂ))) * (cubicLatticeCharacter k x * z) := by
    rw [response_formula]
    unfold waveMomentum
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (12:ℂ) ≠ 0), Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cubic_character_neighbor, c19Character, mul_comm I, Complex.exp_mul_I]
    ring
  rw [momentum, hr, even_part]
  simp only [Complex.ofReal_zero, zero_add]
  linear_combination - (waveMomentum k a : ℂ) * (cubicLatticeCharacter k x * z) * Complex.I_sq

def along (a : Axis) (t : ℝ) : LatticeMomentum := fun b => if b = a then t else 0

theorem waveMomentum_along (a : Axis) (t : ℝ) : waveMomentum (along a t) a = Real.sin t := by
  unfold waveMomentum
  rw [div_eq_iff (by norm_num : (12:ℝ) ≠ 0), ← weight_sum a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hr := coord_range a d
  have cases : c19Coord a d = -1 ∨ c19Coord a d = 0 ∨ c19Coord a d = 1 := by omega
  rcases cases with h | h | h <;>
    simp [c19PhaseAngle, along, weight, h] <;> ring

theorem finite_spacing_gap (a : Axis) :
    waveMomentum (along a (Real.pi / 2)) a = 1 ∧
    1 < along a (Real.pi / 2) a := by
  rw [waveMomentum_along, Real.sin_pi_div_two]
  rw [show along a (Real.pi / 2) a = Real.pi / 2 by simp [along]]
  exact ⟨rfl, by
    simpa only [Real.sin_pi_div_two] using Real.sin_lt (show 0 < Real.pi / 2 by positivity)⟩

end C19Heisenberg
