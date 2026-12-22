import LeanHeisenbergDerivation.Limit

/-! Arbitrary real centers and the minimum second moment. -/
noncomputable section
namespace C19Heisenberg.Packet
open LeanDirac

def moment (p : Packet) (A : Field → Field) (b : ℝ) : ℝ :=
  massSq p.s (dev A b p.f)

theorem moment_eq (p : Packet) (A : Field → Field) (b : ℝ) :
    p.moment A b = p.moment A 0 + b ^ 2 - 2 * b * p.mean A := by
  have h : b ^ 2 = ∑ x ∈ p.s, b ^ 2 * Complex.normSq (p.f x) := by
    rw [← Finset.mul_sum, p.unit, mul_one]
  rw [h]
  simp only [moment, massSq, dev, mean, dot, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem spread_sq (p : Packet) (A : Field → Field) :
    p.spread A ^ 2 = p.moment A (p.mean A) := by
  unfold spread size moment centered
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem min_moment (p : Packet) (A : Field → Field) (b : ℝ) :
    p.spread A ^ 2 ≤ p.moment A b := by
  rw [spread_sq, moment_eq, moment_eq p A b]
  nlinarith [sq_nonneg (b - p.mean A)]

theorem bell_position (p : Packet) (a : Axis) (b : ℝ) :
    p.moment (position a) b =
      ∑ x ∈ p.s, ((x a : ℝ) - b)^2 * Complex.normSq (p.f x) := by
  unfold moment massSq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dev, position, ← sub_mul, map_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    Complex.normSq_ofReal, sq]

end C19Heisenberg.Packet
