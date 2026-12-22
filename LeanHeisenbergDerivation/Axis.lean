import LeanHeisenbergDerivation.Binomial
import LeanHeisenbergDerivation.Variance

/-! Split a translated difference into individual coordinate steps. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open Complex (I)

def strip (a : Axis) (v : Site) : Site := fun i => if i = a then 0 else v i

def offset (d : Dir) : Site := fun i => c19Coord i d

def cost (p : Packet) (u v : Site) : ℝ :=
  ∑ x ∈ p.s, Complex.normSq (p.f (x + u) - p.f (x + v))

theorem translated_cost (p : Packet) (v : Site) (a : Axis) :
    cost p (v + offset (forward a)) v ≤ p.changeSq (forward a) := by
  classical
  let g := fun x => Complex.normSq (p.f (shift (forward a) x) - p.f x)
  let s := p.s.image (fun x => x + v)
  calc
    _ = ∑ y ∈ s, g y := by
      unfold s
      rw [Finset.sum_image (by
        intro x _ y _ h
        exact add_right_cancel h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_assoc]
      rfl
    _ ≤ ∑ y ∈ p.s ∪ s, g y := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_right (fun _ _ _ => Complex.normSq_nonneg _)
    _ = _ := by
      symm
      exact Finset.sum_subset Finset.subset_union_left (fun x _ hx => by
        simp [p.off x hx, p.halo x hx])

theorem strip_cost (p : Packet) (v : Site) (a : Axis) (hv : -1 ≤ v a ∧ v a ≤ 1) :
    cost p v (strip a v) ≤ p.changeSq (forward a) := by
  rcases (show v a = 0 ∨ v a = 1 ∨ v a = -1 by omega) with h | h | h
  · have he : strip a v = v := by
      funext i
      by_cases hi : i = a <;> simp [strip, hi, h]
    simpa [he, cost] using p.change_nonneg (forward a)
  · have he : strip a v + offset (forward a) = v := by
      funext i
      by_cases hi : i = a <;> simp [strip, offset, fwd_coord, hi, h]
    simpa only [he] using translated_cost p (strip a v) a
  · have he : strip a v = v + offset (forward a) := by
      funext i
      by_cases hi : i = a <;> simp [strip, offset, fwd_coord, hi, h]
    rw [he]
    convert translated_cost p v a using 1
    exact Finset.sum_congr rfl fun x _ => by rw [← Complex.sq_norm, ← Complex.sq_norm, norm_sub_rev]

theorem cost_triangle (p : Packet) (u v w : Site) :
    cost p u w ≤ 2 * cost p u v + 2 * cost p v w := by
  simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← Complex.sq_norm]
  have h := norm_sub_le_norm_sub_add_norm_sub (p.f (x + u)) (p.f (x + v)) (p.f (x + w))
  nlinarith [norm_nonneg (p.f (x + u) - p.f (x + w)),
    sq_nonneg (‖p.f (x + u) - p.f (x + v)‖ - ‖p.f (x + v) - p.f (x + w)‖)]

theorem bell_long : LongWave bells := by
  have h (d : Dir) : Tendsto (fun n => (bells n).changeSq d) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => 10 * (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun _ => by linarith)
          tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht).const_mul 10
    refine squeeze_zero (fun n => (bells n).change_nonneg d) (fun n => ?_) hb
    let u := offset d
    let v := strip 0 u
    let w := strip 1 v
    have hz : strip 2 w = 0 := by funext i; fin_cases i <;> rfl
    have h0 := strip_cost (bells n) u 0 (coord_range 0 d)
    have h1 := strip_cost (bells n) v 1 (coord_range 1 d)
    have h2 := strip_cost (bells n) w 2 (coord_range 2 d)
    rw [bell_diff] at h0 h1 h2
    rw [hz] at h2
    have he : (bells n).changeSq d = cost (bells n) u 0 := by
      unfold cost
      simp only [add_zero]
      rfl
    rw [he]
    change cost (bells n) u v ≤ _ at h0
    change cost (bells n) v w ≤ _ at h1
    linarith [cost_triangle (bells n) u v 0, cost_triangle (bells n) v w 0]
  simpa only [LongWave, Packet.energy, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum (s := Finset.univ) (fun (d : Dir) _ => (h d).const_mul (c19Weight d))

def mirror (a : Axis) (d : Dir) : Dir :=
  (![![1,0,2,3,4,5,8,9,6,7,12,13,10,11,14,15,16,17],
     ![0,1,3,2,4,5,7,6,9,8,10,11,12,13,16,17,14,15],
     ![0,1,2,3,5,4,6,7,8,9,11,10,13,12,15,14,17,16]] : Axis → Dir → Dir) a d

theorem mirror_spec : ∀ a d, mirror a (mirror a d) = d ∧
    (mirror a d < 6 ↔ d < 6) ∧ c19Coord a (mirror a d) = -c19Coord a d ∧
    ∀ b, b ≠ a → c19Coord b (mirror a d) = c19Coord b d := by
  decide

theorem balanced (f : Field) (x : Site) (a : Axis) :
    (∑ d : Dir, (c19Weight d : ℂ) * (c19Coord a d : ℂ) *
      f (x + strip a (offset d))) = 0 := by
  let g (d : Dir) := (c19Weight d : ℂ) * (c19Coord a d : ℂ) * f (x + strip a (offset d))
  have hi : Function.Involutive (mirror a) := fun d => (mirror_spec a d).1
  have hg (d : Dir) : g (mirror a d) = -g d := by
    obtain ⟨_, hw, hc, hs⟩ := mirror_spec a d
    have he : strip a (offset (mirror a d)) = strip a (offset d) := by
      funext i
      by_cases h : i = a
      · simp [strip, h]
      · simp [strip, h, offset, hs i h]
    have hwt : c19Weight (mirror a d) = c19Weight d := by
      change ((if (mirror a d : Dir) < 6 then 2 else 1) : ℝ) =
        (if d < 6 then 2 else 1)
      simp only [hw]
    simp [g, hwt, hc, he]
  have hz : ∑ d, g (mirror a d) = ∑ d, g d := Equiv.sum_comp hi.toPerm g
  simp_rw [hg, Finset.sum_neg_distrib] at hz
  change ∑ d, g d = 0
  exact neg_eq_self.mp hz

def stepValue (f : Field) (x : Site) (a : Axis) (d : Dir) :=
  (c19Coord a d : ℂ) * (f (x + offset d) - f (x + strip a (offset d)))

theorem convex_response (f : Field) (x : Site) (a : Axis) :
    (∑ d, (weight a d : ℂ) * stepValue f x a d) = 12 * (I * momentum a f x) := by
  have hc : (∑ d, (weight a d : ℂ) * stepValue f x a d) = response a f x := by
    rw [response_formula]
    conv_rhs => rw [← sub_zero (∑ d : Dir, _), ← balanced f x a, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h := coord_range a d
    change _ = _ * f (x + offset d) - _
    rcases (show c19Coord a d = -1 ∨ c19Coord a d = 0 ∨ c19Coord a d = 1 by omega)
      with h | h | h <;> simp [weight, stepValue, h] <;> ring
  rw [hc, momentum]
  linear_combination response a f x * Complex.I_sq

theorem square_response (f : Field) (x : Site) (a : Axis) :
    12 * Complex.normSq (momentum a f x) ≤
      ∑ d, weight a d * Complex.normSq (stepValue f x a d) := by
  let m := I * momentum a f x
  let v := stepValue f x a
  have hh : (∑ d, weight a d * (v d * star m).re) = 12 * Complex.normSq m := by
    have e := congrArg (fun z => (z * star m).re) (convex_response f x a)
    change ((∑ d, (weight a d : ℂ) * v d) * star m).re = (12 * m * star m).re at e
    simp only [Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at e
    simpa [Complex.mul_re, Complex.normSq_apply] using e
  have h : 0 ≤ ∑ d, weight a d * Complex.normSq (v d - m) :=
    Finset.sum_nonneg fun d _ => mul_nonneg (weight_bounds a d).1 (Complex.normSq_nonneg _)
  simp only [Complex.normSq_sub, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum a] at h
  have hm : Complex.normSq m = Complex.normSq (momentum a f x) := by simp [m]
  change _ ≤ ∑ d, weight a d * Complex.normSq (v d)
  simp only [starRingEnd_apply] at h
  have e : (∑ d, weight a d * (2 * (v d * star m).re)) =
      2 * ∑ d, weight a d * (v d * star m).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  linarith

theorem axial_bound (p : Packet) (a : Axis) :
    p.spread (momentum a) ^ 2 ≤ p.changeSq (forward a) := by
  refine (p.min_moment (momentum a) 0).trans ?_
  simp only [Packet.moment, massSq, dev, Complex.ofReal_zero, zero_mul, sub_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 12 by norm_num)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ => square_response p.f x a).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [← weight_sum a, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_bounds a d).1
  refine le_trans ?_ (strip_cost p (offset d) a (coord_range a d))
  refine Finset.sum_le_sum fun x _ => ?_
  rw [stepValue, map_mul]
  apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
  have h := coord_range a d
  rcases (show c19Coord a d = -1 ∨ c19Coord a d = 0 ∨ c19Coord a d = 1 by omega)
    with h | h | h <;> simp [h]

end C19Heisenberg
