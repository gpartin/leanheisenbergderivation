import LeanHeisenbergDerivation.Limit

/-! Exact binomial amplitudes and moments on the infinite lattice. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac

def bin (n : ℕ) (i : ℤ) : ℝ := if 0 ≤ i then n.choose i.toNat else 0

theorem bin_step (n : ℕ) (i : ℤ) :
    ((i : ℝ) + 1) * bin n (i + 1) = (n - (i : ℝ)) * bin n i := by
  by_cases hi : i < 0
  · by_cases h : i = -1
    · subst i
      norm_num [bin]
    · simp [bin, show ¬0 ≤ i + 1 by omega, hi.not_ge]
  lift i to ℕ using le_of_not_gt hi
  simp only [bin, Int.natCast_nonneg, Int.toNat_natCast, ← Int.natCast_succ,
    ite_true, Int.cast_natCast]
  by_cases h : i ≤ n
  · have k := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at k
    nlinarith
  · simp [Nat.choose_eq_zero_of_lt (show n < i by omega),
      Nat.choose_eq_zero_of_lt (show n < i.succ by omega)]

def raw (n : ℕ) (x : Site) : ℝ := ∏ b, bin n (x b)

def support (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Axis => Finset.Icc (0 : ℤ) (n : ℤ)

theorem raw_off (n : ℕ) (x : Site) (hx : x ∉ support n) : raw n x = 0 := by
  simp only [support, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  obtain ⟨b, hb⟩ := not_forall.mp hx
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  by_cases h : 0 ≤ x b
  · simp [bin, h, Nat.choose_eq_zero_of_lt (show n < (x b).toNat by omega)]
  · simp [bin, h]

def total (n : ℕ) := ∑ x ∈ support n, raw n x ^ 2

theorem total_pos (n : ℕ) : 0 < total n := by
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨0, by simp [support], by simp [raw, bin]⟩

def bell (n : ℕ) : Field := fun x => (↑(raw n x / Real.sqrt (total n)) : ℂ)

def bells (n : ℕ) : Packet := by
  refine packetOf (bell n) (support n) (fun x hx => by simp [bell, raw_off n x hx]) ?_
  have h := total_pos n
  simp only [bell, Complex.normSq_ofReal, ← sq, div_pow, Real.sq_sqrt h.le,
    ← Finset.sum_div]
  exact div_self h.ne'

def forward : Axis → Dir := ![0, 2, 4]

theorem fwd_coord : ∀ a b, c19Coord b (forward a) = if b = a then 1 else 0 := by
  decide

theorem bell_step (n : ℕ) (a : Axis) (x : Site) :
    ((x a : ℂ) + 1) * (bells n).f (shift (forward a) x) =
      ((n : ℂ) - x a) * (bells n).f x := by
  have h : ((x a : ℝ) + 1) * raw n (shift (forward a) x) =
      ((n : ℝ) - x a) * raw n x := by
    unfold raw
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun b => bin n (x b)) (Finset.mem_univ a),
      ← mul_assoc, ← mul_assoc]
    congr 1
    · simpa [shift, infiniteC19Neighbor, fwd_coord] using bin_step n (x a)
    · refine Finset.prod_congr rfl fun b hb => ?_
      simp [shift, infiniteC19Neighbor, fwd_coord, (Finset.mem_erase.mp hb).1]
  change _ * bell n _ = _ * bell n _
  unfold bell
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_div_assoc, ← mul_div_assoc, h]

/-- Shift a weighted square without dropping a boundary contribution. -/
theorem translate_sq (p : Packet) (d : Dir) (g : Site → ℝ) :
    (∑ x ∈ p.s, g (shift d x) * Complex.normSq (p.f (shift d x))) =
      ∑ x ∈ p.s, g x * Complex.normSq (p.f x) := by
  have h := (shift d).tsum_eq (fun x => g x * Complex.normSq (p.f x))
  rw [tsum_eq_sum (s := p.s) (fun x hx => by simp [p.halo x hx d]),
    tsum_eq_sum (s := p.s) (fun x hx => by simp [p.off x hx])] at h
  exact h

theorem forward_value (a : Axis) (x : Site) :
    (shift (forward a) x a : ℝ) = x a + (1 : ℝ) := by
  simp [shift, infiniteC19Neighbor, fwd_coord]

theorem bell_norm (n : ℕ) (a : Axis) (x : Site) :
    ((x a : ℝ) + 1)^2 * Complex.normSq ((bells n).f (shift (forward a) x)) =
    (n - (x a : ℝ))^2 * Complex.normSq ((bells n).f x) := by
  have h := congrArg Complex.normSq (bell_step n a x)
  rw [map_mul, map_mul] at h
  simpa [Complex.normSq_apply, sq] using h

theorem bell_variance (n : ℕ) (a : Axis) :
    (4 * (n : ℝ) - 2) * ∑ x ∈ (bells n).s,
      ((x a : ℝ) - n / 2)^2 * Complex.normSq ((bells n).f x) = (n : ℝ)^2 / 2 := by
  let g : Site → ℝ := fun x => (2 * (x a : ℝ) - n - 1) * (x a : ℝ)^2
  have h := translate_sq (bells n) (forward a) g
  calc
    _ = (n : ℝ)^2 / 2 * (∑ x ∈ (bells n).s, Complex.normSq ((bells n).f x)) -
        ((∑ x ∈ (bells n).s, g (shift (forward a) x) *
          Complex.normSq ((bells n).f (shift (forward a) x))) -
         ∑ x ∈ (bells n).s, g x * Complex.normSq ((bells n).f x)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [g]
        rw [forward_value, mul_assoc (2 * ((x a : ℝ) + 1) - n - 1), bell_norm]
        ring
    _ = _ := by rw [h, sub_self, sub_zero, (bells n).unit, mul_one]

theorem bell_corr (n : ℕ) (a : Axis) :
    ((n : ℝ) + 1) * (bells n).correlation (forward a) = n := by
  have h := translate_sq (bells n) (forward a) (fun y => (y a : ℝ))
  calc
    _ = (n : ℝ) * (∑ x ∈ (bells n).s, Complex.normSq ((bells n).f x)) +
        ((∑ x ∈ (bells n).s, (shift (forward a) x a : ℝ) *
          Complex.normSq ((bells n).f (shift (forward a) x))) -
         ∑ x ∈ (bells n).s, (x a : ℝ) * Complex.normSq ((bells n).f x)) := by
        simp only [Packet.correlation, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [forward_value]
        have e := congrArg Complex.re (bell_step n a x)
        simp only [bells, packetOf, bell, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.sub_re, Complex.intCast_re, Complex.natCast_re, Complex.one_re,
          mul_zero, zero_mul, sub_zero] at e ⊢
        linear_combination (raw n x / Real.sqrt (total n) -
          raw n (shift (forward a) x) / Real.sqrt (total n)) * e
    _ = _ := by rw [h, sub_self, add_zero, (bells n).unit, mul_one]

theorem bell_diff (n : ℕ) (a : Axis) :
    (bells n).changeSq (forward a) = 2 / ((n : ℝ) + 1) := by
  rw [Packet.change_eq, eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
  linarith [bell_corr n a]

end C19Heisenberg
