import LeanHeisenbergDerivation.Limit

/-! A normalized family with growing finite support and vanishing difference energy. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

def box (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem mem_box (n : ℕ) (x : Site) :
    x ∈ box n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

theorem box_card (n : ℕ) : (box n).card = (2*n + 1)^3 := by
  unfold box
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

def level (n : ℕ) : ℝ := Real.sqrt (1 / ((2*(n : ℝ)+1)^3))
def flat (n : ℕ) : Field := fun x => if x ∈ box n then (level n : ℂ) else 0

theorem level_sq (n : ℕ) : level n ^ 2 = 1 / ((2*(n : ℝ)+1)^3) :=
  Real.sq_sqrt (by positivity)

theorem flat_unit (n : ℕ) : ∑ x ∈ box n, Complex.normSq (flat n x) = 1 := by
  calc
    _ = ∑ _x ∈ box n, (level n)^2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [flat, hx, Complex.normSq_apply, sq]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, box_card, level_sq]
      push_cast
      field_simp

/-- No periodic boundary or zero infinite plane wave. -/
def cube (n : ℕ) : Packet :=
  packetOf (flat n) (box n) (fun x hx => by simp [flat, hx]) (flat_unit n)

theorem cube_value (n : ℕ) (x : Site) :
    (cube n).f x = if x ∈ box n then (level n : ℂ) else 0 := rfl

theorem inside (n : ℕ) {x : Site} (hx : x ∈ box n) :
    x ∈ box (n+1) ∧ ∀ d : Dir, shift d x ∈ box (n+1) := by
  rw [mem_box] at hx
  constructor
  · rw [mem_box]
    intro i
    specialize hx i
    omega
  · intro d
    rw [mem_box]
    intro i
    specialize hx i
    have := coord_range i d
    change -((↑(n+1) : ℤ)) ≤ x i + c19Coord i d ∧ x i + c19Coord i d ≤ (↑(n+1) : ℤ)
    omega

/-- Each interior site contributes the full squared amplitude in every direction. -/
theorem cube_corr (n : ℕ) (d : Dir) :
    ((2*(n : ℝ)+1)/(2*(n : ℝ)+3))^3 ≤ (cube (n+1)).correlation d := by
  have sub : box n ⊆ (cube (n+1)).s := by
    intro x hx
    exact Finset.mem_union_left _ (inside n hx).1
  unfold Packet.correlation
  let g := fun x => ((cube (n+1)).f (shift d x) * conj ((cube (n+1)).f x)).re
  calc
    _ = ∑ _x ∈ box n, (level (n+1))^2 := by
      rw [Finset.sum_const, nsmul_eq_mul, box_card, level_sq]
      push_cast
      rw [div_pow]
      ring_nf
    _ = ∑ x ∈ box n, g x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hi, hd⟩ := inside n hx
      simp [g, cube_value, hi, hd d, sq]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro x _ _
      simp only [g, cube_value]
      split_ifs <;> simp [Complex.mul_re, mul_self_nonneg]

theorem cube_change (d : Dir) :
    Tendsto (fun n => (cube (n+1)).changeSq d) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => 2*(n : ℝ)+3) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : Tendsto (fun n : ℕ => ((2*(n : ℝ)+1)/(2*(n : ℝ)+3))^3) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden)
    have ht := h.pow 3
    simp only [sub_zero, one_pow] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    field_simp
    ring
  have hb := (tendsto_const_nhds (x := (2 : ℝ))).sub (hr.const_mul 2)
  norm_num at hb
  refine tendsto_const_nhds.squeeze hb (fun n => (cube (n+1)).change_nonneg d) ?_
  intro n
  dsimp
  rw [Packet.change_eq]
  linarith [cube_corr n d]

theorem cube_long_wave : LongWave (fun n => cube (n+1)) := by
  have h := tendsto_finsetSum (s := Finset.univ)
    (fun (d : Dir) _ => (cube_change d).const_mul (c19Weight d))
  simpa only [LongWave, Packet.energy, mul_zero, Finset.sum_const_zero] using h

theorem cube_bound_limit (a : Axis) :
    Tendsto (fun n => |1 - (cube (n+1)).directional a / 24| / 2) atTop (𝓝 (1/2)) :=
  bound_limit cube_long_wave (fun _ => a)

end C19Heisenberg
