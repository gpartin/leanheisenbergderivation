import LeanHeisenbergDerivation.Geometry

/-!
Finite-support packets on ℤ³. The finite set used for evaluation must include
every site where either the field or a one-step translation is nonzero.
No stencil is clipped or periodically identified.
-/
noncomputable section
namespace C19Heisenberg
open LeanDirac
open Complex (I)
open scoped ComplexConjugate

abbrev Dir := C19Neighbor

def shift (d : Dir) : Site ≃ Site where
  toFun x := infiniteC19Neighbor x d
  invFun x := infiniteC19Neighbor x (c19Reverse d)
  left_inv x := by ext a; simp [infiniteC19Neighbor, c19_reverse_coord]
  right_inv x := by ext a; simp [infiniteC19Neighbor, c19_reverse_coord]

def reverseDir : Dir ≃ Dir :=
  ⟨c19Reverse, c19Reverse, c19_reverse_involutive, c19_reverse_involutive⟩

def massSq (s : Finset Site) (f : Field) : ℝ := ∑ x ∈ s, Complex.normSq (f x)

def dev (A : Field → Field) (c : ℝ) (f : Field) : Field :=
  fun x => A f x - (c : ℂ) * f x

theorem mass_scale (s : Finset Site) (f : Field) (z : ℂ) :
    massSq s (fun x => z * f x) = Complex.normSq z * massSq s f := by
  simp only [massSq, map_mul, Finset.mul_sum]

theorem dev_scale (s : Finset Site) (a : Axis) (A : Field → Field)
    (hA : A = position a ∨ A = momentum a) (c : ℝ) (f : Field) (z : ℂ) :
    massSq s (dev A c (fun x => z * f x)) = Complex.normSq z * massSq s (dev A c f) := by
  rw [← mass_scale]
  congr 1
  funext x
  simp only [dev, operator_mul a A hA]
  ring

structure Packet where
  f : Field
  s : Finset Site
  off : ∀ x ∉ s, f x = 0
  halo : ∀ x ∉ s, ∀ d, f (shift d x) = 0
  unit : ∑ x ∈ s, Complex.normSq (f x) = 1

/-- Every finitely supported normalized packet admits such a window. -/
def packetOf (f : Field) (t : Finset Site) (off : ∀ x ∉ t, f x = 0)
    (h : ∑ x ∈ t, Complex.normSq (f x) = 1) : Packet := by
  classical
  let s := t ∪ Finset.univ.biUnion (fun d : Dir => t.image (shift d).symm)
  have sub : t ⊆ s := Finset.subset_union_left
  refine ⟨f, s, fun x hx => off x (fun ht => hx (sub ht)), ?_, ?_⟩
  · intro x hx d
    apply off
    intro hm
    exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d, Finset.mem_univ _, Finset.mem_image.mpr ⟨shift d x, hm, Equiv.symm_apply_apply _ _⟩⟩))
  · rw [← h]
    symm
    exact Finset.sum_subset sub (fun x _ hx => by simp [off x hx])

/-- Shift a weighted square without dropping a boundary contribution. -/
theorem translate_sq (p : Packet) (d : Dir) (g : Site → ℝ) :
    (∑ x ∈ p.s, g (shift d x) * Complex.normSq (p.f (shift d x))) =
      ∑ x ∈ p.s, g x * Complex.normSq (p.f x) := by
  have h := (shift d).tsum_eq (fun x => g x * Complex.normSq (p.f x))
  rw [tsum_eq_sum (s := p.s) (fun x hx => by simp [p.halo x hx d]),
    tsum_eq_sum (s := p.s) (fun x hx => by simp [p.off x hx])] at h
  exact h

namespace Packet
variable (p : Packet)

def dot (u v : Field) : ℂ := ∑ x ∈ p.s, conj (u x) * v x

def size (u : Field) : ℝ := Real.sqrt (massSq p.s u)

def mean (A : Field → Field) : ℝ := (p.dot p.f (A p.f)).re

def centered (A : Field → Field) : Field := dev A (p.mean A) p.f

def spread (A : Field → Field) : ℝ := p.size (p.centered A)

def product (a : Axis) : ℝ := p.spread (position a) * p.spread (momentum a)

theorem dot_bound (u v : Field) : ‖p.dot u v‖ ≤ p.size u * p.size v := by
  unfold dot size
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, Complex.norm_conj, massSq, Complex.sq_norm] using
    Real.sum_mul_le_sqrt_mul_sqrt p.s (fun x => ‖u x‖) (fun x => ‖v x‖)

/-- Only the first factor needs to vanish off the window and its halo. -/
theorem shift_pair (d : Dir) (v : Field) :
    ∑ x ∈ p.s, conj (p.f x) * v (shift d x) =
    ∑ x ∈ p.s, conj (p.f (shift (c19Reverse d) x)) * v x := by
  let g := fun x => conj (p.f x) * v (shift d x)
  have h := (shift d).symm.tsum_eq g
  rw [tsum_eq_sum (s := p.s) (f := g) (fun x hx => by simp [g, p.off x hx]),
      tsum_eq_sum (s := p.s) (f := fun x => g ((shift d).symm x))
        (fun x hx => by
          have hx' : p.f ((shift d).symm x) = 0 := p.halo x hx (c19Reverse d)
          simp [g, hx'])] at h
  simp only [g, Equiv.apply_symm_apply] at h
  exact h.symm

def coeff (a : Axis) (d : Dir) : ℂ :=
  -I * (c19Weight d : ℂ) * (c19Coord a d : ℂ) / 12

theorem momentum_sum (a : Axis) (f : Field) (x : Site) :
    momentum a f x = ∑ d : Dir, coeff a d * f (shift d x) := by
  simp only [momentum, response_formula, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  change _ = coeff a d * f (infiniteC19Neighbor x d)
  unfold coeff
  ring

theorem coeff_reverse (a : Axis) (d : Dir) : conj (coeff a (c19Reverse d)) = coeff a d := by
  simp only [coeff, c19_reverse_coord, c19_reverse_weight, Int.cast_neg, map_div₀,
    map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  ring

theorem symmetric (a : Axis) (v : Field) :
    p.dot p.f (momentum a v) = p.dot (momentum a p.f) v := by
  simp only [dot, momentum_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := p.s)]
  apply Fintype.sum_equiv reverseDir
  intro d
  change _ = ∑ x ∈ p.s, conj (coeff a (c19Reverse d) *
    p.f (shift (c19Reverse d) x)) * v x
  simp only [map_mul, coeff_reverse, mul_assoc]
  rw [← Finset.mul_sum, ← p.shift_pair d v, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem mean_momentum_real (a : Axis) :
    conj (p.dot p.f (momentum a p.f)) = p.dot p.f (momentum a p.f) := by
  conv_rhs => rw [p.symmetric a p.f]
  simp only [dot, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem mean_position_real (a : Axis) :
    conj (p.dot p.f (position a p.f)) = p.dot p.f (position a p.f) := by
  simp only [dot, position, map_sum, map_mul, starRingEnd_self_apply, map_intCast]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The full centered sums have no omitted contribution outside the window. -/
theorem full_spreads (a : Axis) (x : Site) (hx : x ∉ p.s) :
    p.centered (position a) x = 0 ∧ p.centered (momentum a) x = 0 := by
  simp [centered, dev, position, p.off x hx, momentum_sum, p.halo x hx]

theorem centered_identity (a : Axis) :
    p.dot (p.centered (position a)) (p.centered (momentum a)) -
      p.dot (p.centered (momentum a)) (p.centered (position a)) =
        I * p.dot p.f (overlap a a p.f) := by
  have hm := p.symmetric a p.f
  have hp := p.symmetric a (position a p.f)
  calc
    _ = p.dot p.f (position a (momentum a p.f)) - p.dot (momentum a p.f) (position a p.f)
        - (p.mean (position a) : ℂ) * (p.dot p.f (momentum a p.f) - p.dot (momentum a p.f) p.f) := by
      simp only [dot, centered, dev, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [position, map_sub, map_mul, Complex.conj_ofReal, map_intCast]
      ring
    _ = _ := by
      rw [hm, sub_self, mul_zero, sub_zero, ← hp]
      simp only [dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_sub, commutator]
      ring

theorem uncertainty (a : Axis) :
    ‖p.dot p.f (overlap a a p.f)‖ / 2 ≤ p.product a := by
  have h := p.centered_identity a
  have b := norm_sub_le (p.dot (p.centered (position a)) (p.centered (momentum a)))
    (p.dot (p.centered (momentum a)) (p.centered (position a)))
  rw [h, norm_mul, Complex.norm_I, one_mul] at b
  have k := b.trans (add_le_add (p.dot_bound _ _) (p.dot_bound _ _))
  unfold product spread
  linarith

end Packet
end C19Heisenberg
