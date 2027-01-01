/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanHeisenbergDerivation.Example
import Physlib.QuantumMechanics.Operators.Uncertainty
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Independent operator uncertainty comparison

The original position and spring-derived momentum act on the infinite lattice.
For an actual normalized finite-support packet, include the one-step halo in
the finite Hilbert space. Compression at that window exactly preserves both
operator images of the prepared packet. The independently defined Physlib
expectation, standard deviation, centered commutator, and covariance thus
have the original native values; Physlib supplies the strengthened inequality.
No canonical commutator is assumed at finite spacing.
-/

noncomputable section
namespace C19Heisenberg.PhyslibComparison
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
open Filter Topology

abbrev Window (p : Packet) := EuclideanSpace ℂ ↥p.s

def read (p : Packet) (f : Field) : Window p :=
  WithLp.toLp 2 (fun x => f x.val)

def extend (p : Packet) (v : Window p) : Field :=
  fun x => if hx : x ∈ p.s then v ⟨x, hx⟩ else 0

@[simp] theorem read_apply (p : Packet) (f : Field) (x : ↥p.s) :
    read p f x = f x.val := rfl

theorem extend_read_state (p : Packet) : extend p (read p p.f) = p.f := by
  funext x
  by_cases hx : x ∈ p.s
  · simp [extend, hx]
  · simp [extend, hx, p.off x hx]

theorem extend_add (p : Packet) (v w : Window p) :
    extend p (v + w) = fun x => extend p v x + extend p w x := by
  funext x
  by_cases hx : x ∈ p.s <;> simp [extend, hx]

theorem extend_smul (p : Packet) (c : ℂ) (v : Window p) :
    extend p (c • v) = fun x => c * extend p v x := by
  funext x
  by_cases hx : x ∈ p.s <;> simp [extend, hx, smul_eq_mul]

theorem read_inner (p : Packet) (u v : Field) :
    ⟪read p u, read p v⟫_ℂ = p.dot u v := by
  rw [PiLp.inner_apply]
  simp only [read_apply, RCLike.inner_apply', Packet.dot, Finset.univ_eq_attach]
  exact Finset.sum_attach p.s (fun x => conj (u x) * v x)

theorem read_norm_sq (p : Packet) (u : Field) :
    ‖read p u‖ ^ 2 = massSq p.s u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [read_apply, Complex.sq_norm, massSq, Finset.univ_eq_attach]
  exact Finset.sum_attach p.s (fun x => Complex.normSq (u x))

theorem normalized_state (p : Packet) : ‖read p p.f‖ = 1 := by
  have h := read_norm_sq p p.f
  rw [massSq, p.unit] at h
  nlinarith [norm_nonneg (read p p.f)]

def observable (a : Axis) (isMomentum : Bool) : Field → Field :=
  if isMomentum then momentum a else position a

theorem observable_add (a : Axis) (b : Bool) (u v : Field) (x : Site) :
    observable a b (fun y => u y + v y) x =
      observable a b u x + observable a b v x := by
  cases b
  · simp [observable, position, mul_add]
  · simp [observable, Packet.momentum_sum, mul_add, Finset.sum_add_distrib]

theorem observable_mul (a : Axis) (b : Bool) (u : Field) (c : ℂ) (x : Site) :
    observable a b (fun y => c * u y) x = c * observable a b u x := by
  apply operator_mul a (observable a b) _ u c x
  cases b <;> simp [observable]

/-- Actual zero-extension followed by the native observable, then restriction.
No stencil wrap or replacement of the prepared packet is performed. -/
def compressed (p : Packet) (a : Axis) (b : Bool) : Window p →ₗ.[ℂ] Window p where
  domain := ⊤
  toFun := {
    toFun := fun v => read p (observable a b (extend p v.val))
    map_add' := by
      intro u v
      ext x
      simp only [Submodule.coe_add, read_apply, extend_add, observable_add]
      rfl
    map_smul' := by
      intro c v
      ext x
      simp only [Submodule.coe_smul, read_apply, extend_smul, observable_mul]
      rfl
  }

def state (p : Packet) (a : Axis) (b : Bool) : (compressed p a b).domain :=
  ⟨read p p.f, by exact Submodule.mem_top⟩

theorem image_eq (p : Packet) (a : Axis) (b : Bool) :
    compressed p a b (state p a b) = read p (observable a b p.f) := by
  change read p (observable a b (extend p (read p p.f))) = _
  rw [extend_read_state]

theorem mean_eq (p : Packet) (a : Axis) (b : Bool) :
    LinearPMap.expectedValue (compressed p a b) (state p a b) =
      p.mean (observable a b) := by
  unfold LinearPMap.expectedValue
  rw [image_eq]
  change (⟪read p p.f, read p (observable a b p.f)⟫_ℂ).re = _
  rw [read_inner, Packet.mean]

theorem centered_eq (p : Packet) (a : Axis) (b : Bool) :
    LinearPMap.centered (compressed p a b) (state p a b) =
      read p (p.centered (observable a b)) := by
  unfold LinearPMap.centered
  rw [image_eq, mean_eq]
  ext x
  change observable a b p.f x.val - (p.mean (observable a b) : ℂ) * p.f x.val =
    p.centered (observable a b) x.val
  rfl

theorem variance_eq (p : Packet) (a : Axis) (b : Bool) :
    LinearPMap.variance (compressed p a b) (state p a b) =
      p.spread (observable a b) ^ 2 := by
  rw [LinearPMap.variance_eq_centered_norm_sq, centered_eq, read_norm_sq]
  unfold Packet.spread Packet.size
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).symm

theorem deviation_eq (p : Packet) (a : Axis) (b : Bool) :
    LinearPMap.standardDeviation (compressed p a b) (state p a b) =
      p.spread (observable a b) := by
  unfold LinearPMap.standardDeviation
  rw [variance_eq]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

theorem common_domain (p : Packet) (a : Axis) :
    ((state p a false : (compressed p a false).domain) : Window p) ∈
      (compressed p a true).domain := by
  exact Submodule.mem_top

/-- The native spring overlap is the actual centered commutator in Physlib.
In particular its value is state dependent: it is not silently set to one. -/
theorem centered_commutator_eq (p : Packet) (a : Axis) :
    LinearPMap.centeredCommutatorExpectation (compressed p a false)
      (compressed p a true) (state p a false) (common_domain p a) =
        I * ((1 - p.directional a / 24 : ℝ) : ℂ) := by
  unfold LinearPMap.centeredCommutatorExpectation
  change ⟪LinearPMap.centered (compressed p a false) (state p a false),
    LinearPMap.centered (compressed p a true) (state p a true)⟫_ℂ -
    ⟪LinearPMap.centered (compressed p a true) (state p a true),
    LinearPMap.centered (compressed p a false) (state p a false)⟫_ℂ = _
  simp only [centered_eq, read_inner, observable, Bool.false_eq_true, ite_false, ite_true]
  rw [p.centered_identity, p.exact_overlap]

theorem covariance_eq (p : Packet) (a : Axis) :
    LinearPMap.covariance (compressed p a false) (compressed p a true)
      (state p a false) (common_domain p a) =
        (p.dot (p.centered (position a)) (p.centered (momentum a))).re := by
  unfold LinearPMap.covariance
  change (⟪LinearPMap.centered (compressed p a false) (state p a false),
    LinearPMap.centered (compressed p a true) (state p a true)⟫_ℂ).re = _
  simp only [centered_eq, read_inner, observable, Bool.false_eq_true, ite_false, ite_true]

/-- The strengthened Robertson–Schrödinger bound, with native covariance and
the exact noncanonical state-dependent coefficient. This invokes the external
library, not the existing native inequality. -/
theorem robertson_schrodinger (p : Packet) (a : Axis) :
    (p.dot (p.centered (position a)) (p.centered (momentum a))).re ^ 2 +
      ((1 - p.directional a / 24) / 2) ^ 2 ≤ (p.product a) ^ 2 := by
  have h := LinearPMap.state_uncertainty_squared_with_covariance_of_centered_commutator
    (compressed p a false) (compressed p a true) (state p a false)
    (common_domain p a) (centered_commutator_eq p a)
  change LinearPMap.covariance (compressed p a false) (compressed p a true)
    (state p a false) (common_domain p a) ^ 2 + _ ≤
      LinearPMap.variance (compressed p a false) (state p a false) *
        LinearPMap.variance (compressed p a true) (state p a true) at h
  simp only [covariance_eq, variance_eq] at h
  simpa [Packet.product, observable, mul_pow] using h

/-- Direct application of the independent standard-deviation theorem to any
prepared finite packet. The two standard deviations are not stipulated. -/
theorem imported_standard_bound (p : Packet) (a : Axis) :
    |1 - p.directional a / 24| / 2 ≤
      LinearPMap.standardDeviation (compressed p a false) (state p a false) *
      LinearPMap.standardDeviation (compressed p a true) (state p a true) :=
  LinearPMap.state_uncertainty_of_centered_commutator
    (compressed p a false) (compressed p a true) (state p a false)
    (common_domain p a) (centered_commutator_eq p a)

theorem native_standard_bound_from_import (p : Packet) (a : Axis) :
    |1 - p.directional a / 24| / 2 ≤ p.product a := by
  have h := imported_standard_bound p a
  simp only [deviation_eq] at h
  simpa [Packet.product, observable] using h

/-- The state-dependent imported lower bound, separated from the packet data. -/
def lowerBound (p : Packet) (a : Axis) : ℝ := |1 - p.directional a / 24| / 2

/-- A genuine native growing cube family has a strictly positive imported lower
bound. The witness uses the proved native cube bound limit, not an assumption
about the independent operator. -/
theorem cube_positive (a : Axis) : ∀ᶠ n : ℕ in atTop, (1/4 : ℝ) < lowerBound (cube (n+1)) a := by
  have hh : Tendsto (fun n => lowerBound (cube (n+1)) a) atTop (𝓝 (1/2 : ℝ)) := cube_bound_limit a
  exact hh.eventually (gt_mem_nhds (by norm_num : (1/4 : ℝ) < 1/2))

/-- An arbitrary actual packet satisfying the nontrivial lower bound also
satisfies the independent standard-deviation inequality. -/
theorem positive_imported_bound (p : Packet) (a : Axis) (h : (1/4 : ℝ) < lowerBound p a) :
    (1/4 : ℝ) < p.product a :=
  lt_of_lt_of_le h (native_standard_bound_from_import p a)

/-- A concrete normalized packet with positive imported deviation product
exists for every direction, extracted from the actual growing cube family. -/
theorem nontrivial_witness (a : Axis) :
    ∃ p : Packet, (1/4 : ℝ) < lowerBound p a ∧ lowerBound p a ≤ p.product a := by
  obtain ⟨n, hn⟩ := (cube_positive a).exists
  exact ⟨cube (n+1), hn, native_standard_bound_from_import (cube (n+1)) a⟩

end C19Heisenberg.PhyslibComparison
