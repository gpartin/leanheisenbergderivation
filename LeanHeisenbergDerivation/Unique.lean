import LeanHeisenbergDerivation.Current

/-! Two constant reference phases suffice to identify the readout. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac
open Complex (I)

def flux (a : Axis) (f : Field) (x : Site) : ℝ :=
  -1 / 2 * ∑ d : Dir, (c19Coord a d : ℝ) *
    uniformNativeOutwardBondCurrent (c19Weight d) (f x) (f (infiniteC19Neighbor x d))

def represents (a : Axis) (P : Field → Field) : Prop :=
  (∀ (f : Field) (c : ℂ), P (fun x => f x + c) = P f) ∧
  ∀ f x, flux a f x = 12 * (star (f x) * P f x).re

theorem represents_momentum (a : Axis) : represents a (momentum a) := by
  refine ⟨fun f c => ?_, local_bond_identity a⟩
  funext x
  simp only [momentum, response_formula, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, first, zero_mul, mul_zero, add_zero]

theorem unique_momentum (a : Axis) (P : Field → Field) :
    represents a P ↔ P = momentum a := by
  refine ⟨fun hp => ?_, fun h => h.symm ▸ represents_momentum a⟩
  funext f x
  have hm := represents_momentum a
  have get (z : ℂ) : (star z * P f x).re = (star z * momentum a f x).re := by
    have h := (hp.2 (fun y => f y + (z - f x)) x).symm.trans
      (hm.2 (fun y => f y + (z - f x)) x)
    rw [hp.1, hm.1, show f x + (z - f x) = z by ring] at h
    linarith
  exact Complex.ext (by simpa using get 1) (by simpa [Complex.mul_re] using get I)


/-- The current conversion is fixed by a single unit phase ramp at the origin.
The test field need not be a normalizable state. -/
theorem unique_gain (a : Axis) (P : Field → Field) (g : ℝ) :
    ((∀ (f : Field) (c : ℂ), P (fun x => f x + c) = P f) ∧
      P (fun x => 1 + I * (x a : ℂ)) 0 = 1 ∧
      ∀ f x, flux a f x = g * (star (f x) * P f x).re) ↔
    g = 12 ∧ P = momentum a := by
  have hr : momentum a (fun x => 1 + I * (x a : ℂ)) 0 = 1 := by
    rw [momentum, response_affine, ite_eq_left rfl]
    linear_combination -Complex.I_sq
  constructor
  · rintro ⟨h, hu, hf⟩
    have he := (hf (fun x => 1 + I * (x a : ℂ)) 0).symm.trans
      ((represents_momentum a).2 _ _)
    rw [hu, hr] at he
    have hg : g = 12 := by simpa using he
    subst g
    exact ⟨rfl, (unique_momentum a P).mp ⟨h, hf⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(represents_momentum a).1, hr, (represents_momentum a).2⟩

/-- Without reference invariance the current cannot detect an imaginary diagonal. -/
theorem current_ambiguity (a : Axis) :
    ∃ P : Field → Field, P ≠ momentum a ∧
      ∀ f x, flux a f x = 12 * (star (f x) * P f x).re := by
  refine ⟨fun f x => momentum a f x + I * f x, ?_, ?_⟩
  · intro he
    have h := congrFun (congrFun he (fun _ => 1)) 0
    simp [Complex.I_ne_zero] at h
  · intro f x
    rw [(represents_momentum a).2]
    simp [Complex.mul_re, Complex.mul_im]
    ring

end C19Heisenberg
