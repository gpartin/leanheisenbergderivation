import LeanHeisenbergDerivation.Dirac
import LeanHeisenbergDerivation.Variance

/-! Four-component uncertainty with a single shared center and norm. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

def massSq (s : Finset Site) (f : Field) : ℝ := ∑ x ∈ s, Complex.normSq (f x)

def dev (A : Field → Field) (c : ℝ) (f : Field) : Field :=
  fun x => A f x - (c : ℂ) * f x

def rough (s : Finset Site) (a : Axis) (f : Field) : ℝ :=
  ∑ d, weight a d * massSq s (fun x => f (shift d x) - f x)

theorem mass_scale (s : Finset Site) (f : Field) (z : ℂ) :
    massSq s (fun x => z * f x) = Complex.normSq z * massSq s f := by
  simp only [massSq, map_mul, Finset.mul_sum]

theorem dev_scale (s : Finset Site) (a : Axis) (A : Field → Field)
    (hA : A = position a ∨ A = momentum a) (c : ℝ) (f : Field) (z : ℂ) :
    massSq s (dev A c (fun x => z * f x)) = Complex.normSq z * massSq s (dev A c f) := by
  rw [← mass_scale]
  congr 1
  funext x
  rcases hA with rfl | rfl
  · simp only [dev, position]
    ring
  · have e : response a (fun y => z * f y) x = z * response a f x := by
      rw [response_formula, response_formula, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [dev, momentum, e]
    ring

theorem rough_scale (s : Finset Site) (a : Axis) (f : Field) (z : ℂ) :
    rough s a (fun x => z * f x) = Complex.normSq z * rough s a f := by
  simp only [rough, ← mul_sub, mass_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem component_bound (s : Finset Site) (f : Field)
    (hoff : ∀ x ∉ s, f x = 0) (hh : ∀ x ∉ s, ∀ d, f (shift d x) = 0)
    (a : Axis) (b c : ℝ) :
    |massSq s f - rough s a f / 24| / 2 ≤
      Real.sqrt (massSq s (dev (position a) b f)) *
      Real.sqrt (massSq s (dev (momentum a) c f)) := by
  have hn (g : Field) : 0 ≤ massSq s g :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases (hn f).eq_or_lt with h | h
  · have hz : f = 0 := by
      funext x
      by_cases hx : x ∈ s
      · have he := Finset.single_le_sum (s := s) (f := fun y => Complex.normSq (f y))
          (fun _ _ => Complex.normSq_nonneg _) hx
        exact Complex.normSq_eq_zero.mp (le_antisymm (he.trans_eq h.symm)
          (Complex.normSq_nonneg _))
      · exact hoff x hx
    rw [hz]
    simp only [massSq, rough, Pi.zero_apply, sub_zero, Complex.normSq_zero, mul_zero,
      Finset.sum_const_zero, zero_div, abs_zero]
    positivity
  let z : ℂ := ↑((Real.sqrt (massSq s f))⁻¹)
  have hq : Complex.normSq z = (massSq s f)⁻¹ := by
    unfold z
    rw [Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt h.le]
  let p : Packet :=
    ⟨fun x => z * f x, s, fun x hx => by simp [hoff x hx],
      fun x hx d => by simp [hh x hx d], by
        change massSq s (fun x => z * f x) = 1
        rw [mass_scale, hq, inv_mul_cancel₀ h.ne']⟩
  have hx := p.min_moment (position a) b
  have hy := p.min_moment (momentum a) c
  change _ ≤ massSq s (dev (position a) b (fun x => z * f x)) at hx
  change _ ≤ massSq s (dev (momentum a) c (fun x => z * f x)) at hy
  rw [dev_scale s a _ (Or.inl rfl), hq] at hx
  rw [dev_scale s a _ (Or.inr rfl), hq] at hy
  have hu := p.heisenberg a
  change |1 - rough s a (fun x => z * f x) / 24| / 2 ≤ _ at hu
  rw [rough_scale, hq, show 1 - (massSq s f)⁻¹ * rough s a f / 24 =
      (massSq s f)⁻¹ * (massSq s f - rough s a f / 24) by field_simp,
    abs_mul, abs_of_pos (inv_pos.mpr h), mul_div_assoc] at hu
  have hprod := hu.trans (mul_le_mul (le_of_sq_le_sq (hx.trans_eq
    (Real.sq_sqrt (mul_nonneg (inv_pos.mpr h).le (hn _))).symm) (Real.sqrt_nonneg _))
    (le_of_sq_le_sq (hy.trans_eq
    (Real.sq_sqrt (mul_nonneg (inv_pos.mpr h).le (hn _))).symm) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (inv_pos.mpr h).le, Real.sqrt_mul (inv_pos.mpr h).le,
    mul_mul_mul_comm, ← sq, Real.sq_sqrt (inv_pos.mpr h).le] at hprod
  exact le_of_mul_le_mul_left hprod (inv_pos.mpr h)

abbrev SpinField := Site → CubicalCell4

def channel (F : SpinField) (j : Fin 4) : Field := fun x => F x j

def intensity (s : Finset Site) (F : SpinField) : ℝ := ∑ j, massSq s (channel F j)

def center (s : Finset Site) (F : SpinField) (A : Field → Field) : ℝ :=
  (∑ j, ∑ x ∈ s, (conj (F x j) * A (channel F j) x).re) / intensity s F

def width (s : Finset Site) (F : SpinField) (A : Field → Field) : ℝ :=
  Real.sqrt (∑ j, massSq s (dev A (center s F A) (channel F j))) /
    Real.sqrt (intensity s F)

def spinChange (s : Finset Site) (F : SpinField) (a : Axis) : ℝ :=
  (∑ j, rough s a (channel F j)) / intensity s F

theorem intensity_eq (s : Finset Site) (F : SpinField) :
    intensity s F = ∑ x ∈ s, cubicalCell4Density (F x) := by
  unfold intensity massSq channel cubicalCell4Density
  rw [Finset.sum_comm]

/-- All components use the same two means, even for interfering inputs. -/
theorem four_component (s : Finset Site) (F : SpinField)
    (hoff : ∀ x ∉ s, F x = 0) (hh : ∀ x ∉ s, ∀ d, F (shift d x) = 0)
    (hn : 0 < intensity s F) (a : Axis) :
    |1 - spinChange s F a / 24| / 2 ≤ width s F (position a) * width s F (momentum a) := by
  let u := fun j => massSq s (dev (position a) (center s F (position a)) (channel F j))
  let v := fun j => massSq s (dev (momentum a) (center s F (momentum a)) (channel F j))
  have hu (j) : 0 ≤ u j := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hv (j) : 0 ≤ v j := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h :
      |intensity s F - (∑ j, rough s a (channel F j)) / 24| / 2 ≤
        Real.sqrt (∑ j, u j) * Real.sqrt (∑ j, v j) := by
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (v j))
    simp only [Real.sq_sqrt (hu _), Real.sq_sqrt (hv _)] at cs
    unfold intensity
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [Finset.sum_div]
    exact (Finset.sum_le_sum fun j _ => component_bound s (channel F j)
      (fun x hx => by simp [channel, hoff x hx])
      (fun x hx d => by simp [channel, hh x hx d]) a _ _).trans cs
  unfold width spinChange
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hn.le,
    show 1 - (∑ j, rough s a (channel F j)) / intensity s F / 24 =
      (intensity s F - (∑ j, rough s a (channel F j)) / 24) / intensity s F by
        field_simp, abs_div, abs_of_pos hn, div_right_comm]
  exact div_le_div_of_nonneg_right h hn.le

variable {M : Type} [Fintype M]

/-- Form the full spectral wave before localization. Every difference acts
on the product, including the boundary of the envelope. -/
def localized (p : Packet) (k : M → LatticeMomentum) (phase : M → UniformTwoChannelPhase) :
    SpinField := fun x j => p.f x *
      finiteSpectralDiracField chi0 (fun i => shellEnergy (k i)) k phase x j

theorem dirac_uncertainty (p : Packet) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (hn : 0 < intensity p.s (localized p k phase))
    (a : Axis) :
    let F := localized p k phase
    |1 - spinChange p.s F a / 24| / 2 ≤
      width p.s F (position a) * width p.s F (momentum a) := by
  exact four_component p.s (localized p k phase)
    (fun x hx => by funext j; simp [localized, p.off x hx])
    (fun x hx d => by funext j; simp [localized, p.halo x hx d]) hn a

end C19Heisenberg
