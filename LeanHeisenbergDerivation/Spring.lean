import LeanHeisenbergDerivation.Limit

/-! Identify the difference energy in the *unchanged* directed spring term. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology

namespace Packet
variable (p : Packet)

/-- A test direction at one instant. This does not change the field equations. -/
def perturbation (j : Axis) : State Site where
  psi := 0
  chi := fun x k => if k = j then p.f x else 0

def responseAt (q : State Site) (j : Axis) (x : Site) (d : Dir) : ℝ :=
  let U := fun t => substrateChiSpringBond (stateLine q (p.perturbation j) t)
    (infiniteC19Bond x d)
  U 1 + U (-1) - 2 * substrateChiSpringBond q (infiniteC19Bond x d)

private theorem polarize (u v : C3) :
    density (c3Line u v 1) + density (c3Line u v (-1)) - 2 * density u =
      2 * density v := by
  simp only [density, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [c3Line, c3Add, c3ScaleReal, Complex.normSq_apply]
  ring

theorem bond_response (q : State Site) (j : Axis) (x : Site) (d : Dir) :
    p.responseAt q j x d =
      c19Weight d * Complex.normSq (p.f (shift d x) - p.f x) := by
  let b := infiniteC19Bond x d
  let v := p.perturbation j
  have hv : density (chiBondFirstVariation v b) =
      Complex.normSq (p.f (shift d x) - p.f x) := by
    unfold density
    rw [Finset.sum_eq_single j]
    · simp [v, perturbation, chiBondFirstVariation, difference, b, infiniteC19Bond, shift]
    · intro k _ hk
      simp [v, perturbation, chiBondFirstVariation, difference, hk]
    · simp
  change b.weight / 2 * density (chiBondDifference (stateLine q v 1) b) +
    b.weight / 2 * density (chiBondDifference (stateLine q v (-1)) b) -
    2 * (b.weight / 2 * density (chiBondDifference q b)) = b.weight * _
  rw [chi_bond_state_line_exact, chi_bond_state_line_exact, ← hv,
    ← mul_add, mul_left_comm 2, ← mul_sub, polarize]
  ring

/-- Sum local differences before summing over space, even for an infinite background. -/
def springResponse (q : State Site) (j : Axis) : ℝ :=
  ∑ x ∈ p.s, ∑ d : Dir, p.responseAt q j x d

theorem response_off (q : State Site) (j : Axis) (x : Site) (hx : x ∉ p.s) (d : Dir) :
    p.responseAt q j x d = 0 := by
  simp [bond_response, p.halo x hx d, p.off x hx]

theorem spring_eq (q : State Site) (j : Axis) : p.springResponse q j = p.energy := by
  simp only [springResponse, bond_response, energy, changeSq, massSq, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem native_bound (q : State Site) (j a : Axis) :
    1/2 - p.springResponse q j / 48 ≤ p.product a := by
  rw [spring_eq]
  exact p.energy_bound a

end Packet

/-- Any limits of the reciprocally rescaled spreads obey the same bound.
No assumption of convergence is needed in the eventual inequality 'continuum'. -/
theorem limiting_spreads {p : ℕ → Packet} (q : ℕ → State Site) (j a : Axis)
    (h : Tendsto (fun n => (p n).springResponse (q n) j) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) {sx sp : ℝ}
    (hx : Tendsto (fun n => r n * (p n).spread (position a)) atTop (𝓝 sx))
    (hp : Tendsto (fun n => (p n).spread (momentum a) / r n) atTop (𝓝 sp)) :
    1/2 ≤ sx * sp := by
  have hw : LongWave p := by simpa only [Packet.spring_eq, LongWave] using h
  refine le_of_tendsto_of_tendsto (bound_limit hw (fun _ => a)) (hx.mul hp) ?_
  filter_upwards with n
  have hn := (hr n).ne'
  convert (p n).heisenberg a using 1
  unfold Packet.product
  field_simp

end C19Heisenberg
