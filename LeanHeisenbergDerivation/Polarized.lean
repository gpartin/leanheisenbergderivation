import LeanHeisenbergDerivation.Spin
import LeanHeisenbergDerivation.Optimal

/-! Sharpness on the same localized free rest spinor, for any polarization.
The envelope specifies a snapshot, with no claim of preserved localization. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

def polarized (p : Packet) (z : CubicalCell4) : SpinField :=
  fun x j => z j * p.f x

def restPacket (p : Packet) (q : UniformCell2) : SpinField :=
  localized p (fun _ : Unit => 0)
    (fun _ => nativePhaseOfFrequencyAmplitudes (shellEnergy 0) q (fun _ => 0))

theorem rest_eq (p : Packet) (q : UniformCell2) :
    restPacket p q = polarized p (spinor 0 q) := by
  funext x j
  simp [restPacket, localized, finiteSpectralDiracField, finiteFourierSynthesis,
    cubicLatticeCharacter, latticePhase, polarized, spinor, mul_comm]

theorem polarized_intensity (p : Packet) (z : CubicalCell4) :
    intensity p.s (polarized p z) = cubicalCell4Density z := by
  unfold intensity cubicalCell4Density
  refine Finset.sum_congr rfl fun j _ => ?_
  change massSq p.s (fun x => z j * p.f x) = _
  rw [mass_scale, show massSq p.s p.f = 1 from p.unit, mul_one]

theorem polarized_center (p : Packet) (z : CubicalCell4) (hz : 0 < cubicalCell4Density z)
    (a : Axis) (A : Field → Field) (hA : A = position a ∨ A = momentum a) :
    center p.s (polarized p z) A = p.mean A := by
  rw [center, polarized_intensity, div_eq_iff hz.ne', mul_comm]
  have hh (j : Fin 4) (x : Site) : A (channel (polarized p z) j) x = z j * A p.f x := by
    rcases hA with rfl | rfl
    · simp only [position, channel, polarized]
      ring
    · have he : response a (channel (polarized p z) j) x = z j * response a p.f x := by
        rw [response_formula, response_formula, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [channel, polarized]
        ring
      rw [momentum, momentum, he]
      ring
  rw [cubicalCell4Density, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Packet.mean, Packet.dot, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hh]
  simp [polarized, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem polarized_width (p : Packet) (z : CubicalCell4) (hz : 0 < cubicalCell4Density z)
    (a : Axis) (A : Field → Field) (hA : A = position a ∨ A = momentum a) :
    width p.s (polarized p z) A = p.spread A := by
  have h : (∑ j, massSq p.s (dev A (p.mean A) (channel (polarized p z) j))) =
      cubicalCell4Density z * p.spread A ^ 2 := by
    rw [cubicalCell4Density, Finset.sum_mul, p.spread_sq]
    exact Finset.sum_congr rfl fun j _ => dev_scale p.s a A hA _ p.f (z j)
  rw [width, polarized_center p z hz a A hA, h, polarized_intensity,
    Real.sqrt_mul hz.le, Real.sqrt_sq (show 0 ≤ p.spread A from Real.sqrt_nonneg _)]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hz).ne'

theorem rest_nonzero (q : UniformCell2) (hq : 0 < uniformCell2Density q) :
    0 < cubicalCell4Density (spinor 0 q) := by
  rw [(spinor_readings 0 q 0).1]
  exact mul_pos (shell_pos 0) hq

theorem rest_change (p : Packet) (q : UniformCell2) (hq : 0 < uniformCell2Density q)
    (a : Axis) : spinChange p.s (restPacket p q) a = p.directional a := by
  rw [rest_eq, spinChange, polarized_intensity, div_eq_iff (rest_nonzero q hq).ne',
    mul_comm, cubicalCell4Density, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => rough_scale p.s a p.f (spinor 0 q j)

/-- Both the lower bound and the actual product converge on this same family. -/
theorem dirac_sharp (q : UniformCell2) (hq : 0 < uniformCell2Density q) (a : ℕ → Axis) :
    (∀ n, 0 < intensity (bells n).s (restPacket (bells n) q)) ∧
    Tendsto (fun n => |1 - spinChange (bells n).s (restPacket (bells n) q) (a n) / 24| / 2)
      atTop (𝓝 (1/2)) ∧
    Tendsto (fun n =>
      width (bells n).s (restPacket (bells n) q) (position (a n)) *
      width (bells n).s (restPacket (bells n) q) (momentum (a n))) atTop (𝓝 (1/2)) := by
  have hz := rest_nonzero q hq
  refine ⟨fun n => ?_, ?_, ?_⟩
  · rw [rest_eq, polarized_intensity]
    exact hz
  · simp_rw [rest_change _ q hq]
    exact bound_limit bell_long a
  · refine (sharp a).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [rest_eq, polarized_width _ _ hz (a n) _ (Or.inl rfl),
      polarized_width _ _ hz (a n) _ (Or.inr rfl)]
    rfl

end C19Heisenberg
