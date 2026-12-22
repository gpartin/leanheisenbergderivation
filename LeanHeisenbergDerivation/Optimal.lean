import LeanHeisenbergDerivation.Axis

/-! The product itself approaches the limiting lower bound on every axis. -/
noncomputable section
namespace C19Heisenberg
open LeanDirac Filter Topology

theorem bell_upper (n : ℕ) (hn : 1 ≤ n) (a : Axis) : (bells n).product a ≤ 1/2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 4 * (n : ℝ) - 2 := by linarith
  have hx := (bells n).min_moment (position a) (n / 2)
  rw [Packet.bell_position] at hx
  have hs := (mul_le_mul_of_nonneg_left hx hpos.le).trans_eq (bell_variance n a)
  have hp := axial_bound (bells n) a
  rw [bell_diff] at hp
  have he := mul_le_mul hs hp (sq_nonneg _) (by positivity)
  have hb : ((bells n).product a)^2 ≤ (1/2:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hpos
    rw [Packet.product, mul_pow, ← mul_assoc]
    refine he.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < n + 1)]
    nlinarith
  nlinarith

theorem sharp (a : ℕ → Axis) :
    Tendsto (fun n => (bells n).product (a n)) atTop (𝓝 (1/2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (bound_limit bell_long a) tendsto_const_nhds
    (Eventually.of_forall fun n => (bells n).heisenberg (a n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact bell_upper n hn _

/-- No larger asymptotic constant works even on one chosen coordinate. -/
theorem optimal (a : Axis) (c : ℝ) :
    (∀ p : ℕ → Packet, LongWave p → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, c - ε ≤ (p n).product a) ↔ c ≤ 1/2 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop 1).and
      (h bells bell_long ((c - 1/2) / 2) (by linarith))).exists
    linarith [bell_upper n hn a]
  · intro h p hp ε hε
    filter_upwards [continuum hp ε hε] with n hn
    linarith [hn a]

end C19Heisenberg
