module

public import ThreeSimplifications.Expansion

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Metric Finset

/-- A run of small terms ending at each N j. Its length need only tend to infinity. -/
def LocalGap (N : ℕ → ℕ) (p : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun j ↦ a (N j - k) * p ^ (N j - k)) atTop (𝓝 0)

variable {F G : ℂ → ℂ} {a : ℕ → ℂ} {p : ℂ} {R : ℝ} {N : ℕ → ℕ}

theorem linear_gap (hn : Tendsto N atTop atTop) (h : LocalGap N p a) (q : ℂ) :
    LocalGap N p (timesLinear q a) := by
  intro k
  have ht := ((h (k + 1)).mul_const p).sub ((h k).const_mul q)
  simp only [zero_mul, mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop (k + 1))] with j hj
  rw [show N j - k = N j - (k + 1) + 1 by omega, timesLinear, pow_succ]
  ring

theorem power_gap (hn : Tendsto N atTop atTop) (h : LocalGap N p a)
    (he : Expansion F a) (q : ℂ) (m : ℕ) :
    ∃ b, Expansion (fun z ↦ (z - q) ^ m * F z) b ∧ LocalGap N p b := by
  induction m with
  | zero => exact ⟨a, by simpa using he, h⟩
  | succ m ih =>
    obtain ⟨b, hb, hg⟩ := ih
    refine ⟨_, ?_, linear_gap hn hg q⟩
    simpa only [pow_succ', mul_assoc] using expand_linear hb q

theorem telescoped_series (p : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (n + 1), timesLinear p a i * p ^ i) = -(a n * p ^ n) * p := by
  induction n with
  | zero => simp [timesLinear, mul_comm]
  | succ n ih =>
    rw [sum_range_succ, ih, timesLinear, pow_succ]
    ring

/-- If the local expansion has a gap, an analytic extension of its product
with z - p must vanish at p. -/
theorem gap_vanishes (hn : Tendsto N atTop atTop) (h : LocalGap N p a)
    (he : Expansion F a) (hg : AnalyticOnNhd ℂ G (ball 0 R)) (hp : p ∈ ball 0 R)
    (heq : G =ᶠ[𝓝 0] fun z ↦ (z - p) * F z) : G p = 0 := by
  have hs : Expansion G (timesLinear p a) := by
    filter_upwards [heq, expand_linear he p] with z hz h₀
    exact hz.symm ▸ h₀
  have ht := (series_continue hs hg hp).tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun j ↦ Nat.le_succ (N j)) hn)
  simp only [Function.comp_def, telescoped_series] at ht
  have hu := (h 0).neg.mul_const p
  simp only [Nat.sub_zero, neg_zero, zero_mul] at hu
  exact tendsto_nhds_unique ht hu

end ThreeSimplifications
