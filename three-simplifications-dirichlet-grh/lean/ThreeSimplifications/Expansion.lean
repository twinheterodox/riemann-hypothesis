module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Metric FormalMultilinearSeries

/-- A scalar power series at zero, with equality only required as a germ. -/
def Expansion (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ a n * z ^ n) (F z)

variable {F G : ℂ → ℂ} {a b : ℕ → ℂ} {R : ℝ} {p : ℂ}

theorem series_germ (h : Expansion F a) : HasFPowerSeriesAt F (ofScalars ℂ a) 0 := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp h
  let t : NNReal := ⟨r / 2, by positivity⟩
  have ht : 0 < (t : ℝ) := by change 0 < r / 2; positivity
  have ht' : (t : ℝ) < r := by change r / 2 < r; linarith
  have he : ((t : ℝ) : ℂ) ∈ ball 0 r := by simpa [mem_ball, abs_of_pos ht] using ht'
  refine ⟨t, (ofScalars ℂ a).le_radius_of_summable_norm ?_, by exact_mod_cast ht, ?_⟩
  · have hs := (hr' _ he).summable.norm
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      ofScalars_norm] using hs
  · intro y hy
    rw [← ENNReal.ofReal_coe_nnreal, eball_ofReal] at hy
    simp only [ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hr' _ (ball_subset_ball ht'.le hy)

theorem series_continue (h : Expansion F a) (hf : AnalyticOnNhd ℂ F (ball 0 R))
    (hp : p ∈ ball 0 R) : HasSum (fun n ↦ a n * p ^ n) (F p) := by
  let c := fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0
  have hs (w : ℂ) (hw : w ∈ ball 0 R) : HasSum (fun n ↦ c n * w ^ n) (F w) := by
    have H := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hw
    simpa only [c, sub_zero, smul_eq_mul, mul_left_comm, mul_assoc, mul_comm] using H
  have hr : 0 < R := (dist_nonneg (x := p) (y := 0)).trans_lt (mem_ball.mp hp)
  have hc : Expansion F c := Filter.eventually_of_mem (ball_mem_nhds _ hr) hs
  have he := ofScalars_series_injective ℂ ℂ
    ((series_germ h).eq_formalMultilinearSeries (series_germ hc))
  rw [he]
  exact hs _ hp

/-- Multiplication by a single linear factor in the local series. -/
def timesLinear (p : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => -p * a 0
  | n + 1 => a n - p * a (n + 1)

theorem expand_linear (h : Expansion F a) (q : ℂ) :
    Expansion (fun z ↦ (z - q) * F z) (timesLinear q a) := by
  filter_upwards [h] with z hz
  apply (hasSum_nat_add_iff' 1).mp
  have h₀ := (hasSum_nat_add_iff' 1).mpr hz
  convert (hz.mul_right z).sub (h₀.mul_left q) using 1
  · ext n
    simp only [timesLinear, pow_succ]
    ring
  · simp only [Finset.sum_range_one, timesLinear, pow_zero]
    ring

end ThreeSimplifications
