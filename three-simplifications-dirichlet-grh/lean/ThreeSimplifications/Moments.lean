module

public import ThreeSimplifications.Mellin
public import ThreeSimplifications.Expansion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Set MeasureTheory

def mKernel (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-s - 1) * f x

def logWeight (n : ℕ) (x : ℝ) : ℝ := Real.log x ^ n / n.factorial

def mMoment (f : ℝ → ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), mKernel f s x * (logWeight n x : ℂ)

variable {s z : ℂ} {x : ℝ} {f : ℝ → ℝ}

theorem kernel_norm (f : ℝ → ℝ) (s : ℂ) (hx : 0 < x) :
    ‖mKernel f s x‖ = x ^ (-s.re - 1) * |f x| := by
  simp [mKernel, Complex.norm_cpow_eq_rpow_re_of_pos hx]

theorem kernel_shift (f : ℝ → ℝ) (s : ℂ) (a : ℝ) (hx : 0 < x) :
    ‖mKernel f s x‖ * Real.exp (Real.log x * a) = ‖mKernel f (s.re - a : ℝ) x‖ := by
  rw [kernel_norm f s hx, kernel_norm f _ hx, Complex.ofReal_re,
    ← Real.rpow_def_of_pos hx, mul_right_comm, ← Real.rpow_add hx]
  ring_nf

theorem kernel_expansion (f : ℝ → ℝ) (s z : ℂ) (hx : 0 < x) :
    HasSum (fun n ↦ mKernel f s x * (logWeight n x : ℂ) * z ^ n)
      (mKernel f (s - z) x) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((Real.log x : ℂ) * z)).mul_left
    (mKernel f s x)
  rw [Complex.exp_eq_exp_ℂ.symm] at h
  convert h using 1
  · ext n
    simp only [logWeight, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
    ring
  · unfold mKernel
    rw [Complex.ofReal_log hx.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), mul_right_comm _ (f x : ℂ),
      ← Complex.exp_add]
    ring_nf

theorem log_sum (f : ℝ → ℝ) (s z : ℂ) (hx : 1 < x) :
    HasSum (fun n ↦ ‖mKernel f s x * (logWeight n x : ℂ) * z ^ n‖)
      ‖mKernel f (s.re - ‖z‖ : ℝ) x‖ := by
  rw [← kernel_shift f s _ (zero_lt_one.trans hx)]
  have h := (NormedSpace.expSeries_div_hasSum_exp (Real.log x * ‖z‖)).mul_left ‖mKernel f s x‖
  rw [Real.exp_eq_exp_ℝ.symm] at h
  convert h using 1
  ext n
  have hw : 0 ≤ logWeight n x := div_nonneg (pow_nonneg (Real.log_nonneg hx.le) _) (by positivity)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    norm_pow, logWeight, mul_pow]
  ring

theorem moment_measurable (hi : IntegrableOn (mKernel f s) (Ioi 1)) (n : ℕ) :
    AEStronglyMeasurable (fun x ↦ mKernel f s x * (logWeight n x : ℂ)) (volume.restrict (Ioi 1)) := by
  exact hi.aestronglyMeasurable.mul (show Measurable (fun x ↦ (logWeight n x : ℂ)) by
    unfold logWeight; fun_prop).aestronglyMeasurable


theorem moment_expansion {b : ℝ} {M : ℂ → ℂ}
    (hm : ∀ w : ℂ, b < w.re → HasMellin (fun x ↦ (f x : ℂ)) w (M w))
    (hs : b < s.re) : Expansion (fun z ↦ M (s - z)) (mMoment f s) := by
  have hi : IntegrableOn (mKernel f s) (Ioi 1) := (hm s hs).1
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (sub_pos.mpr hs)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hs' : b < (s - z).re := by rw [Complex.sub_re]; linarith [Complex.re_le_norm z]
  have hu : IntegrableOn (mKernel f (s.re - ‖z‖ : ℝ)) (Ioi 1) :=
    (hm _ (by rw [Complex.ofReal_re]; linarith)).1
  let F := fun (n : ℕ) (x : ℝ) ↦ mKernel f s x * (logWeight n x : ℂ) * z ^ n
  have ht : HasSum (fun n ↦ ∫ x in Ioi (1 : ℝ), F n x) (∫ x in Ioi (1 : ℝ), mKernel f (s - z) x) := by
    apply hasSum_integral_of_dominated_convergence (fun n x ↦ ‖F n x‖)
    · exact fun n ↦ (moment_measurable hi n).mul_const _
    · exact fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (log_sum f s z hx).summable
    · apply hu.norm.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (log_sum f s z hx).tsum_eq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact kernel_expansion f s z (zero_lt_one.trans hx)
  rw [← (hm _ hs').2]
  simpa only [F, integral_mul_const, mMoment, mKernel] using ht

end ThreeSimplifications
