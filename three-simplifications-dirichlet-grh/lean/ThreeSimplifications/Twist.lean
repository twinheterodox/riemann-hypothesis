module

public import ThreeSimplifications.Ramp
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public section
noncomputable section
namespace ThreeSimplifications

open MeasureTheory Set DirichletCharacter

theorem ramp_kernel_norm (n : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (‖rampKernel n s x‖ : ℂ) = rampKernel n (s.re : ℂ) x := by
  simp only [rampKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, ramp, Complex.norm_real,
    Real.norm_of_nonneg (le_max_right _ _), Complex.ofReal_mul, Complex.ofReal_cpow hx.le,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_one]

theorem weighted_ramp_norm (f : ℕ → ℂ) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi 1, ‖f n * rampKernel n s x‖) =
      ‖LSeries.term f s n‖ / ‖(s.re : ℂ) * (s.re - 1 : ℂ)‖ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ramp_zero, LSeries.term_def]
  have he : (↑(∫ x in Ioi 1, ‖rampKernel n s x‖) : ℂ) =
      ∫ x in Ioi 1, rampKernel n (s.re : ℂ) x := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ramp_kernel_norm n s
      (zero_lt_one.trans (mem_Ioi.mp hx))
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ramp_integral hn (s := (s.re : ℂ)) hs] at he
  have hu := congrArg norm he
  rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    norm_div, norm_div, norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Complex.ofReal_re] at hu
  simp_rw [norm_mul (f n)]
  rw [integral_const_mul, hu, LSeries.term_def, ite_eq_right hn.ne', norm_div,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  ring

theorem kernel_summable (f : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) (hf : LSeriesSummable f s) :
    Summable fun n ↦ ∫ x in Ioi 1, ‖f n * rampKernel n s x‖ := by
  exact ((show Summable (LSeries.term f s) from hf).norm.div_const
    ‖(s.re : ℂ) * (s.re - 1 : ℂ)‖).congr fun n ↦ (weighted_ramp_norm f n hs).symm

theorem abs_summable_integrable {μ : Measure ℝ} {F : ℕ → ℝ → ℂ}
    (hi : ∀ n, Integrable (F n) μ)
    (hs : Summable fun n ↦ ∫ x, ‖F n x‖ ∂μ) :
    Integrable (fun x ↦ ∑' n, F n x) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun n ↦ (hi n).1, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun _ ↦ eNorm_tsum_le_tsum_eNorm))
  rw [lintegral_tsum (f := fun i x ↦ ‖F i x‖ₑ) fun i ↦ (hi i).aestronglyMeasurable.eNorm]
  have he : ∀ n, (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
    intro n
    rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
    simp
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

def smoothedSum (f : ℕ → ℂ) (x : ℝ) : ℂ := ∑' n, f n * ramp n x

theorem smoothed_integral (f : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) (hf : LSeriesSummable f s) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * smoothedSum f x) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) * smoothedSum f x) = LSeries f s / (s * (s - 1)) := by
  let F := fun (n : ℕ) (x : ℝ) ↦ f n * rampKernel n s x
  have hi : ∀ n, IntegrableOn (F n) (Ioi 1) := fun n ↦ (ramp_integrable n hs).const_mul _
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * smoothedSum f x) =
      fun x ↦ ∑' n, F n x := by
    funext x
    rw [smoothedSum, ← tsum_mul_left]
    exact tsum_congr fun n ↦ mul_left_comm _ _ _
  rw [he]
  refine ⟨abs_summable_integrable hi (kernel_summable f hs hf), ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi (kernel_summable f hs hf), LSeries,
    ← tsum_div_const]
  apply tsum_congr
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ramp_zero, F, LSeries.term_def]
  unfold F
  rw [integral_const_mul, ramp_integral hn hs, LSeries.term_def, ite_eq_right hn.ne']
  ring

variable {q : ℕ} [NeZero q]

def twistedMangoldt (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * ↑(ArithmeticFunction.vonMangoldt n)

def primeSum (χ : DirichletCharacter ℂ q) := smoothedSum (twistedMangoldt χ)

/-- The Mellin integral of the uncentered character sum converges absolutely
and equals the logarithmic derivative with its smoothing factor. -/
theorem prime_transform (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * primeSum χ x) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) * primeSum χ x) =
      logDeriv (LFunction χ) s / (s * (1 - s)) := by
  obtain ⟨hi, he⟩ := smoothed_integral (twistedMangoldt χ) hs
    (LSeriesSummable_twist_vonMangoldt χ hs)
  refine ⟨hi, he.trans ?_⟩
  have hm : LSeries (twistedMangoldt χ) s =
      -deriv (LFunction χ) s / LFunction χ s := by
    rw [deriv_LFunction_eq_deriv_LSeries _ hs, LFunction_eq_LSeries _ hs]
    exact LSeries_twist_vonMangoldt_eq χ hs
  rw [hm, logDeriv_apply, show (1 : ℂ) - s = -(s - 1) by ring,
    mul_neg, div_neg, neg_div, neg_div]

end ThreeSimplifications
