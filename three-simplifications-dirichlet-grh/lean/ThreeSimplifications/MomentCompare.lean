module

public import ThreeSimplifications.WeightedMoment

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Set MeasureTheory

variable {f : ℝ → ℝ} {s : ℂ} {p x b r d B T : ℝ} {n : ℕ}

theorem negative_moment (hp : 0 ≤ p) (hx : 1 < x) (hf : f x ≤ 0) (s : ℂ) (n : ℕ) :
    ‖momentTerm f s p n x‖ + (momentTerm f s.re p n x).re = 0 := by
  have hx' := zero_lt_one.trans hx
  have he : momentTerm f s.re p n x =
      ((x ^ (-s.re - 1) * f x * logWeight n x * p ^ n : ℝ) : ℂ) := by
    simp only [momentTerm, mKernel, Complex.ofReal_mul, Complex.ofReal_cpow hx'.le,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]
  rw [he, Complex.ofReal_re, moment_norm f s hp n hx, kernel_norm f s hx',
    abs_of_nonpos hf, logWeight, mul_pow]
  ring

theorem pointwise_moment_bound (hd : 0 < d) (hd' : 12 * d < 1)
    (hr : 0 < r) (hr' : 1 ≤ r * d ^ 2) (hp : 0 ≤ p) (hp' : p ≤ r + 1)
    (hb : b - B + 3 ≤ r * d ^ 2) (hs : s.re = B + r) (hT : 1 ≤ T)
    (hlo : (r * (1 - 6 * d) - 1) * Real.log T ≤ n)
    (hhi : (n : ℝ) ≤ r * (1 - 6 * d) * Real.log T)
    (hf : ∀ y ∈ Icc (T ^ (1 - 12 * d)) T, f y ≤ 0) (hx : 1 < x) :
    ‖momentTerm f s p n x‖ + (momentTerm f s.re p n x).re ≤ ‖mKernel f b x‖ * (2 * T⁻¹) := by
  have ht := zero_lt_one.trans_le hT
  by_cases h : x ∈ Icc (T ^ (1 - 12 * d)) T
  · rw [negative_moment hp hx (hf x h)]
    positivity
  have hout : Real.log x ≤ (1 - 12 * d) * Real.log T ∨ Real.log T ≤ Real.log x := by
    rw [← Real.log_rpow ht]
    by_cases h' : T ^ (1 - 12 * d) ≤ x
    · exact Or.inr (Real.log_le_log ht (le_of_not_ge (fun hy ↦ h ⟨h', hy⟩)))
    exact Or.inl (Real.log_le_log (zero_lt_one.trans hx) (le_of_not_ge h'))
  obtain ⟨y, hy⟩ := tail_rate hd hd' hr hr' hp' hb (Real.log_nonneg hx.le)
    (Real.log_nonneg hT) hlo hhi hout
  have hl (w : ℂ) (hw : w.re = B + r) :
      ‖momentTerm f w p n x‖ ≤ ‖mKernel f b x‖ * T⁻¹ := by
    apply (moment_tilt f w hp n hx y b).trans
    rw [hw, ← Real.exp_log ht, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (norm_nonneg _)
  linarith [hl s hs, hl s.re (by simp [hs]), Complex.re_le_norm (momentTerm f s.re p n x)]

theorem moment_bound (hd : 0 < d) (hd' : 12 * d < 1)
    (hr : 0 < r) (hr' : 1 ≤ r * d ^ 2) (hp : 0 ≤ p) (hp' : p ≤ r + 1)
    (hb : b - B + 3 ≤ r * d ^ 2) (hs : s.re = B + r) (hT : 1 ≤ T)
    (hlo : (r * (1 - 6 * d) - 1) * Real.log T ≤ n)
    (hhi : (n : ℝ) ≤ r * (1 - 6 * d) * Real.log T)
    (hf : ∀ y ∈ Icc (T ^ (1 - 12 * d)) T, f y ≤ 0)
    (h₀ : IntegrableOn (mKernel f b) (Ioi 1)) (h₁ : b < s.re)
    (h₂ : IntegrableOn (mKernel f s) (Ioi 1))
    (h₃ : IntegrableOn (mKernel f s.re) (Ioi 1)) :
    ‖mMoment f s n * (p : ℂ) ^ n‖ ≤ ‖mMoment f s.re n * (p : ℂ) ^ n‖ +
      (∫ x in Ioi (1 : ℝ), ‖mKernel f b x‖) * (2 * T⁻¹) := by
  have hi := moment_integrable h₂ h₀ h₁ n p
  have hi' := moment_integrable h₃ h₀ (by simpa using h₁) n p
  have hc := integral_mono_ae (hi.norm.add hi'.re) (h₀.norm.mul_const (2 * T⁻¹))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact pointwise_moment_bound hd hd' hr hr' hp hp' hb hs hT hlo hhi hf hx)
  simp only [Pi.add_apply] at hc
  rw [integral_add hi.norm hi'.re, integral_re hi', integral_mul_const, moment_integral] at hc
  have hl := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 1)) (momentTerm f s p n)
  rw [moment_integral] at hl
  have hle := (abs_le.mp (Complex.abs_re_le_norm (mMoment f s.re n * (p : ℂ) ^ n))).1
  change _ + Complex.re _ ≤ _ at hc
  linarith

end ThreeSimplifications
