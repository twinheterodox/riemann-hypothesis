module

public import ThreeSimplifications.Moments
public import ThreeSimplifications.TailRate

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology MeasureTheory Set

def momentTerm (f : ℝ → ℝ) (s : ℂ) (p : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  mKernel f s x * (logWeight n x : ℂ) * (p : ℂ) ^ n

variable {f : ℝ → ℝ} {s : ℂ} {p x b : ℝ}

theorem moment_norm (f : ℝ → ℝ) (s : ℂ) (hp : 0 ≤ p) (n : ℕ) (hx : 1 < x) :
    ‖momentTerm f s p n x‖ = ‖mKernel f s x‖ * ((Real.log x * p)^n / n.factorial) := by
  have hl := Real.log_nonneg hx.le
  have hw : 0 ≤ logWeight n x := by unfold logWeight; positivity
  rw [momentTerm, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, logWeight, mul_pow]
  ring

theorem moment_tilt (f : ℝ → ℝ) (s : ℂ) (hp : 0 ≤ p) (n : ℕ) (hx : 1 < x) (y b : ℝ) :
    ‖momentTerm f s p n x‖ ≤ ‖mKernel f b x‖ *
      Real.exp ((p * Real.exp y - (s.re - b)) * Real.log x - n * y) := by
  have hl := Real.log_nonneg hx.le
  have hx' := zero_lt_one.trans hx
  have hu := kernel_shift f s (s.re - b) hx'
  rw [show s.re - (s.re - b) = b by ring] at hu
  rw [moment_norm f s hp n hx, ← hu,
    mul_assoc, ← Real.exp_add, show Real.log x * (s.re - b) +
      ((p * Real.exp y - (s.re - b)) * Real.log x - n * y) =
      Real.log x * p * Real.exp y - n * y by ring]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Real.exp_nat_mul, div_mul_eq_mul_div, ← mul_pow]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

theorem moment_integrable (hi : IntegrableOn (mKernel f s) (Ioi 1))
    (hb : IntegrableOn (mKernel f b) (Ioi 1)) (hs : b < s.re) (n : ℕ) (p : ℝ) :
    IntegrableOn (momentTerm f s p n) (Ioi 1) := by
  have h : IntegrableOn (fun x ↦ mKernel f s x * (logWeight n x : ℂ)) (Ioi 1) := by
    let q := s.re - b
    have hq : 0 < q := sub_pos.mpr hs
    apply (hb.norm.mul_const ((q ^ n)⁻¹)).mono' (moment_measurable hi n)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have ht := moment_tilt f s hq.le n hx 0 b
    rw [momentTerm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
      Real.exp_zero, mul_one, show q - (s.re - b) = 0 by exact sub_self _] at ht
    simpa using (le_mul_inv_iff₀ (pow_pos hq n)).mpr (by simpa using ht)
  exact h.mul_const _

theorem moment_integral (f : ℝ → ℝ) (s : ℂ) (p : ℝ) (n : ℕ) :
    (∫ x in Ioi (1 : ℝ), momentTerm f s p n x) = mMoment f s n * (p : ℂ) ^ n := by
  simp only [momentTerm, mMoment, integral_mul_const]

end ThreeSimplifications
