module

public import ThreeSimplifications.Dyadic

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set Filter

theorem dyadic_integrable {g : ℝ → ℝ} {s m : ℂ} (hs : 0 < s.re)
    (hg : HasMellin (fun x ↦ (g x : ℂ)) s m) :
    Integrable (Function.uncurry (dyadicKernel g s))
      ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioi 1))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 1)
  let w := fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)
  have hi : Integrable w μ := integrableOn_Ioi_cpow_of_lt (by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one
  have ha : AEStronglyMeasurable (fun x : ℝ ↦ (g x : ℂ)) μ := by
    refine (hg.1.aestronglyMeasurable.div₀ hi.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hn := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (mem_Ioi.mp hx)).ne'
    exact mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (.inl hn))
  have hv : AEStronglyMeasurable (fun x : ℝ ↦ (↑(g x / x) : ℂ)) μ := by
    simp only [Complex.ofReal_div]
    exact ha.div₀ Complex.measurable_ofReal.aestronglyMeasurable
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc p.2 (2 * p.2)} :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))
  have hk : AEStronglyMeasurable (Function.uncurry (dyadicKernel g s)) (μ.prod μ) := by
    exact (hi.aestronglyMeasurable.comp_fst.mul hv.comp_snd).indicator hmeas
  apply (integrable_prod_iff' hk).mpr
  constructor
  · filter_upwards with v
    exact (hi.mul_const (↑(g v / v) : ℂ)).indicator (show MeasurableSet (Ioc v (2 * v)) from measurableSet_Ioc)
  · refine (hg.1.norm.const_mul ‖dyadicFactor s.re‖).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (dyadic_norm g hs hv).symm

/-- Fubini yields the multiplier without any correction from small x. -/
theorem dyadic_mellin {g : ℝ → ℝ} {s m : ℂ} (hs : 0 < s.re)
    (hg : HasMellin (fun x ↦ (g x : ℂ)) s m) :
    HasMellin (fun x ↦ (dyadic g x : ℂ)) s (dyadicFactor s * m) := by
  have hi := dyadic_integrable hs hg
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * ↑(dyadic g x)) =
      fun x ↦ ∫ v : ℝ in Ioi 1, dyadicKernel g s x v := funext fun x ↦ (dyadic_inner g s x).symm
  unfold HasMellin
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, ← hg.2, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun v hv ↦ dyadic_outer g hs hv

end ThreeSimplifications
