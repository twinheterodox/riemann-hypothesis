module

public import ThreeSimplifications.Preserve
public import ThreeSimplifications.Majorant

@[expose] public section
noncomputable section
namespace ThreeSimplifications

/-- The integral variant uses the same sign-change argument as
the pointwise criterion. The backwards average has no low-end cutoff term. -/
theorem integral_window {θ l b : ℝ} {g : ℝ → ℝ} {M : ℂ → ℂ}
    (hθ : 0 < θ) (hl : 1 < l) (hw : IntegralWindows g θ l)
    (hm : MeromorphicOn M positiveHalf)
    (hg : ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧ HasMellin (fun x ↦ (g x : ℂ)) z (M z))
    (hs : PositiveResidues M θ) :
    ∀ z : ℂ, θ < z.re → 0 ≤ meromorphicOrderAt M z := by
  intro z hz
  obtain ⟨η, hη, hη'⟩ := exists_between (sub_pos.mpr hz)
  obtain ⟨k, hk, hk'⟩ := exists_between hl
  have hz₀ := hθ.trans hz
  have hm' : MeromorphicOn (dyadicFactor * M) positiveHalf :=
    fun s h ↦ (dyadic_analytic h).meromorphicAt.mul (hm s h)
  have hg' : ∀ s : ℂ, max 0 b < s.re → AnalyticAt ℂ (dyadicFactor * M) s ∧
      HasMellin (fun x ↦ (dyadic g x : ℂ)) s ((dyadicFactor * M) s) := by
    intro s h
    obtain ⟨h₀, hb⟩ := max_lt_iff.mp h
    obtain ⟨ha, ht⟩ := hg s hb
    exact ⟨(dyadic_analytic h₀).mul ha, dyadic_mellin h₀ ht⟩
  rw [← dyadic_order hz₀ (hm z hz₀)]
  exact transform_window (add_pos hθ hη) hk (dyadic_windows hθ hη hk' hw)
    hm' hg' (dyadic_positive_residues hθ hη hm hs) z (by linarith)

end ThreeSimplifications
