module

public import ThreeSimplifications.Window

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
open scoped Classical

/-- Power-window criterion in terms of a finite real principal part, the
regularity of the remainder and the external oscillation input. -/
theorem upper_window (g : ℝ → ℝ) (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ)
    (θ K l : ℝ) (hl : 1 < l) (h : Windows g θ K l)
    (hp : ∀ β ∈ P, θ < β) (hr : ∀ β ∈ P, 0 < r β)
    (hb : ∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ F z)
    (hre : ∀ y : ℝ, θ < y → AnalyticAt ℂ F y)
    (kp : ∀ u : ℝ, 0 < u → SignChange θ (perturbed g P r θ K u) (shifted F P r θ K u)) :
    P = ∅ ∧ ∀ z : ℂ, θ < z.re → AnalyticAt ℂ F z := by
  obtain ⟨u,hu,hf⟩ := choose_shift (P := P) (F := F) fun β hβ ↦ hre β (hp β hβ)
  have hb' : ∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ (shifted F P r θ K u) z := by
    obtain ⟨b,hb⟩ := hb
    obtain ⟨B,hB⟩ := P.finite_toSet.bddAbove
    refine ⟨max (max θ b) B,fun z hz ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hz
    apply shift_regular (hb z ((le_max_right θ b).trans_lt h₁)) ((le_max_left θ b).trans_lt h₁)
    intro β hβ
    have hn : z.re ≠ β := (lt_of_le_of_lt (hB hβ) h₂).ne'
    exact ⟨fun e ↦ hn (congrArg Complex.re e),fun e ↦ hn (congrArg Complex.re e)⟩
  have hr' : ∀ y : ℝ, θ < y → AnalyticAt ℂ (shifted F P r θ K u) y := by
    intro y hy
    apply shift_regular (hre y hy) hy
    intro β _
    constructor
    · intro he
      have : 0 = u := congrArg Complex.im he
      linarith
    · intro he
      have : 0 = -u := congrArg Complex.im he
      linarith
  have he := window_regular hl h hr (kp u hu) hb' hr'
  have hP : P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro β hβ
    exact shift_singular hu hβ (hp β hβ) (hf β hβ) (hr β hβ) (he _ (hp β hβ))
  subst P
  refine ⟨rfl,fun z hz ↦ ?_⟩
  have hne : z ≠ (θ:ℂ) := fun h ↦ hz.ne' (congrArg Complex.re h)
  have hh := (he z hz).fun_add (pole_regular (c := ↑(|K|+1)) hne)
  simpa only [shifted,sum_empty,add_zero,sub_add_cancel] using hh

end ThreeSimplifications
