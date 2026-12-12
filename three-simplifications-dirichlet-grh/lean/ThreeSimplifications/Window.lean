module

public import ThreeSimplifications.Poles

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Finset
open scoped Classical

/-- The implication used from Kaczorowski and Pintz for a function and its
continued Mellin transform. We only need a nonnegative value in each interval. -/
def SignChange (θ : ℝ) (f : ℝ → ℝ) (M : ℂ → ℂ) : Prop :=
  ∀ B : ℝ, θ < B → (∀ z : ℂ, B < z.re → AnalyticAt ℂ M z) →
    (∀ b : ℝ, θ < b → b < B → ∃ z : ℂ, b < z.re ∧ ¬AnalyticAt ℂ M z) →
    AnalyticAt ℂ M B →
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
      ∃ N : ℝ, ∀ T : ℝ, N ≤ T → ∃ x ∈ Set.Icc (T^(1-α)) T, 0 ≤ f x

def Windows (g : ℝ → ℝ) (θ K l : ℝ) :=
  ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y^l), g x ≤ K*x^θ

def perturbed (g : ℝ → ℝ) (P : Finset ℝ) (r : ℝ → ℝ) (θ K u x : ℝ) : ℝ :=
  if 1 ≤ x then g x - (|K|+1)*x^θ -
    ∑ β ∈ P, r β * x^β * (1-Real.cos (u*Real.log x))
  else 0

variable {θ K l u : ℝ} {M F : ℂ → ℂ} {g f : ℝ → ℝ} {P : Finset ℝ} {r : ℝ → ℝ}

theorem no_sign (hl : 1 < l) (h : Windows g θ K l) (hr : ∀ β ∈ P, 0 < r β)
    {α : ℝ} (hα : 1 ≤ l*(1-α)) (N : ℝ) :
    ∃ T : ℝ, N ≤ T ∧ ∀ x ∈ Set.Icc (T^(1-α)) T, perturbed g P r θ K u x < 0 := by
  obtain ⟨Y,hy,hg⟩ := h (max 1 N)
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy
  have ht : Y ≤ Y^l := by simpa using Real.rpow_le_rpow_of_exponent_le hy₁ hl.le
  refine ⟨Y^l,hy₂.trans ht,?_⟩
  intro x hx
  have he : Y ≤ x := by
    apply le_trans _ hx.1
    rw [← Real.rpow_mul (by linarith : 0 ≤ Y)]
    simpa using Real.rpow_le_rpow_of_exponent_le hy₁ hα
  have hx₁ := hy₁.trans he
  have hx₀ : 0 < x := by linarith
  rw [perturbed,ite_eq_left hx₁]
  have hs : 0 ≤ ∑ β ∈ P, r β * x^β * (1-Real.cos (u*Real.log x)) :=
    sum_nonneg fun β hb ↦ mul_nonneg (mul_nonneg (hr β hb).le (Real.rpow_pos_of_pos hx₀ _).le)
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hp := Real.rpow_pos_of_pos hx₀ θ
  linarith [hg x ⟨he,hx.2⟩,mul_le_mul_of_nonneg_right (le_abs_self K) hp.le]

theorem window_regular (hl : 1 < l) (h : Windows g θ K l) (hr : ∀ β ∈ P, 0 < r β)
    (hs : SignChange θ (perturbed g P r θ K u) M)
    (hb : ∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z)
    (hre : ∀ y : ℝ, θ < y → AnalyticAt ℂ M y) :
    ∀ z : ℂ, θ < z.re → AnalyticAt ℂ M z := by
  intro z hz
  by_contra hn
  let A : Set ℝ := {a | ∃ s : ℂ, θ < s.re ∧ ¬AnalyticAt ℂ M s ∧ a = s.re}
  have ha : z.re ∈ A := ⟨z,hz,hn,rfl⟩
  have hA : BddAbove A := by
    obtain ⟨b,hb⟩ := hb
    exact ⟨b,fun _ ⟨s,_,hn,he⟩ ↦ he.symm ▸ le_of_not_gt (fun h ↦ hn (hb s h))⟩
  let B := sSup A
  have hB : θ < B := hz.trans_le (le_csSup hA ha)
  have hu : ∀ s : ℂ, B < s.re → AnalyticAt ℂ M s := by
    intro s hlt
    by_contra hbad
    exact hlt.not_ge (le_csSup hA (show s.re ∈ A from ⟨s,hB.trans hlt,hbad,rfl⟩))
  have hd : ∀ b : ℝ, θ < b → b < B → ∃ s : ℂ, b < s.re ∧ ¬AnalyticAt ℂ M s := by
    intro b _ hlt
    obtain ⟨a,⟨s,_,hn,he⟩,hg⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,ha⟩) hlt
    exact ⟨s,he ▸ hg,hn⟩
  obtain ⟨δ,hδ,hf⟩ := hs B hB hu hd (hre B hB)
  have hl₀ : 0 < l := by linarith
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min hδ (show 0 < (l-1)/l by
    exact div_pos (by linarith) hl₀))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hα'
  obtain ⟨N,hN⟩ := hf α hα h₁
  have hh : 1 ≤ l*(1-α) := by linarith [(lt_div_iff₀ hl₀).mp h₂]
  obtain ⟨T,hT,hf⟩ := no_sign (u := u) hl h hr hh N
  obtain ⟨x,hx,hx'⟩ := hN T hT
  exact (hf x hx).not_ge hx'

end ThreeSimplifications
