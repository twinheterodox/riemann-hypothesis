module

public import ThreeSimplifications.ShiftMellin
public import ThreeSimplifications.Window

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology

/-- The sign-change implication in the range needed here. The input
must be an actual absolutely convergent transform in a right half-plane,
normalized at all removable singularities of its continuation. -/
def OscillationLaw : Prop :=
  ∀ (θ : ℝ) (f : ℝ → ℝ) (M : ℂ → ℂ), 0 < θ → MeromorphicNFOn M positiveHalf →
    (∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧
      HasMellin (fun x ↦ (f x : ℂ)) z (M z)) → SignChange θ f M

theorem germ_value {M F : ℂ → ℂ} {z : ℂ} (hm : AnalyticAt ℂ M z)
    (hf : AnalyticAt ℂ F z) (he : M =ᶠ[𝓝[≠] z] F) : M z = F z := by
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_nhdsWithin_of_tendsto_nhds hm.continuousAt)
    (tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt) he

theorem shift_meromorphic {F : ℂ → ℂ} (hf : MeromorphicOn F positiveHalf)
    (P : Finset ℝ) (r : ℝ → ℝ) (θ K u : ℝ) :
    MeromorphicOn (shifted F P r θ K u) positiveHalf := by
  intro z hz
  have h (a c : ℂ) : MeromorphicAt (poleTerm a c) z :=
    analyticAt_const.meromorphicAt.fun_div (analyticAt_id.fun_sub analyticAt_const).meromorphicAt
  refine ((hf z hz).fun_add ?_).fun_sub (h θ _)
  apply MeromorphicAt.fun_sum
  exact fun β _ ↦ (h _ _).fun_add (h _ _)

theorem shift_real_regular {F : ℂ → ℂ} {θ u : ℝ} (hu : 0 < u)
    (hre : ∀ y : ℝ, θ < y → AnalyticAt ℂ F y)
    (P : Finset ℝ) (r : ℝ → ℝ) (K : ℝ) :
    ∀ y : ℝ, θ < y → AnalyticAt ℂ (shifted F P r θ K u) y := by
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

/-- A continuation that may have arbitrary assigned values at isolated points
can be tested by the sign-change theorem after normalizing those values. -/
theorem no_poles_of_windows (kp : OscillationLaw) {θ K l u : ℝ} {P : Finset ℝ}
    {r : ℝ → ℝ} {g : ℝ → ℝ} {M : ℂ → ℂ} (hθ : 0 < θ)
    (hl : 1 < l) (hw : Windows g θ K l) (hr : ∀ β ∈ P, 0 < r β)
    (hm : MeromorphicOn M positiveHalf) (hre : ∀ y : ℝ, θ < y → AnalyticAt ℂ M y)
    (hb : ∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧
      HasMellin (fun x ↦ (perturbed g P r θ K u x : ℂ)) z (M z)) :
    ∀ z : ℂ, θ < z.re → 0 ≤ meromorphicOrderAt M z := by
  let N := toMeromorphicNFOn M positiveHalf
  have hn : MeromorphicNFOn N positiveHalf := meromorphicNFOn_toMeromorphicNFOn _ _
  have hreg {z : ℂ} (hz : θ < z.re) (ha : AnalyticAt ℂ M z) : AnalyticAt ℂ N z := by
    have hz' : z ∈ positiveHalf := hθ.trans hz
    apply (hn hz').meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [show meromorphicOrderAt N z = _ from meromorphicOrderAt_toMeromorphicNFOn hm hz']
    exact ha.meromorphicOrderAt_nonneg
  obtain ⟨b, hb⟩ := hb
  have hc : ∀ z : ℂ, max θ b < z.re → AnalyticAt ℂ N z ∧
      HasMellin (fun x ↦ (perturbed g P r θ K u x : ℂ)) z (N z) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
    obtain ⟨ha, hv⟩ := hb z hz₂
    have hg := hreg hz₁ ha
    have hz' : z ∈ positiveHalf := hθ.trans hz₁
    exact ⟨hg, (germ_value hg ha (hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz')).symm ▸ hv⟩
  have hg := window_regular hl hw hr (kp θ _ N hθ hn ⟨_, hc⟩)
    ⟨_, fun z hz ↦ (hc z hz).1⟩ (fun y hy ↦ hreg hy (hre y hy))
  intro z hz
  have hz' : z ∈ positiveHalf := hθ.trans hz
  rw [← meromorphicOrderAt_toMeromorphicNFOn hm hz']
  exact (hg z hz).meromorphicOrderAt_nonneg

end ThreeSimplifications
