module

public import ThreeSimplifications.Continuation

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Finset

variable {β u θ K : ℝ} {P : Finset ℝ} {F : ℂ → ℂ} {r : ℝ → ℝ}

theorem shifted_pole (hu : 0 < u) (hb : β ∈ P) (hθ : θ < β)
    (hf : AnalyticAt ℂ F ⟨β, u⟩) (hr : 0 < r β) :
    meromorphicOrderAt (shifted F P r θ K u) ⟨β, u⟩ < 0 := by
  let z : ℂ := ⟨β, u⟩
  have h₁ : z ≠ (θ:ℂ) := fun h ↦ hθ.ne' (congrArg Complex.re h)
  have h₂ : z ≠ ⟨β, -u⟩ := by
    intro he
    have he' : u = -u := congrArg Complex.im he
    linarith
  have h₃ : AnalyticAt ℂ (fun z ↦ ∑ t ∈ P.erase β, pair t u (r t) z) z := by
    apply Finset.analyticAt_fun_sum
    intro t ht
    have hn := (mem_erase.mp ht).1
    exact pair_regular (fun he ↦ hn (congrArg Complex.re he).symm)
      (fun he ↦ hn (congrArg Complex.re he).symm)
  have h₄ : AnalyticAt ℂ (fun w ↦ F w + ((∑ t ∈ P.erase β, pair t u (r t) w) +
      poleTerm ⟨β, -u⟩ (r β/2) w) - poleTerm θ (↑(|K|+1)) w) z :=
    (hf.fun_add (h₃.fun_add (pole_regular h₂))).fun_sub (pole_regular h₁)
  have he : shifted F P r θ K u -
      (fun w ↦ F w + ((∑ t ∈ P.erase β, pair t u (r t) w) + poleTerm ⟨β, -u⟩ (r β/2) w) -
        poleTerm θ (↑(|K|+1)) w) = poleTerm z (r β/2) := by
    ext1 w
    rw [Pi.sub_apply, shifted, ← add_sum_erase _ _ hb, pair]
    unfold z
    ring
  let G := fun w ↦ F w + ((∑ t ∈ P.erase β, pair t u (r t) w) +
    poleTerm ⟨β, -u⟩ (r β / 2) w) - poleTerm θ (↑(|K| + 1)) w
  have hp : MeromorphicAt (poleTerm z (r β / 2)) z :=
    analyticAt_const.meromorphicAt.fun_div (analyticAt_id.fun_sub analyticAt_const).meromorphicAt
  have heq : shifted F P r θ K u = poleTerm z (r β / 2) + G := sub_eq_iff_eq_add.mp he
  rw [heq]
  apply order_neg_of_residue (hp.add h₄.meromorphicAt)
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') two_ne_zero)
  have hc : ContinuousAt (fun w : ℂ ↦ (w - z) * G w + (r β : ℂ) / 2) z :=
    ((continuousAt_id.sub continuousAt_const).mul h₄.continuousAt).add continuousAt_const
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := {z}ᶜ) hc.tendsto
  simp only [sub_self, zero_mul, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Pi.add_apply, poleTerm, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr (show w ≠ z from hw)),
    add_comm]

/-- Starting with the actual transform in a right half-plane, the
perturbation has the asserted continuation there as well. -/
theorem perturbed_continuation {M : ℂ → ℂ} {g : ℝ → ℝ} {b : ℝ} (hθ : 0 < θ)
    (hg : ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧ HasMellin (fun x ↦ (g x : ℂ)) z (M z))
    (hp : ∀ β ∈ P, β ≤ b)
    (he : ∀ z ∈ positiveHalf, M =ᶠ[𝓝[≠] z] fun s ↦ F s + principalSum P r s)
    (hf : ∀ z : ℂ, max θ b < z.re → AnalyticAt ℂ F z) (K u : ℝ) :
    ∀ z : ℂ, max θ b < z.re → AnalyticAt ℂ (shifted F P r θ K u) z ∧
      HasMellin (fun x ↦ (perturbed g P r θ K u x : ℂ)) z (shifted F P r θ K u z) := by
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
  have hlt := fun β hb ↦ (hp β hb).trans_lt hz₂
  have hn := fun β hb ↦ (hlt β hb).ne'
  constructor
  · apply shift_regular (hf z hz) hz₁
    exact fun β hb ↦ ⟨fun h ↦ hn β hb (congrArg Complex.re h),
      fun h ↦ hn β hb (congrArg Complex.re h)⟩
  · obtain ⟨ha, hm⟩ := hg z hz₂
    have hs : AnalyticAt ℂ (principalSum P r) z :=
      principal_regular r (fun β hb h ↦ hn β hb (congrArg Complex.re h))
    have hval : M z = F z + principalSum P r z :=
      germ_value ha ((hf z hz).fun_add hs) (he z (hθ.trans hz₁))
    rw [hval] at hm
    exact shifted_mellin K u hz₁ hlt hm

end ThreeSimplifications
