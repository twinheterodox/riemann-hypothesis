module

public import ThreeSimplifications.Modulation
public import ThreeSimplifications.Principal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Finset

variable {a c z : ℂ} {β u θ K : ℝ} {P : Finset ℝ} {F : ℂ → ℂ} {r : ℝ → ℝ}

theorem pole_regular (h : z ≠ a) : AnalyticAt ℂ (poleTerm a c) z := by
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)

theorem pole_singular (hc : c ≠ 0) : ¬AnalyticAt ℂ (poleTerm a c) a := by
  intro h
  have hh : ContinuousAt (fun z ↦ poleTerm a c z * (z-a)) a :=
    h.continuousAt.mul (continuousAt_id.sub continuousAt_const)
  have he : (fun z ↦ poleTerm a c z * (z-a)) =ᶠ[𝓝[≠] a] (fun _ ↦ c) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (show z ≠ a from hz))
  have ht := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_nhdsWithin_of_tendsto_nhds hh) tendsto_const_nhds he
  exact hc (by simpa using ht.symm)

theorem pair_regular {l : ℝ} (ha : z ≠ ⟨β, u⟩) (hb : z ≠ ⟨β, -u⟩) :
    AnalyticAt ℂ (pair β u l) z := by
  exact (pole_regular ha).fun_add (pole_regular hb)

theorem shift_regular (hf : AnalyticAt ℂ F z) (hz : θ < z.re)
    (he : ∀ β ∈ P, z ≠ ⟨β, u⟩ ∧ z ≠ ⟨β, -u⟩) :
    AnalyticAt ℂ (shifted F P r θ K u) z := by
  have h : z ≠ (θ:ℂ) := fun h ↦ (ne_of_gt hz) (congrArg Complex.re h)
  exact (hf.fun_add (P.analyticAt_fun_sum (f := fun β ↦ pair β u (r β))
    (fun β h ↦ pair_regular (he β h).1 (he β h).2))).fun_sub (pole_regular h)

theorem choose_shift (hf : ∀ β ∈ P, AnalyticAt ℂ F β) :
    ∃ u : ℝ, 0 < u ∧ ∀ β ∈ P, AnalyticAt ℂ F ⟨β, u⟩ := by
  have he : ∀ᶠ u : ℝ in 𝓝 0, ∀ β ∈ P, AnalyticAt ℂ F ⟨β, u⟩ := by
    apply (eventually_all_finset P).mpr
    intro β h
    have ht : Tendsto (fun u : ℝ ↦ (⟨β, u⟩:ℂ)) (𝓝 0) (𝓝 (β:ℂ)) := by
      have hc : Continuous (fun u : ℝ ↦ (⟨β, u⟩:ℂ)) := by
        have h0 : (fun u : ℝ ↦ (⟨β, u⟩:ℂ)) = fun u : ℝ ↦ (β:ℂ) + u*Complex.I := funext fun u ↦ (Complex.re_add_im (⟨β, u⟩:ℂ)).symm
        rw [h0]; fun_prop
      exact hc.continuousAt
    exact ht.eventually (hf β h).eventually_analyticAt
  exact ((eventually_mem_nhdsWithin.and (he.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))))).exists

theorem shift_singular (hu : 0 < u) (hb : β ∈ P) (hθ : θ < β)
    (hf : AnalyticAt ℂ F ⟨β, u⟩) (hr : 0 < r β) :
    ¬AnalyticAt ℂ (shifted F P r θ K u) ⟨β, u⟩ := by
  intro h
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
  have ht := h.sub h₄
  rw [he] at ht
  exact pole_singular (div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') two_ne_zero) ht

end ThreeSimplifications
