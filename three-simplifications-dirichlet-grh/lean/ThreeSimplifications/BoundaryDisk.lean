module

public import ThreeSimplifications.MomentGap
public import ThreeSimplifications.Continuation
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Metric Filter Topology

variable {M : ℂ → ℂ} {B r : ℝ} {s z : ℂ}

theorem boundary_radius (hr : 0 < r) (hh : ∀ z : ℂ, B < z.re → AnalyticAt ℂ M z)
    (hB : AnalyticAt ℂ M B) : ∃ R : ℝ, r < R ∧
    AnalyticOnNhd ℂ (fun z ↦ M ((B + r : ℝ) - z)) (ball 0 R) := by
  let F := fun z : ℂ ↦ M ((B + r : ℝ) - z)
  have ha : closedBall (0 : ℂ) r ⊆ {z | AnalyticAt ℂ F z} := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    have h : AnalyticAt ℂ M ((B + r : ℝ) - w) := by
      rcases lt_or_eq_of_le ((Complex.re_le_norm w).trans hw) with hl | he
      · apply hh
        rw [Complex.sub_re, Complex.ofReal_re]
        linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hw 2
      rw [Complex.sq_norm, Complex.normSq_apply, he] at hsq
      have hi : w.im = 0 := by nlinarith
      rwa [show ((B + r : ℝ) : ℂ) - w = B by
        apply Complex.ext <;> simp [he, hi]]
    exact h.fun_comp (analyticAt_const.fun_sub analyticAt_id)
  obtain ⟨δ, hd, hs⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open
    (isOpen_analyticAt ℂ F) ha
  rw [thickening_closedBall hd hr.le] at hs
  exact ⟨δ + r, by linarith, fun _ hz ↦ hs hz⟩

theorem shifted_gap_regular (hm : MeromorphicNFOn M positiveHalf)
    {p : ℝ} {N : ℕ → ℕ} {a : ℕ → ℂ}
    (hp : 0 < p) (hs : p < s.re) (he : Expansion (fun w ↦ M (s - w)) a)
    (hn : Tendsto N atTop atTop) (hg : LocalGap N p a) : AnalyticAt ℂ M (s - p) := by
  obtain ⟨R, hR, hR'⟩ := exists_between hs
  have ha : MeromorphicOn (fun w ↦ M (s - w)) (closedBall (0 : ℂ) R) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    have hpos : s - w ∈ positiveHalf := by
      change 0 < (s - w).re
      rw [Complex.sub_re]
      linarith [Complex.re_le_norm w]
    exact (hm.meromorphicOn _ hpos).comp_analyticAt
      (g := fun w ↦ s - w) (analyticAt_const.fun_sub analyticAt_id)
  have hi : (p : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball, abs_of_pos hp] using hR
  have ho := gap_excludes_pole hn hg he ha hi (Complex.ofReal_ne_zero.mpr hp.ne')
  obtain ⟨g, hh, hh'⟩ := (ha _ (ball_subset_closedBall hi)).meromorphicOrderAt_nonneg_iff.mp ho
  have hz : s - p ∈ positiveHalf := by
    change 0 < (s - p).re
    simpa using hs
  apply (hm hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  apply (hm.meromorphicOn _ hz).meromorphicOrderAt_nonneg_iff.mpr
  refine ⟨fun w ↦ g (s - w), hh.comp_of_eq (f := fun w ↦ s - w)
    (analyticAt_const.fun_sub analyticAt_id) (by simp), ?_⟩
  have ht : Tendsto (fun w ↦ s - w) (𝓝[≠] (s - p)) (𝓝[≠] (p : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun w : ℂ ↦ s - w) (s - p) := by fun_prop
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := {s - (p : ℂ)}ᶜ) hc.tendsto)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      change s - w ≠ (p : ℂ)
      intro e
      exact hw (show w = s - (p : ℂ) by rw [← e]; simp)
  filter_upwards [ht.eventually hh'] with w hw
  simpa using hw

end ThreeSimplifications
