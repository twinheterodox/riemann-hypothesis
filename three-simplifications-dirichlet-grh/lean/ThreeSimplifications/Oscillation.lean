module

public import ThreeSimplifications.BoundaryDisk

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Metric

/-- The one-sided sign-change implication needed for the paper.
The center of the moment expansion is chosen after the window length
and before the pole. No singularity on the boundary line is required. -/
theorem oscillation : OscillationLaw := by
  intro θ f M hθ hm hb B hB hh hp ha
  obtain ⟨b₀, hb₀⟩ := hb
  let b := b₀ + 1
  have hb : b₀ < b := by unfold b; linarith
  have hM := fun w hw ↦ (hb₀ w hw).2
  refine ⟨1, zero_lt_one, ?_⟩
  intro α hα hα'
  by_contra! h
  choose T hT hsign using fun n : ℕ ↦ h (n : ℝ)
  have ht : Tendsto T atTop atTop := tendsto_atTop_mono hT tendsto_natCast_atTop_atTop
  let d := α / 12
  have hd : 0 < d := by unfold d; positivity
  have he : 12 * d = α := by unfold d; ring
  have hd' : 12 * d < 1 := he.trans_lt hα'
  have hf : ∀ j, ∀ y ∈ Set.Icc (T j ^ (1 - 12 * d)) (T j), f y ≤ 0 := by
    rw [he]
    exact fun j y hy ↦ (hsign j y hy).le
  obtain ⟨r, hbig⟩ := exists_gt (max (max 0 (b - B)) (max 1 (b - B + 3) / d ^ 2))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hbig
  obtain ⟨hr, hbr⟩ := max_lt_iff.mp h₁
  obtain ⟨hr', hrate⟩ := max_lt_iff.mp ((div_lt_iff₀ (by positivity : 0 < d ^ 2)).mp h₂)
  obtain ⟨R, hR, hA⟩ := boundary_radius hr hh ha
  let a := max θ (max (B - 1) (B + r - R))
  have ha' : a < B := max_lt hB (max_lt (by linarith) (by linarith))
  obtain ⟨u, hu, hu'⟩ := exists_between ha'
  obtain ⟨z, hz, hn⟩ := hp u ((le_max_left _ _).trans_lt hu) hu'
  have hzr : z.re ≤ B := le_of_not_gt fun e ↦ hn (hh z e)
  obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp (max_lt_iff.mp (hu.trans hz)).2
  let s : ℂ := ⟨B + r, z.im⟩
  let p := B + r - z.re
  have hsr : s.re = B + r := rfl
  have hsb : b < s.re := by linarith
  have hp₀ : 0 < p := by unfold p; linarith
  have hsp : p < s.re := by unfold p; linarith [(show θ ≤ a from le_max_left _ _)]
  have hp₁ : p ≤ r + 1 := by unfold p; linarith
  have hp₂ : (p : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp₀]
    unfold p
    linarith
  have hu₀ := hb.trans hsb
  have hu₁ : b₀ < (s.re : ℂ).re := by simpa
  have hs := moment_expansion hM hu₀
  have hc := moment_expansion hM hu₁
  have hsum : Summable fun n ↦ mMoment f s.re n * (p : ℂ) ^ n := by
    apply (series_continue hc _ hp₂).summable
    rw [hsr]
    exact hA
  have hgap := moment_gap hd hd' hr hr'.le hp₀.le hp₁ hrate.le hsr ht hf
    (hM b hb).1 hsb (hM s hu₀).1 (hM s.re hu₁).1 hsum
  have hreg := shifted_gap_regular hm hp₀ hsp hs (index_tendsto hd' hr ht) hgap
  have heq : s - p = z := by
    apply Complex.ext
    · rw [Complex.sub_re, hsr, Complex.ofReal_re]
      unfold p
      ring
    · simp [s]
  exact hn (heq ▸ hreg)

end ThreeSimplifications
