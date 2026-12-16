module

public import ThreeSimplifications.Gap

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Metric Finset

variable {F : ℂ → ℂ} {a : ℕ → ℂ} {p : ℂ} {R : ℝ} {N : ℕ → ℕ}

theorem isolated_gap (hn : Tendsto N atTop atTop) (h : LocalGap N p a)
    (he : Expansion F a) (hm : MeromorphicAt F p) (hp : p ∈ ball 0 R) (hp' : p ≠ 0)
    (ha : ∀ z ∈ ball (0 : ℂ) R, z ≠ p → AnalyticAt ℂ F z) :
    0 ≤ meromorphicOrderAt F p := by
  classical
  by_contra! hneg
  obtain ⟨n, horder⟩ : ∃ n : ℕ, meromorphicOrderAt F p = ↑(-((n + 1 : ℕ) : ℤ)) := by
    generalize meromorphicOrderAt F p = k at *
    cases k with
    | top => exact False.elim (not_top_lt hneg)
    | coe i =>
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
      exact ⟨(-i).toNat - 1, congrArg (fun j : ℤ ↦ (j : WithTop ℤ)) (by omega)⟩
  obtain ⟨g, hg, hg₀, hh⟩ := (meromorphicOrderAt_eq_int_iff hm).mp horder
  let G := fun z ↦ if z = p then g p else (z - p) ^ (n + 1) * F z
  have hg' : AnalyticOnNhd ℂ G (ball 0 R) := by
    intro z hz
    by_cases hzp : z = p
    · subst z
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at hh
      filter_upwards [hh] with w hw
      by_cases hw' : w = p
      · simp [G, hw']
      rw [show G w = _ from ite_eq_right hw', hw hw', smul_eq_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr hw'))]
    · apply (((analyticAt_id.fun_sub (analyticAt_const (v := p))).fun_pow (n+1)).fun_mul
        (ha z hz hzp)).congr
      filter_upwards [eventually_ne_nhds hzp] with w hw
      exact (ite_eq_right hw).symm
  obtain ⟨b, hb, hgap⟩ := power_gap hn h he p n
  apply hg₀
  have hz : G p = 0 := by
    apply gap_vanishes hn hgap hb hg' hp
    filter_upwards [eventually_ne_nhds hp'.symm] with z hz
    simp only [G, ite_eq_right hz, pow_succ', mul_assoc]
  simpa [G] using hz


theorem finite_gap (hn : Tendsto N atTop atTop) (h : LocalGap N p a)
    (he : Expansion F a) (hm : MeromorphicOn F (closedBall 0 R)) (hp : p ∈ ball 0 R)
    (hp' : p ≠ 0) (s : Finset ℂ) (hs : p ∉ s) (hR : ∀ q ∈ s, q ∈ closedBall (0 : ℂ) R)
    (ha : ∀ z ∈ ball (0 : ℂ) R, z ≠ p → z ∉ s → AnalyticAt ℂ F z) :
    0 ≤ meromorphicOrderAt F p := by
  classical
  induction s using Finset.induction_on generalizing a F with
  | empty =>
    exact isolated_gap hn h he (hm p (ball_subset_closedBall hp)) hp hp'
      fun z hz hzp ↦ ha z hz hzp (notMem_empty _)
  | @insert q s _ ih =>
    obtain ⟨hpq, hps⟩ := not_or.mp (mt mem_insert.mpr hs)
    obtain ⟨m, hq⟩ := hm q (hR q (mem_insert_self _ _))
    let L := fun z : ℂ ↦ (z - q)^m
    have hl (z : ℂ) : AnalyticAt ℂ L z :=
      (analyticAt_id.fun_sub analyticAt_const).fun_pow _
    have h₀ : meromorphicOrderAt L p = 0 := by
      rw [← WithTop.coe_zero, meromorphicOrderAt_eq_int_iff (hl p).meromorphicAt]
      exact ⟨L, hl p, pow_ne_zero _ (sub_ne_zero.mpr hpq), by simp⟩
    obtain ⟨b, hb, hg⟩ := power_gap hn h he q m
    have hm' : MeromorphicOn (L * F) (closedBall 0 R) :=
      fun z hz ↦ (hl z).meromorphicAt.mul (hm z hz)
    have hr : 0 ≤ meromorphicOrderAt (L * F) p := by
      apply ih hg hb hm' hps (fun w hw ↦ hR w (mem_insert_of_mem hw))
      intro z hz hzp hzs
      by_cases hqz : z = q
      · subst z
        exact hq
      exact (hl z).mul (ha z hz hzp (mt mem_insert.mp (not_or.mpr ⟨hqz, hzs⟩)))
    rwa [meromorphicOrderAt_mul (hl p).meromorphicAt (hm p (ball_subset_closedBall hp)), h₀,
      zero_add] at hr

/-- Overconvergence at a point through arbitrarily long blocks of coefficients
forces a meromorphic singularity there to be removable. -/
theorem gap_excludes_pole (hn : Tendsto N atTop atTop) (h : LocalGap N p a)
    (he : Expansion F a) (hm : MeromorphicOn F (closedBall 0 R)) (hp : p ∈ ball 0 R)
    (hp' : p ≠ 0) : 0 ≤ meromorphicOrderAt F p := by
  classical
  have hf := (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
    hm.analyticAt_mem_codiscreteWithin
  apply finite_gap hn h he hm hp hp' (hf.toFinset.erase p) (notMem_erase _ _)
  · intro q hq
    exact (hf.mem_toFinset.mp (mem_erase.mp hq).2).1
  intro z hz hzp hz'
  by_contra hu
  exact hz' (mem_erase.mpr ⟨hzp, hf.mem_toFinset.mpr ⟨ball_subset_closedBall hz, hu⟩⟩)

end ThreeSimplifications
