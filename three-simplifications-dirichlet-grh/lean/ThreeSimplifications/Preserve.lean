module

public import ThreeSimplifications.WindowTransform
public import ThreeSimplifications.DyadicIntegral

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology

theorem dyadic_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ dyadicFactor z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have he : dyadicFactor = fun s : ℂ ↦ (1 - Complex.exp (Complex.log 2 * -s)) / s := by
    ext1 s
    rw [dyadicFactor, Nat.cast_ofNat, Complex.cpow_def_of_ne_zero two_ne_zero]
  rw [he]
  exact (analyticAt_const.fun_sub
    (analyticAt_const.fun_mul analyticAt_id.neg).cexp').fun_div analyticAt_id hn

theorem dyadic_ne_zero {z : ℂ} (hz : 0 < z.re) : dyadicFactor z ≠ 0 := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  unfold dyadicFactor
  rw [Nat.cast_ofNat]
  apply div_ne_zero _ hn
  apply sub_ne_zero.mpr
  have h : ‖(2 : ℂ) ^ (-z)‖ < 1 := by
    have ht := Complex.norm_cpow_eq_rpow_re_of_pos (x := 2) (by norm_num) (-z)
    rw [Complex.ofReal_ofNat, Complex.neg_re] at ht
    rw [ht]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hz)
  exact fun he ↦ h.ne (by rw [← he, norm_one])

theorem dyadic_real_pos {x : ℝ} (hx : 0 < x) :
    ∃ c : ℝ, 0 < c ∧ dyadicFactor x = ↑c := by
  refine ⟨(1 - (2 : ℝ) ^ (-x)) / x, div_pos (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hx))) hx, ?_⟩
  rw [dyadicFactor, Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_neg, Complex.ofReal_ofNat]

theorem dyadic_order {M : ℂ → ℂ} {z : ℂ} (hz : 0 < z.re) (hm : MeromorphicAt M z) :
    meromorphicOrderAt (dyadicFactor * M) z = meromorphicOrderAt M z := by
  have ha := dyadic_analytic hz
  have ho := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero ha.meromorphicAt).mp
    ⟨_, dyadic_ne_zero hz, tendsto_nhdsWithin_of_tendsto_nhds ha.continuousAt⟩
  rw [meromorphicOrderAt_mul ha.meromorphicAt hm, ho, zero_add]

theorem dyadic_positive_residues {M : ℂ → ℂ} {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hm : MeromorphicOn M positiveHalf)
    (hr : PositiveResidues M θ) : PositiveResidues (dyadicFactor * M) (θ + η) := by
  intro x hx ho
  have hx' := (lt_add_of_pos_right θ hη).trans hx
  have hx₀ := hθ.trans hx'
  rw [dyadic_order hx₀ (hm _ hx₀)] at ho
  obtain ⟨c, hc, ht⟩ := hr x hx' ho
  obtain ⟨a, ha, he⟩ := dyadic_real_pos hx₀
  refine ⟨a * c, mul_pos ha hc, ?_⟩
  rw [Complex.ofReal_mul, ← he]
  have hg := (tendsto_nhdsWithin_of_tendsto_nhds
    (dyadic_analytic (z := x) hx₀).continuousAt.tendsto).mul ht
  apply hg.congr
  intro s
  simp only [Pi.mul_apply]
  ring

end ThreeSimplifications
