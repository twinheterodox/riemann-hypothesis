module

public import ThreeSimplifications.Residues
public import ThreeSimplifications.Principal

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology DirichletCharacter

theorem centered_algebra (z y v : ℂ) (hz : z ≠ 0) (h₁ : z ≠ 1) :
    (-(z - 1)⁻¹ + y) / (z * (1 - z)) - 1 / (z - 1) ^ 2 + (1 + v) / (z - 1) =
    (1 + v - (y - v) / (z - 1)) / z := by
  have ha := sub_ne_zero.mpr h₁
  have hb := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

theorem family_regular_at (a : ℂ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1)
    (hn : ∀ i, LFunction (χ i) z ≠ 0) : AnalyticAt ℂ (familyTransform d χ w a) z := by
  have hd : AnalyticAt ℂ (fun s ↦ ∑ i, (w i : ℂ) * logDeriv (LFunction (χ i)) s) z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have h := character_analytic (χ i) z h₁
    exact analyticAt_const.fun_mul (h.deriv.fun_div h (hn i))
  have hz := sub_ne_zero.mpr h₁
  have hsub : AnalyticAt ℂ (fun s ↦ s - 1) z := analyticAt_id.fun_sub analyticAt_const
  exact ((hd.fun_div (analyticAt_id.fun_mul (analyticAt_const.fun_sub analyticAt_id))
    (mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm))).fun_sub
    (analyticAt_const.fun_div (hsub.pow 2) (pow_ne_zero _ hz))).fun_add
    (analyticAt_const.fun_div hsub hz)

theorem family_meromorphic_off_one (a : ℂ) {z : ℂ} (h₁ : z ≠ 1) :
    MeromorphicAt (familyTransform d χ w a) z := by
  have hd : MeromorphicAt (fun s ↦ ∑ i, (w i : ℂ) * logDeriv (LFunction (χ i)) s) z := by
    apply MeromorphicAt.fun_sum
    intro i _
    exact analyticAt_const.meromorphicAt.fun_mul
      (character_analytic (χ i) z h₁).meromorphicAt.logDeriv
  have hsub : AnalyticAt ℂ (fun s ↦ s - 1) z := analyticAt_id.fun_sub analyticAt_const
  exact ((hd.fun_div (analyticAt_id.fun_mul
    (analyticAt_const.fun_sub analyticAt_id)).meromorphicAt).fun_sub
    (analyticAt_const.meromorphicAt.fun_div (hsub.pow 2).meromorphicAt)).fun_add
    (analyticAt_const.meromorphicAt.fun_div hsub.meromorphicAt)

theorem family_zero_order (a : ℂ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1)
    (hw : ∀ i, 0 < w i) :
    meromorphicOrderAt (familyTransform d χ w a) z < 0 ↔ ∃ i, LFunction (χ i) z = 0 := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (family_regular_at d χ w a h₀ h₁ hn).meromorphicOrderAt_nonneg
  · intro hi
    exact order_neg_of_residue (family_meromorphic_off_one d χ w a h₁)
      (div_ne_zero (Complex.ofReal_ne_zero.mpr (weighted_order_pos d χ w h₁ hw hi).ne')
        (mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm))) (family_residue d χ w a h₀ h₁)

variable [DecidableEq ι] (j : ι)

/-- Centering coefficient for a family with the conductor-one term at j. -/
def familyCenter : ℂ :=
  1 + ((Real.eulerMascheroniConstant : ℂ) +
    ∑ i ∈ Finset.univ.erase j, (w i : ℂ) * logDeriv (LFunction (χ i)) 1)

private theorem conductor_one {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (hq : q = 1) :
    LFunction ξ = riemannZeta := by
  subst q
  exact LFunction_modOne_eq

/-- Cancel both possible polar terms at one. The analytic extension is the
divided difference of the sum of the regular logarithmic derivatives. -/
theorem centered_regular_one (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧
      familyTransform d χ w (familyCenter d χ w j) =ᶠ[𝓝[≠] 1] G := by
  let D := fun s : ℂ ↦ logDeriv riemannZeta₁ s +
    ∑ i ∈ Finset.univ.erase j, (w i : ℂ) * logDeriv (LFunction (χ i)) s
  have ha : AnalyticAt ℂ D 1 := by
    have hz := differentiable_riemannZeta₁.analyticAt 1
    refine (hz.deriv.fun_div hz (by simp)).fun_add ?_
    apply Finset.analyticAt_fun_sum
    intro i hi
    have h := hn i (Finset.mem_erase.mp hi).1
    have hl := (differentiable_LFunction h).analyticAt 1
    exact analyticAt_const.fun_mul (hl.deriv.fun_div hl
      (LFunction_ne_zero_of_one_le_re _ (.inl h) (by simp)))
  have hv : familyCenter d χ w j = 1 + D 1 := by
    simp [D, familyCenter, logDeriv_apply, deriv_riemannZeta₁_one]
  refine ⟨fun s ↦ (1 + D 1 - dslope D 1 s) / s,
    (analyticAt_const.fun_sub (ha.dslope 1)).fun_div analyticAt_id one_ne_zero, ?_⟩
  filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add,
    (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s he hs hne
  have hs₁ : s ≠ 1 := hne
  rw [familyTransform, hv, dslope_of_ne D hs₁, slope_def_field,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hw, Complex.ofReal_one, one_mul,
    conductor_one (χ j) hj, logDeriv_apply, he, add_assoc]
  exact centered_algebra s (D s) (D 1) hs hs₁

theorem centered_meromorphic (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1) :
    MeromorphicOn (familyTransform d χ w (familyCenter d χ w j)) positiveHalf := by
  intro z _
  by_cases h : z = 1
  · subst z
    obtain ⟨G, ha, he⟩ := centered_regular_one d χ w j hj hw hn
    exact ha.meromorphicAt.congr he.symm
  exact family_meromorphic_off_one d χ w _ h

/-- The real poles of the centered expression above a positive threshold
are precisely the real family zeros in the remaining open strip. -/
theorem centered_decomposition (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1)
    (hp : ∀ i, 0 < w i) {θ : ℝ} (hθ : 0 < θ) (hu : θ < 1) :
    let M := familyTransform d χ w (familyCenter d χ w j)
    ∃ (P : Finset ℝ) (r : ℝ → ℝ) (F : ℂ → ℂ),
      (∀ x, x ∈ P ↔ θ < x ∧ x < 1 ∧ ∃ i, LFunction (χ i) x = 0) ∧
      (∀ x ∈ P, 0 < r x) ∧ MeromorphicNFOn F positiveHalf ∧
      (∀ z ∈ positiveHalf, M =ᶠ[𝓝[≠] z] fun s ↦ F s + principalSum P r s) ∧
      (∀ x : ℝ, θ < x → AnalyticAt ℂ F x) ∧
      (∀ z : ℂ, 1 < z.re → AnalyticAt ℂ F z) := by
  intro M
  have hm : MeromorphicOn M positiveHalf := centered_meromorphic d χ w j hj hw hn
  have hb : ∀ z : ℂ, 1 ≤ z.re → 0 ≤ meromorphicOrderAt M z := by
    intro z hz
    by_cases h : z = 1
    · subst z
      exact (hm _ (show (1 : ℂ) ∈ positiveHalf by simp [positiveHalf])).meromorphicOrderAt_nonneg_iff.mpr
        (centered_regular_one d χ w j hj hw hn)
    have h₀ : z ≠ 0 := by rintro rfl; norm_num at hz
    exact (family_regular_at d χ w _ h₀ h fun i ↦
      LFunction_ne_zero_of_one_le_re _ (.inr h) hz).meromorphicOrderAt_nonneg
  have hz : ∀ x : ℝ, θ < x → (meromorphicOrderAt M (x : ℂ) < 0 ↔
      x < 1 ∧ ∃ i, LFunction (χ i) x = 0) := by
    intro x hx
    by_cases h : x < 1
    · rw [and_iff_right h]
      exact family_zero_order d χ w _ (Complex.ofReal_ne_zero.mpr (hθ.trans hx).ne')
        (by exact_mod_cast h.ne) hp
    · simp [h, not_lt.mpr (hb x (le_of_not_gt h))]
  have hs : ∀ x : ℝ, θ < x → meromorphicOrderAt M (x : ℂ) < 0 →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun s ↦ (s - x) * M s) (𝓝[≠] (x : ℂ)) (𝓝 (c : ℂ)) := by
    intro x hx h
    obtain ⟨h₁, hzero⟩ := (hz x hx).mp h
    exact family_residue_real d χ w _ (hθ.trans hx) h₁ hp hzero
  obtain ⟨P, r, F, hP, hr, hF, he, hy, hreg⟩ :=
    principal_decomposition hm hθ (fun z h ↦ hb z h.le) hs
  rw [max_eq_right hu.le] at hreg
  refine ⟨P, r, F, ?_, hr, hF, he, hy, hreg⟩
  intro x
  rw [hP]
  exact and_congr_right (hz x)

end ThreeSimplifications
