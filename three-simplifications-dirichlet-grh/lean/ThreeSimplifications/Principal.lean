module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology

/-- A nonzero residue rules out any analytic choice of value at the point. -/
theorem order_neg_of_residue {M : ℂ → ℂ} {z c : ℂ} (hm : MeromorphicAt M z)
    (hc : c ≠ 0) (ht : Tendsto (fun s ↦ (s - z) * M s) (𝓝[≠] z) (𝓝 c)) :
    meromorphicOrderAt M z < 0 := by
  by_contra! he
  obtain ⟨g, ha, hg⟩ := hm.meromorphicOrderAt_nonneg_iff.mp he
  have hh : ContinuousAt (fun s ↦ (s - z) * g s) z :=
    (continuousAt_id.sub continuousAt_const).mul ha.continuousAt
  have hu := tendsto_nhds_unique_of_eventuallyEq ht
    (tendsto_nhdsWithin_of_tendsto_nhds hh) (hg.mono fun s h ↦ congrArg ((s - z) * ·) h)
  exact hc (by simpa using hu)

/-- A meromorphic function whose product with the local coordinate tends to zero
has a removable singularity. -/
theorem order_nonneg_of_residue_zero {M : ℂ → ℂ} {z : ℂ} (hm : MeromorphicAt M z)
    (ht : Tendsto (fun s ↦ (s - z) * M s) (𝓝[≠] z) (𝓝 0)) :
    0 ≤ meromorphicOrderAt M z := by
  have hl : MeromorphicAt (fun s ↦ s - z) z :=
    (analyticAt_id.fun_sub analyticAt_const).meromorphicAt
  have h := (tendsto_zero_iff_meromorphicOrderAt_pos (hl.mul hm)).mp ht
  rw [meromorphicOrderAt_mul hl hm, meromorphicOrderAt_id_sub_const] at h
  generalize meromorphicOrderAt M z = k at *
  cases k with
  | top => exact le_top
  | coe k =>
    rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_pos] at h
    exact WithTop.coe_nonneg.mpr (by omega)

/-- Remove the principal part without prescribing a value at the pole. -/
theorem remove_simple {M : ℂ → ℂ} {z c : ℂ} (hm : MeromorphicAt M z)
    (ht : Tendsto (fun s ↦ (s - z) * M s) (𝓝[≠] z) (𝓝 c)) :
    0 ≤ meromorphicOrderAt (fun s ↦ M s - c / (s - z)) z := by
  refine order_nonneg_of_residue_zero (hm.fun_sub (analyticAt_const.meromorphicAt.fun_div
    (analyticAt_id.fun_sub analyticAt_const).meromorphicAt)) ?_
  have hu := ht.sub_const c
  rw [sub_self] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr (show s ≠ z from hs))]

def positiveHalf : Set ℂ := {z | 0 < z.re}

/-- Meromorphic continuation and compactness give finiteness even if the
nonreal poles have unbounded imaginary part. -/
theorem finite_real_poles {M : ℂ → ℂ} (hm : MeromorphicOn M positiveHalf)
    {θ b : ℝ} (hθ : 0 < θ) (hb : ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt M z) :
    {x : ℝ | θ < x ∧ meromorphicOrderAt M (x : ℂ) < 0}.Finite := by
  let K := Complex.ofReal '' Set.Icc θ b
  have hk : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hr : MeromorphicOn M K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hm _ (hθ.trans_le hx.1)
  have hd := hk.finite_sdiff_of_mem_codiscreteWithin hr.analyticAt_mem_codiscreteWithin
  apply (hd.preimage Complex.ofReal_injective.injOn).subset
  rintro x ⟨hx, ho⟩
  have hxb : x ≤ b := le_of_not_gt fun h ↦ ho.not_ge (hb x h)
  exact ⟨⟨x, ⟨hx.le, hxb⟩, rfl⟩, fun ha ↦
    ho.not_ge (AnalyticAt.meromorphicOrderAt_nonneg ha)⟩

/-- The real principal parts, evaluated off the finite set of poles. -/
def principalSum (P : Finset ℝ) (r : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∑ x ∈ P, (r x : ℂ) / (s - x)

lemma principal_regular {P : Finset ℝ} (r : ℝ → ℝ) {z : ℂ}
    (h : ∀ x ∈ P, z ≠ (x : ℂ)) : AnalyticAt ℂ (principalSum P r) z := by
  unfold principalSum
  apply Finset.analyticAt_fun_sum
  intro x hx
  exact analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const)
    (sub_ne_zero.mpr (h x hx))

lemma remove_regular {M G : ℂ → ℂ} {z : ℂ}
    (hm : MeromorphicAt M z) (hg : AnalyticAt ℂ G z)
    (hn : 0 ≤ meromorphicOrderAt M z) :
    0 ≤ meromorphicOrderAt (fun s ↦ M s - G s) z := by
  obtain ⟨g, ha, he⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
  apply (hm.fun_sub hg.meromorphicAt).meromorphicOrderAt_nonneg_iff.mpr
  exact ⟨_, ha.fun_sub hg, he.sub (Filter.EventuallyEq.refl _ G)⟩

lemma remove_principal {M : ℂ → ℂ} {P : Finset ℝ} {r : ℝ → ℝ} {x : ℝ}
    (hm : MeromorphicAt M (x : ℂ)) (hx : x ∈ P)
    (ht : Tendsto (fun s ↦ (s - x) * M s) (𝓝[≠] (x : ℂ)) (𝓝 (r x : ℂ))) :
    0 ≤ meromorphicOrderAt (fun s ↦ M s - principalSum P r s) (x : ℂ) := by
  classical
  have hg : AnalyticAt ℂ (principalSum (P.erase x) r) (x : ℂ) :=
    principal_regular r fun y hy h ↦ (Finset.mem_erase.mp hy).1 (Complex.ofReal_injective h.symm)
  have he : (fun s ↦ M s - principalSum P r s) =
      fun s ↦ (M s - (r x : ℂ) / (s - x)) - principalSum (P.erase x) r s := by
    funext s
    unfold principalSum
    rw [← Finset.add_sum_erase _ _ hx, sub_add_eq_sub_sub]
  rw [he]
  exact remove_regular (hm.fun_sub (analyticAt_const.meromorphicAt.fun_div
    (analyticAt_id.fun_sub analyticAt_const).meromorphicAt)) hg (remove_simple hm ht)

/-- Construct the real-pole decomposition required by the pointwise criterion.
The analytic remainder is normalized at removable singularities. -/
theorem principal_decomposition {M : ℂ → ℂ} (hm : MeromorphicOn M positiveHalf)
    {θ b : ℝ} (hθ : 0 < θ) (hb : ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt M z)
    (hs : ∀ x : ℝ, θ < x → meromorphicOrderAt M (x : ℂ) < 0 →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun s ↦ (s - x) * M s) (𝓝[≠] (x : ℂ)) (𝓝 (c : ℂ))) :
    ∃ (P : Finset ℝ) (r : ℝ → ℝ) (F : ℂ → ℂ),
      (∀ x, x ∈ P ↔ θ < x ∧ meromorphicOrderAt M (x : ℂ) < 0) ∧
      (∀ x ∈ P, 0 < r x) ∧ MeromorphicNFOn F positiveHalf ∧
      (∀ z ∈ positiveHalf, M =ᶠ[𝓝[≠] z] fun s ↦ F s + principalSum P r s) ∧
      (∀ x : ℝ, θ < x → AnalyticAt ℂ F x) ∧
      (∀ z : ℂ, max θ b < z.re → AnalyticAt ℂ F z) := by
  classical
  let P := (finite_real_poles hm hθ hb).toFinset
  have hp : ∀ x, x ∈ P ↔ θ < x ∧ meromorphicOrderAt M (x : ℂ) < 0 :=
    fun _ ↦ Set.Finite.mem_toFinset _
  have hex : ∀ x : ℝ, ∃ c : ℝ, x ∈ P → 0 < c ∧
      Tendsto (fun s ↦ (s - x) * M s) (𝓝[≠] (x : ℂ)) (𝓝 (c : ℂ)) := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨c, hc⟩ := hs x ((hp x).mp hx).1 ((hp x).mp hx).2
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose r hr using hex
  let R := fun s ↦ M s - principalSum P r s
  have hR : MeromorphicOn R positiveHalf := by
    intro z hz
    apply (hm z hz).fun_sub
    unfold principalSum
    apply MeromorphicAt.fun_sum
    intro x _
    exact analyticAt_const.meromorphicAt.fun_div (analyticAt_id.fun_sub analyticAt_const).meromorphicAt
  let F := toMeromorphicNFOn R positiveHalf
  have hF : MeromorphicNFOn F positiveHalf := meromorphicNFOn_toMeromorphicNFOn _ _
  have reg : ∀ z ∈ positiveHalf, 0 ≤ meromorphicOrderAt R z → AnalyticAt ℂ F z := by
    intro z hz hn
    exact (hF hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      ((meromorphicOrderAt_toMeromorphicNFOn hR hz).symm ▸ hn)
  refine ⟨P, r, F, hp, fun x hx ↦ (hr x hx).1, hF, ?_, ?_, ?_⟩
  · intro z hz
    filter_upwards [hR.toMeromorphicNFOn_eq_self_on_nhdsNE hz] with s he
    change M s = toMeromorphicNFOn R positiveHalf s + principalSum P r s
    rw [he]
    exact (sub_add_cancel _ _).symm
  · intro x hx
    have hz : (x : ℂ) ∈ positiveHalf := hθ.trans hx
    apply reg _ hz
    by_cases hx' : x ∈ P
    · exact remove_principal (hm _ hz) hx' (hr x hx').2
    · refine remove_regular (hm _ hz) (principal_regular r ?_) ?_
      · exact fun y hy h ↦ hx' (Complex.ofReal_injective h ▸ hy)
      · exact le_of_not_gt fun h ↦ hx' ((hp x).mpr ⟨hx, h⟩)
  · intro z hz
    obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
    have hz' : z ∈ positiveHalf := hθ.trans hz₁
    refine reg z hz' (remove_regular (hm _ hz') (principal_regular r ?_) (hb z hz₂))
    rintro x hx rfl
    exact ((hp x).mp hx).2.not_ge (hb x hz₂)

end ThreeSimplifications
