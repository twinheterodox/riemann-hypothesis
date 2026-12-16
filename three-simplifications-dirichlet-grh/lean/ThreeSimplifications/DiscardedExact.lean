module

public import ThreeSimplifications.CyclicWeights

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

variable {Γ Q : Type*} [AddCommGroup Γ] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  (T : Finset Γ) (q : Γ → Q) (v : Γ → ℝ)

theorem assigned_transform (ξ : AddChar Γ ℂ) (ω : AddChar Q ℂ)
    (h : ∀ t ∈ T, ξ t = ω (q t)) : fourierMass (assigned T q v) ω = share T v ξ := by
  unfold fourierMass share assigned
  rw [sum_div T, ← sum_fiberwise T q (fun t ↦ ξ t * (v t : ℂ) / ↑(∑ i ∈ T, v i))]
  apply sum_congr rfl
  intro a _
  rw [Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro t ht
  obtain ⟨ht', he⟩ := mem_filter.mp ht
  rw [Complex.ofReal_div, h t ht', he, div_mul_eq_mul_div, mul_comm (v t : ℂ)]

theorem uniform_transform (ξ : AddChar Γ ℂ) (ω : AddChar Q ℂ)
    (h : ∀ t ∈ T, ξ t = ω (q t)) : fourierMass (fractions T q) ω = uniformShare T ξ := by
  have he : fractions T q = assigned T q (fun _ ↦ 1) := by
    ext a
    simp [assigned, fractions]
  simpa [he, share, uniformShare] using assigned_transform T q (fun _ ↦ 1) ξ ω h

theorem coset_error (ξ : AddChar Γ ℂ) (ω : AddChar Q ℂ)
    (h : ∀ t ∈ T, ξ t = ω (q t)) {ρ : ℝ}
    (hp : ∀ a, |fractions T q a - idealMass a| ≤ ρ) :
    ‖uniformShare T ξ - (idealWeight ω : ℂ)‖ ≤ Fintype.card Q * ρ := by
  rw [← uniform_transform T q ξ ω h, ← ideal_transform]
  apply le_trans (fourier_error _ _ _)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) (fun a _ ↦ hp a)

variable {S : Type*} [AddCommGroup S] [Fintype S]
theorem mass_bound {I : Type*} (U : Finset I) (proj : I → Q) (w : I → ℝ)
    (hu : U.Nonempty) (hw : ∀ i ∈ U, 0 < w i) (ω : AddChar Q ℂ) :
    ‖fourierMass (assigned U proj w) ω‖ ≤ 1 := by
  classical
  have hs := sum_pos hw hu
  have h0 (a : Q) : 0 ≤ assigned U proj w a :=
    sum_nonneg fun i hi ↦ div_nonneg (hw i (mem_filter.mp hi).1).le hs.le
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
    fun a ↦ abs_of_nonneg (h0 a)]
  unfold assigned
  rw [sum_fiberwise U proj, ← sum_div, div_self hs.ne']

open Classical in
/-- The paper's discarded bound with the actual L1 discrepancy. The
quotient of the host is a four-element sign factor times Q. -/
theorem discarded_exact (hS : Fintype.card S = 4)
    (A : Finset (AddChar (S × Q) ℂ)) (hA : A.card = Fintype.card Q)
    (h₀ : 0 ∈ A) (he : ∀ ξ ∈ A, restriction ξ = 0 → ξ = 0)
    {I : Type*} (U₀ : Finset I) (proj : I → Q) (w : I → ℝ)
    (ht : U₀.Nonempty) (hv : ∀ t ∈ U₀, 0 < w t)
    (G : AddChar (S × Q) ℂ → ℂ) (M : ℝ) (hm : ∀ ξ ∈ univ \ A, ‖G ξ‖ ≤ M) :
    let o := (Fintype.card Q : ℝ)
    let c := 1 / (3 * o + 1)
    let L := ∑ a, |assigned U₀ proj w a - idealMass a|
    (∑ ξ ∈ univ \ A, ‖fourierMass (assigned U₀ proj w) (restriction ξ)‖ * ‖G ξ‖) ≤
      (3 + 3 * (o - 1) * min 1 (c + L)) * M := by
  classical
  intro o c L
  let Z := univ \ A
  let U := Z ∩ extensions S (0 : AddChar Q ℂ)
  have hs : U ⊆ Z := inter_subset_left
  obtain ⟨hn, hn'⟩ := discarded_counts hS A hA h₀ he
  have hu : (U.card : ℝ) = 3 := by exact_mod_cast hn
  have hz : ((Z \ U).card : ℝ) = 3 * (o - 1) := by
    change (↑((univ \ A) \ ((univ \ A) ∩ extensions S (0 : AddChar Q ℂ))).card : ℝ) = _
    rw [hn', Nat.cast_mul, Nat.cast_sub (Fintype.card_pos (α := Q))]
    norm_num [o]
  have h₁ := fun ξ : AddChar (S × Q) ℂ ↦ mass_bound U₀ proj w ht hv (restriction ξ)
  have h₂ (ξ : AddChar (S × Q) ℂ) (h : ξ ∈ Z \ U) : ‖fourierMass (assigned U₀ proj w) (restriction ξ)‖ ≤ min 1 (c + L) := by
    refine le_min (h₁ ξ) ?_
    have hr : restriction ξ ≠ 0 := fun e ↦
      (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_filter.mpr ⟨mem_univ _, e⟩⟩)
    have hd := fourier_error (assigned U₀ proj w) idealMass (restriction ξ)
    rw [ideal_transform, idealWeight, ite_eq_right hr] at hd
    have hc : 0 ≤ c := by unfold c o; positivity
    have hb := norm_sub_norm_le (fourierMass (assigned U₀ proj w) (restriction ξ)) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at hb
    exact (sub_le_iff_le_add'.mp (hb.trans hd))
  change (∑ ξ ∈ Z, ‖fourierMass (assigned U₀ proj w) (restriction ξ)‖ * ‖G ξ‖) ≤ _
  rw [← sum_sdiff hs]
  refine (add_le_add (sum_le_sum (s := Z \ U) (fun ξ h ↦
    mul_le_mul (h₂ ξ h) (hm ξ (mem_sdiff.mp h).1) (norm_nonneg _) ((norm_nonneg _).trans (h₂ ξ h))))
    (sum_le_sum (s := U) (fun ξ h ↦ (mul_le_of_le_one_left (norm_nonneg _) (h₁ ξ)).trans
      (hm ξ (hs h))))).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hu, hz]
  exact le_of_eq (by ring)

end ThreeSimplifications
