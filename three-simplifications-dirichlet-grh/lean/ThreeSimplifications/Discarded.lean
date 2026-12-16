module

public import ThreeSimplifications.Shares

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
variable {D : PrimeData Γ} {T : Finset Γ} {v : Γ → ℝ} {x b : ℝ}

open Classical in
/-- Split the discarded set at the three trivial restrictions. The multiplicities
of extensions and the unweighted coefficient estimate are hypotheses. -/
theorem discarded (ht : T.Nonempty) (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1)
    (Z U : Finset (AddChar Γ ℂ)) (o c η M : ℝ) (hc : 0 ≤ c)
    (hs : U ⊆ Z) (hn : U.card = 3) (hn' : ((Z \ U).card : ℝ) = 3 * (o - 1))
    (he : ∀ χ ∈ Z \ U, ‖uniformShare T χ - (c : ℂ)‖ ≤ η)
    (hm : ∀ χ ∈ Z, ‖G D χ x‖ ≤ M) :
    (∑ χ ∈ Z, ‖share T v χ‖ * ‖G D χ x‖) ≤
      (3 + 3 * (o - 1) * min 1 (c + (η + 1 / (x - 1)))) * M := by
  have h1 (χ : AddChar Γ ℂ) := share_le_one ht (fun i h ↦ (bounds hx hb (ho i h)).1) χ
  have h2 (χ : AddChar Γ ℂ) (h : χ ∈ Z \ U) :
      ‖share T v χ‖ ≤ min 1 (c+(η+1/(x-1))) := by
    refine le_min (h1 χ) ?_
    have hs' := (norm_sub_le_norm_sub_add_norm_sub (share T v χ) (uniformShare T χ)
      (c : ℂ)).trans (add_le_add (share_error ht hx hb ho χ) (he χ h))
    have ht' := norm_sub_norm_le (share T v χ) (c : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at ht'
    linarith
  rw [← sum_sdiff hs]
  refine (add_le_add (sum_le_sum (s := Z \ U) (fun χ h ↦
    mul_le_mul (h2 χ h) (hm χ (mem_sdiff.mp h).1) (norm_nonneg _) ((norm_nonneg _).trans (h2 χ h))))
    (sum_le_sum (s := U) (fun χ h ↦ (mul_le_of_le_one_left (norm_nonneg _) (h1 χ)).trans
      (hm χ (hs h))))).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hn,hn']
  push_cast
  exact le_of_eq (by ring)

end ThreeSimplifications
