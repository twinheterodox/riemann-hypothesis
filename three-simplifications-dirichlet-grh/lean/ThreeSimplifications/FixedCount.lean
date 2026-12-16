module

public import ThreeSimplifications.Translate

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (H : AddSubgroup Γ)

open Classical in
/-- Count surviving characters directly by orthogonality, before choosing
any identification of the quotient group. -/
theorem fixed_count :
    (univ.filter (fixed H)).card * Fintype.card H = Fintype.card Γ := by
  classical
  have he (ξ : AddChar Γ ℂ) :
      ∑ u : H, ξ u.val = if fixed H ξ then (Fintype.card H : ℂ) else 0 :=
    AddChar.sum_eq_ite (ξ.compAddMonoidHom H.subtype)
  have ht : (∑ ξ : AddChar Γ ℂ, ∑ u : H, ξ u.val) = (Fintype.card Γ : ℂ) := by
    rw [sum_comm]
    have heq (u : H) : u.val = 0 ↔ u = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h]; rfl⟩
    simp only [AddChar.sum_apply_eq_ite, heq, sum_ite_eq', mem_univ, ite_true]
  simp only [he, ← sum_filter, sum_const, nsmul_eq_mul] at ht
  exact_mod_cast ht

open Classical in
theorem fixed_in_host (R : Finset Γ) (hR : Fintype.card Γ = 2 * R.card) :
    ((univ.filter (fixed H)).card : ℝ) = 4 * ((R.card : ℝ) / (2 * Fintype.card H)) := by
  have hn : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  have he : ((univ.filter (fixed H)).card : ℝ) * Fintype.card H = 2 * R.card := by
    exact_mod_cast (fixed_count H).trans hR
  field_simp
  linarith

end ThreeSimplifications
