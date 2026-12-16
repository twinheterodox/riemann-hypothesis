module

public import AuxiliaryPrimes.CombinedCost
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real Filter

lemma coset_size {α : Type*} [AddCommGroup α] [Fintype α] (H : AddSubgroup α)
    [DecidableEq (α ⧸ H)] (b : α ⧸ H) :
    (groupSet (QuotientAddGroup.mk' H) b).card = Nat.card H := by
  have h := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective
    (QuotientAddGroup.mk'_surjective H) b)
  rw [QuotientAddGroup.ker_mk'] at h
  have he : (QuotientAddGroup.mk' H) ⁻¹' {b} =
      (↑(groupSet (QuotientAddGroup.mk' H) b) : Set α) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, groupSet,
      fibre, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he] at h
  exact (Nat.card_eq_finsetCard _).symm.trans h

/-- Theorem 2.1. The threshold for x precedes the choices of group,
subgroup and short length. The zero class has weight four. -/
theorem interpolation_points {ε A B : ℝ} (he : 0 < ε) (he' : ε < 1 / 52)
    (hb : 0 < B) (g₀ L₀ : ℕ) :
    let h := 2 + 8 * ε
    let K := shortCap ε
    let s := cellCount K
    ∀ᶠ x : ℝ in atTop, ∀ (α : Type*) [AddCommGroup α] [Fintype α] [DecidableEq α]
      (H : AddSubgroup α) [DecidableEq (α ⧸ H)] (L : ℕ),
      Nat.card (α ⧸ H) ≤ g₀ → L ≤ L₀ → B * x ^ h ≤ Fintype.card α →
      (Fintype.card α : ℝ) ≤ A * x ^ h →
      let δ := x ^ (-(ε / 8))
      let u := ⌈δ⁻¹⌉₊
      let m := tileCount h x s
      let G := (m + 4) * (s * u)
      ∃ T : Finset α, ∃ a : ℕ, 0 < a ∧
        (∀ b, (fibre (QuotientAddGroup.mk' H) T b).card = quota 0 b a) ∧
        δ * Fintype.card α / 2 ≤ T.card ∧ (T.card : ℝ) ≤ δ * Fintype.card α ∧
        Spaced T ⌈x ^ (ε / 4)⌉₊ u s m K (longCap h x δ G) L := by
  intro h K s
  have hb' : 0 < B / (g₀ + 1 : ℝ) := by positivity
  filter_upwards [budget_eventually (A := A) he he' hb' g₀ L₀] with x hgood
  intro α _ _ _ H _ L hg hL hlo hhi δ u m G
  let := Fintype.ofFinite (α ⧸ H)
  have hcard := H.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_eq_fintype_card (α := α), Nat.card_eq_fintype_card (α := α ⧸ H)] at hcard
  rw [Nat.card_eq_fintype_card] at hg
  have hreal : (Fintype.card α : ℝ) = Fintype.card (α ⧸ H) * (Nat.card H : ℝ) := by
    exact_mod_cast hcard
  have hn : B / (g₀ + 1 : ℝ) * x ^ h ≤ Nat.card H := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply hlo.trans
    rw [hreal, mul_comm]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hg).trans (by linarith)) (by positivity)
  obtain ⟨hl, hu, hn', hm, hc⟩ := hgood _ _ _ _ hn hg hhi hL
  rw [show 2 * (ε / 8) = ε / 4 by ring] at hm
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 14) (enough_cells he he')
  obtain ⟨T, a, ha, hq, ht, ht', hw⟩ :=
    finite_orbits hl hu hn' (QuotientAddGroup.mk' H) 0 K (longCap h x δ G) L
      (coset_size H) hs hm hc
  refine ⟨T, a, ha, hq, ?_, ?_, hw⟩
  · rw [hreal]; exact ht
  · rw [hreal]; exact ht'

end AuxiliaryPrimes
