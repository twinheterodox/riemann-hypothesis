module

public import ThreeSimplifications.PrimitivePowers
public import ThreeSimplifications.DiscardedExact
public import ThreeSimplifications.FixedCount

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset DirichletCharacter

variable {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)

open Classical in
/-- One cyclic host in the notation of the arithmetic corollary.
The data describe local factors and an unweighted distribution of tops.
The sign and exceptional-character conditions are recorded as restrictions. -/
def CyclicHost (C ε Dₕ x : ℝ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (D : PrimeData Γ) (H : AddSubgroup Γ) (a : Γ) (T S R : Finset Γ)
    (m : ℕ) (v : Γ → ℝ) (W : Γ → H → ℕ → Γ → ℝ) (b h θ p E : ℝ)
    (ξ : Subgroup.zpowers ψ ↪ AddChar Γ ℂ)
    (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (_ : DecidableEq Q)
    (q : Γ → Q) (ω : Subgroup.zpowers ψ → AddChar Q ℂ),
    let A := univ.map ξ
    let δ := 2 * (S.card : ℝ) / R.card
    let Z := univ.filter (fixed H) \ A
    Inputs D H a T S R m v W x b h θ p E ∧
    A ⊆ univ.filter (fixed H) ∧ (∀ χ ∈ A, χ a = 1) ∧
    Realizes (powerLevel ψ) (powerCharacter ψ) 1 D ξ x ∧
    Fintype.card Q = orderOf ψ ∧ (R.card : ℝ) / (2 * Fintype.card H) = Fintype.card Q ∧
    (∀ i, ∀ t ∈ T, ξ i t = ω i (q t)) ∧ (∀ i, i ≠ 1 → ω i ≠ 0) ∧
    (∀ c, |fractions T q c - idealMass c| ≤ x ^ (-1 + ε)) ∧
    0 ≤ E ∧ E / (T.card * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε) ∧ x ^ (-ε) ≤ δ ∧
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ θ ∧ 2 * R.card * (x + 1) * θ ≤ 1 / x ∧
    h / b ≤ Dₕ * x ^ (-1 / 2 + ε) ∧ ∀ χ ∈ Z, ‖G D χ x‖ ≤ x ^ (1 / 2 + ε)

open Classical in
theorem cyclic_host_reduction {C ε Dₕ x : ℝ} (h : CyclicHost ψ C ε Dₕ x) :
    FamilyHost (powerLevel ψ) (powerCharacter ψ) (powerWeight ψ) 1 C ε
      (max 1 (max Dₕ (4 * (orderOf ψ : ℝ)))) x := by
  classical
  obtain ⟨Γ, grp, fin, dec, D, H, a, T, S, R, m, v, W, b, h, θ, p, E, ξ, Q, qgrp, qfin,
    qdec, q, ω, z, ha, hi, hr, ho, ho', hv, hn, hp, hE, har, hδ, hp₀, hp₁, hθ, hthin, hh, hm⟩ := h
  let L := max 1 (max Dₕ (4 * (orderOf ψ : ℝ)))
  let κ := fun χ : AddChar Γ ℂ ↦ if χ = 0 then (1 : ℝ) else 1 / (3 * (orderOf ψ : ℝ) + 1)
  have hk (i : Subgroup.zpowers ψ) : κ (ξ i) = powerWeight ψ i := by
    have he : ξ i = 0 ↔ i = 1 := by rw [← hr.1, ξ.injective.eq_iff]
    simp only [κ, powerWeight, he, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hx : 0 ≤ x := by linarith [z.hx]
  have hd : Dₕ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : 4 * (orderOf ψ : ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hq : (Fintype.card Q : ℝ) ≤ L := by rw [ho]; linarith [Nat.cast_nonneg (α := ℝ) (orderOf ψ)]
  refine ⟨Γ, grp, fin, dec, D, H, a, T, S, R, m, v, W, b, h, θ, p, E,
    (Fintype.card Q : ℝ) * x ^ (-1 + ε), ξ, κ, z, ha, hi, hr, hk, ?_, hE, har, hδ, hp₀, hp₁,
    ho'.le.trans hq, hθ, hthin, hh.trans (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hx _)),
    mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hx _), ?_, hm⟩
  · intro χ hχ hne
    obtain ⟨i, _, rfl⟩ := mem_map.mp hχ
    have hi' : i ≠ 1 := fun e ↦ hne (e.symm ▸ hr.1)
    have hb := coset_error T q (ξ i) (ω i) (hv i) hp
    rw [idealWeight, ite_eq_right (hn i hi'), ho] at hb
    rw [hk, powerWeight, ite_eq_right hi', ho]
    push_cast at hb ⊢
    exact hb
  · have hle := card_le_card (sdiff_subset (s := univ.filter (fixed H)) (t := univ.map ξ))
    apply le_trans (Nat.cast_le.mpr hle)
    rw [fixed_in_host H R z.half, ho', ho]
    exact h₄

open Classical in
theorem cyclic_criterion {C : ℝ} (hC : 0 ≤ C)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ Dₕ : ℝ, 0 < Dₕ ∧ ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧
        ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), CyclicHost ψ C ε Dₕ x)
    (i : Subgroup.zpowers ψ) (z : ℂ) (hz : 1 / 2 < z.re) (hz' : z.re < 1) :
    LFunction (powerCharacter ψ i) z ≠ 0 := by
  apply cyclic_zero_free ψ hC _ i z hz hz'
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro ε he hd
  obtain ⟨Dₕ, _, h'⟩ := h ε he hd
  refine ⟨max 1 (max Dₕ (4 * (orderOf ψ : ℝ))), le_max_left _ _, ?_⟩
  intro N
  obtain ⟨Y, hY, hwin⟩ := h' N
  exact ⟨Y, hY, fun x hx ↦ cyclic_host_reduction ψ (hwin x hx)⟩

end ThreeSimplifications
