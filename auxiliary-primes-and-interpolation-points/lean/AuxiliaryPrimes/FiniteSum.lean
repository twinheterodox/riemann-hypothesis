module

public import AuxiliaryPrimes.Admissible
public import AuxiliaryPrimes.Reciprocity

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real Filter

lemma prime_class_bound {Y Z X τ c γ : ℝ} {U k : ℕ} (h : Admissible Y Z U k τ c γ)
    (hX : Y ≤ X) (ht : 0 < τ) (ht' : 2 * τ < 1) (hg : γ ≤ 1 / 8)
    {κ : ℕ → ℂ} (hw : ∀ n, ‖κ n‖ ≤ 1) (a : ℕ) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 2 * (U : ℝ) ^ (1 - γ) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ U → t ∉ E → ∀ y ∈ Set.Icc Y X,
        ‖smooth (primeModuli Z) (weights Z κ a) t y‖ ≤ y ^ (1 / 2 + τ) / 4 := by
  have hY := h.large
  have hy : 0 < Y := by linarith
  have hZ : 1 ≤ Z := by linarith [h.cutoff]
  have hz : 0 < Z := by linarith
  have hp := oddPrimes_le hz.le
  have hb := weights_bound hZ hw a
  refine uniform_bound (primeModuli Z) U k Z Y X c γ (1 / 2 + τ) (weights Z κ a)
    hp h.positive hz hy hg (by linarith) (by linarith) ?_ ?_ ?_ h.lower h.upper
    ((grid_card _ hp hz.le _ _).trans h.tests)
  · intro y hm
    have hyy := grid_lower _ hX hm
    have h1 : 1 ≤ y := by linarith
    have hs : 4 ≤ √y := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    rw [sqrt_eq_rpow] at hs
    linarith [hs.trans (rpow_le_rpow_of_exponent_le h1
      (by linarith : (1 : ℝ) / 2 ≤ 1 / 2 + τ))]
  · intro y hm
    exact coeff_one _ _ _ _ (hy.le.trans (grid_lower _ hX hm)) hp hZ hb
  · intro y hm
    exact coeff_ratio _ _ k (grid_lower _ hX hm) hy hp hZ hb ht h.diagonal

lemma admissible_bound {Y Z X τ c γ : ℝ} {U k : ℕ} (h : Admissible Y Z U k τ c γ)
    (hX : Y ≤ X) (ht : 0 < τ) (ht' : 2 * τ < 1) (hg : γ ≤ 1 / 8)
    {κ : ℕ → ℂ} (hw : ∀ n, ‖κ n‖ ≤ 1) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 4 * (U : ℝ) ^ (1 - γ) ∧
      ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → r ≤ U → r ∉ E →
        ∀ y ∈ Set.Icc Y X, ‖mangoldtSum Z κ r y‖ ≤ y ^ (1 / 2 + τ) / 2 := by
  choose E hcard hgood using prime_class_bound h hX ht ht' hg hw
  refine ⟨E 0 ∪ E 1, ?_, ?_⟩
  · have hu : ((E 0 ∪ E 1).card : ℝ) ≤ ((E 0).card : ℝ) + (E 1).card := by
      exact_mod_cast card_union_le (E 0) (E 1)
    linarith [hcard 0, hcard 1]
  intro r hr h2 hU hE y hy
  have hn : r ∉ E (r / 2 % 2) := by
    rcases Nat.mod_two_eq_zero_or_one (r / 2) with hh | hh
    · rw [hh]; exact fun h0 ↦ hE (mem_union_left _ h0)
    · rw [hh]; exact fun h1 ↦ hE (mem_union_right _ h1)
  have hY : 1 ≤ Y := by linarith [h.large]
  have hZ : 1 ≤ Z := by linarith [h.cutoff]
  rw [split_mangoldt Z κ r h2]
  refine (norm_add_le _ _).trans ?_
  have hm := hgood _ r hr.out.pos hU hn y hy
  have hT := (tail_bound hw (by linarith [hy.1] : 0 ≤ y) hZ r).trans
    (tail_ratio hY hZ hy.1 ht h.remainder)
  linarith

lemma floor_endpoint {U : ℝ} (hu : 4 ≤ U) :
    1 ≤ (⌊U⌋₊ : ℝ) ∧ log U / 2 ≤ log ⌊U⌋₊ ∧ log ⌊U⌋₊ ≤ log U := by
  have hf := Nat.lt_floor_add_one U
  have h : 1 ≤ (⌊U⌋₊ : ℝ) := by linarith
  have hu' : 0 < U := by linarith
  have hh : 0 < (⌊U⌋₊ : ℝ) := by linarith
  refine ⟨h, ?_, log_le_log hh (Nat.floor_le hu'.le)⟩
  have h' : U ≤ (⌊U⌋₊ : ℝ) ^ 2 := by nlinarith
  have hl := log_le_log hu' h'
  rw [log_pow] at hl
  push_cast at hl
  linarith

/-- Proposition 3.1, with an explicit exceptional-set exponent, uniform in the coefficients. -/
theorem mangoldt_bound {D B ν α τ C₀ : ℝ} (C₁ : ℝ) (hD : B ≤ D) (hB : 1 ≤ B)
    (hν : 0 < ν) (hνα : ν ≤ α) (hα : α < 2 * τ) (hτ : 2 * τ < 1) (hC : 0 < C₀) :
    let γ := min (1 / 8) ((2 * τ - α) / (128 * D))
    0 < γ ∧ ∀ᶠ Y : ℝ in atTop, ∀ U : ℝ, 0 < U → Y ^ ν ≤ log U →
      log U ≤ C₀ * Y ^ α * log Y ^ C₁ →
      ∀ κ : ℕ → ℂ, (∀ n, ‖κ n‖ ≤ 1) →
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ 4 * U ^ (1 - γ) ∧
        ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → (r : ℝ) ≤ U → r ∉ E →
          ∀ y ∈ Set.Icc Y (Y ^ B), ‖mangoldtSum (Y ^ D) κ r y‖ ≤ y ^ (1 / 2 + τ) / 2 := by
  intro γ
  have hd := hB.trans hD
  have hd' : 0 < D := by linarith
  have ht : 0 < τ := by linarith
  have hg : 0 < γ := by unfold γ; exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hg' : γ ≤ 1 / 8 := min_le_left _ _
  have hg'' : γ ≤ (2 * τ - α) / 2 / (64 * D) := by
    exact (show γ ≤ (2 * τ - α) / (128 * D) from min_le_right _ _).trans_eq (by ring)
  refine ⟨hg, ?_⟩
  filter_upwards [eventually_admissible C₁ hd hν hα ht hC hg hg'',
    (tendsto_rpow_atTop hν).eventually (eventually_ge_atTop (log 4))] with Y hA h4
  intro U hpos hu hv κ hw
  have hu' : 4 ≤ U := by
    by_contra! hn
    exact (not_lt_of_ge (h4.trans hu)) (log_lt_log (by positivity) hn)
  obtain ⟨hu1, hu2, hu3⟩ := floor_endpoint hu'
  obtain ⟨k, hk⟩ := hA _ hu1 (by linarith) (hu3.trans hv)
  obtain ⟨E, he, hgood⟩ := admissible_bound hk
    (Real.self_le_rpow_of_one_le (by linarith [hk.large]) hB) ht hτ hg' hw
  refine ⟨E, he.trans ?_, fun r _ h2 hr ↦ hgood r h2 (Nat.le_floor hr)⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (Nat.floor_le (by linarith)) (by linarith)) (by norm_num)

end AuxiliaryPrimes
