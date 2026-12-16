module

public import AuxiliaryPrimes.FiniteSum

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Finset


lemma absorb_loss {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (A : ℝ) :
    ∀ᶠ U : ℝ in atTop, A * U ^ (1 - γ) ≤ η * U ^ (1 - γ / 2) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_rpow_atTop
    (half_pos hγ)).eventually_ge_atTop (A / η)] with U hu h
  have hh : A ≤ η * U ^ (γ / 2) := (div_le_iff₀' hη).mp h
  refine (mul_le_mul_of_nonneg_right hh (rpow_nonneg hu.le (1 - γ))).trans_eq ?_
  rw [mul_assoc, ← rpow_add hu]
  ring_nf

lemma small_gamma {ε B : ℝ} (he : 0 < ε) (he' : ε < 1 / 52) (hB : 1 ≤ B) :
    0 < ε / (64000 * B) ∧ ε / (64000 * B) ≤ 1 / 8 := by
  have h : 0 < B := by linarith
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- A uniform selection bound at either scale of Section 4. The candidate
set and its tests can depend on all earlier choices. -/
theorem progression_screen {ε B C η : ℝ} (he : 0 < ε) (he' : ε < 1 / 52)
    (hB : 1 ≤ B) (K : ℕ) (hC : 0 ≤ C) (hη : 0 < η) :
    let γ := ε / (64000 * B)
    ∀ᶠ Y : ℝ in atTop, ∀ U : ℝ, 0 < U → Y ^ (ε / 5) ≤ log U →
      log U ≤ Y ^ (ε / 5) * log Y ^ 2 →
      ∀ κ : Fin K → ℕ → ℂ, (∀ i n, ‖κ i n‖ ≤ 1) →
      ∀ P D : Finset ℕ, U ^ (1 - γ / 2) ≤ P.card → (D.card : ℝ) ≤ C * U ^ (3 / 8 : ℝ) →
        ∃ S ⊆ P, (1 - η) * P.card ≤ (S.card : ℝ) ∧ Disjoint S D ∧
          ∀ (r : ℕ) [Fact r.Prime], r ∈ S → r ≠ 2 → (r : ℝ) ≤ U →
            ∀ i, ∀ y ∈ Set.Icc Y (Y ^ B),
              ‖mangoldtSum (Y ^ (400 * B)) (κ i) r y‖ ≤ y ^ (1 / 2 + ε / 2) / 2 := by
  intro γ
  have hpos : 0 < B := by linarith
  obtain ⟨hg,hg'⟩ := small_gamma he he' hB
  have heq : min (1 / 8 : ℝ) ((2 * (ε / 2) - ε / 5) / (128 * (400 * B))) = γ := by
    rw [show (2 * (ε / 2) - ε / 5) / (128 * (400 * B)) = ε / (64000 * B) by ring]
    exact min_eq_right hg'
  have hm := (mangoldt_bound (D := 400 * B) (ν := ε / 5) (α := ε / 5)
    (τ := ε / 2) (C₀ := 1) 2 (by linarith) hB (by linarith) le_rfl (by linarith)
    (by linarith) one_pos).2
  rw [heq] at hm
  obtain ⟨u,h⟩ := eventually_atTop.mp (absorb_loss hg hη (C + K * 4))
  filter_upwards [hm, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < ε / 5 by linarith)).eventually_ge_atTop (log (max 1 u))]
      with Y hY hy hl
  intro U hU hu hv κ hk P D hp hd
  have hlarge : max 1 u ≤ U :=
    (log_le_log_iff (by positivity) hU).mp (hl.trans hu)
  have h1 := (le_max_left 1 u).trans hlarge
  have hupper : log U ≤ 1 * Y ^ (ε / 5) * log Y ^ (2 : ℝ) := by simpa using hv
  choose E hE hgood using (fun i ↦ hY U hU hu hupper (κ i) (hk i))
  let F := D ∪ univ.biUnion E
  have hsum : ((univ.biUnion E).card : ℝ) ≤ (K : ℝ) * (4 * U ^ (1 - γ)) := by
    refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s := univ) (t := E))) ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin K, 4 * U ^ (1 - γ) := sum_le_sum (fun i _ ↦ hE i)
      _ = _ := by simp
  have hloss : (F.card : ℝ) ≤ η * P.card := by
    have hD := hd.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h1 (show (3 / 8 : ℝ) ≤ 1 - γ by change γ ≤ _ at hg'; linarith)) hC)
    have hF : F.card ≤ D.card + (univ.biUnion E).card := card_union_le _ _
    calc
      _ ≤ (D.card : ℝ) + (univ.biUnion E).card := by exact_mod_cast hF
      _ ≤ (C + K * 4) * U ^ (1 - γ) := by linarith
      _ ≤ η * U ^ (1 - γ / 2) := h U ((le_max_right 1 u).trans hlarge)
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hη.le
  refine ⟨P \ F, sdiff_subset, ?_, ?_, ?_⟩
  · have hle : P.card ≤ (P \ F).card + F.card := by
      have hsub : P ⊆ P \ F ∪ F := by grind
      exact (card_le_card hsub).trans (card_union_le _ _)
    have h' : (P.card : ℝ) ≤ ((P \ F).card : ℝ) + F.card := by exact_mod_cast hle
    linarith
  · exact disjoint_left.mpr fun _ hr hrd ↦ (mem_sdiff.mp hr).2 (mem_union_left _ hrd)
  · intro r inst hr hr2 hrU i
    exact hgood i r hr2 hrU (fun hi ↦
      (mem_sdiff.mp hr).2 (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,hi⟩)))

end AuxiliaryPrimes
