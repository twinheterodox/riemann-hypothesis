module

public import AuxiliaryPrimes.Layout

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

def allocation (δ : ℝ) (n : ℕ) := ⌊6 * (δ * n) / 25⌋₊

def margin (δ : ℝ) (n : ℕ) := δ * n / 100

def maxDeletions (δ : ℝ) (n K : ℕ) := ⌊margin δ n / (K + 1)⌋₊

lemma deletion_allowance (δ : ℝ) (n K : ℕ) (hδ : 0 ≤ δ) :
    (maxDeletions δ n K : ℝ) * (K + 1) ≤ margin δ n := by
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by unfold margin; positivity))

lemma allocation_bounds {δ : ℝ} {n : ℕ} (h : 300 ≤ δ * n) :
    0 < allocation δ n ∧
    δ * n * (71 / 100) ≤ 3 * (allocation δ n : ℝ) ∧
    4 * (allocation δ n : ℝ) ≤ δ * n * (96 / 100) := by
  unfold allocation
  have hl := Nat.lt_floor_add_one (6 * (δ * n) / 25)
  have hu := Nat.floor_le (show 0 ≤ 6 * (δ * n) / 25 by linarith)
  exact ⟨Nat.floor_pos.mpr (by linarith), by linarith, by linarith⟩

lemma allocation_total {δ : ℝ} {n g : ℕ} (hg : 1 ≤ g) (h : 300 ≤ δ * n) :
    δ * (g * (n : ℝ)) / 2 ≤ ((3 * g + 1 : ℕ) : ℝ) * allocation δ n ∧
    ((3 * g + 1 : ℕ) : ℝ) * allocation δ n ≤ δ * (g * (n : ℝ)) := by
  have h' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨_, hl, hu⟩ := allocation_bounds h
  have hpos : 0 ≤ (g : ℝ) * (δ * n) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) g),
      Nat.cast_nonneg (α := ℝ) (allocation δ n)]
  · linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) g),
      mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) (allocation δ n))]

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

def groupSet (f : α → β) (b : β) := fibre f univ b

lemma fibre_eq_inter (f : α → β) (b : β) (T : Finset α) : fibre f T b = T ∩ groupSet f b := by
  ext x
  simp [fibre, groupSet]

def miss (p : Fin 3 → Prop) (δ : ℝ) (n : ℕ) (S : Finset α) (ω : α → Fin 3) :=
  margin δ n ≤ |((selected p ω ∩ S).card : ℝ) - S.card * mass (label δ) p|

lemma miss_bound {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1) (p : Fin 3 → Prop) {n : ℕ}
    {S : Finset α} (hs : S.card = n) (h : 300 ≤ δ * n) :
    mass (draw δ) (miss p δ n S) ≤ n / margin δ n ^ 2 := by
  have hm : 0 < margin δ n := by unfold margin; linarith
  exact (occupancy (label_total δ) (label_nn hl.le hu) p S hm).trans_eq (by rw [hs])

lemma quotas_hold {δ : ℝ} (hl : 0 < δ) {n : ℕ} (h : 300 ≤ δ * n) (K : ℕ)
    (f : α → β) (e b : β) (hs : (groupSet f b).card = n) {ω : α → Fin 3}
    (hL : ¬miss (fun i ↦ i = 2) δ n (groupSet f b) ω)
    (hP : ¬miss (fun i ↦ i ≠ 0) δ n (groupSet f b) ω) :
    (fibre f (required ω) b).card ≤ quota e b (allocation δ n) ∧
    quota e b (allocation δ n) + maxDeletions δ n K * (K + 1) ≤ (fibre f (possible ω) b).card := by
  unfold miss at hL hP
  rw [hs, required_rate] at hL
  rw [hs, label_rate] at hP
  obtain ⟨_, hL'⟩ := abs_lt.mp (lt_of_not_ge hL)
  obtain ⟨hP', _⟩ := abs_lt.mp (lt_of_not_ge hP)
  obtain ⟨_, ha, hb⟩ := allocation_bounds h
  have hc := deletion_allowance δ n K hl.le
  unfold margin at hL' hP' hc
  rw [fibre_eq_inter, fibre_eq_inter, required, possible]
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    unfold quota
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (allocation δ n)]
  · apply Nat.cast_le (α := ℝ) |>.mp
    unfold quota
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (allocation δ n)]

end AuxiliaryPrimes
