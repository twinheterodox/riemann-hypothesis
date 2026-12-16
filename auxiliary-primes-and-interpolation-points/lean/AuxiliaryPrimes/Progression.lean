module

public import AuxiliaryPrimes.Selection
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real


lemma collective {s : Finset ℕ} {N : ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ∣ N) : (∏ p ∈ s, p) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hn ih =>
    rw [prod_insert hn]
    have hs : ∀ p ∈ s, p.Prime := fun p h ↦ hp p (mem_insert_of_mem h)
    have hq := hp q (mem_insert_self q s)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hd q (mem_insert_self q s))
      (ih hs (fun p h ↦ hd p (mem_insert_of_mem h)))
    exact Nat.coprime_prod_right_iff.mpr fun p h ↦
      (Nat.coprime_primes hq (hs p h)).mpr (by rintro rfl; contradiction)

lemma full_progression {q d : ℕ} {z : ℝ} (hz : 0 ≤ z) (hq : q.Prime)
    (hl : z / 2 < log q) (hd : q ∣ d + 1)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ z → p ∣ d + 1) :
    q * (∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p ↦ 3 ≤ p ∧ p.Prime), p) ∣ d + 1 := by
  have lt : z < (q : ℝ) := by
    apply lt_trans _ ((Real.lt_log_iff_exp_lt (by exact_mod_cast hq.pos : (0 : ℝ) < q)).mp hl)
    nlinarith [quadratic_le_exp_of_nonneg (div_nonneg hz (by norm_num : (0 : ℝ) ≤ 2)), sq_nonneg (z - 2)]
  let s := (range (⌊z⌋₊ + 1)).filter (fun p ↦ 3 ≤ p ∧ p.Prime)
  have facts (p : ℕ) (h : p ∈ s) : (p : ℝ) ≤ z ∧ 3 ≤ p ∧ p.Prime := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp ha))) (Nat.floor_le hz),hb⟩
  have hn : q ∉ s := fun h ↦ lt.not_ge (facts q h).1
  rw [← prod_insert (f := fun i : ℕ ↦ i) hn]
  apply collective
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact hq
    · exact (facts p h).2.2
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact hd
    · obtain ⟨ha,hb,hc⟩ := facts p h
      exact hs p hc (by omega) ha

lemma prime_window {p : ℕ} {z : ℝ} (hp : p.Prime)
    (hl : z / 2 < log p) (hu : log p ≤ z) : √(exp z) < p ∧ (p : ℝ) ≤ exp z := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← Real.exp_half]
  exact ⟨(Real.lt_log_iff_exp_lt h).mp hl, (Real.log_le_iff_le_exp h).mp hu⟩

end AuxiliaryPrimes
