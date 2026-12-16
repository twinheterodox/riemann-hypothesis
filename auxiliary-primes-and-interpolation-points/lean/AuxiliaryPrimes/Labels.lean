module

public import AuxiliaryPrimes.Occupancy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

/-- The three labels correspond to absent, optional and compulsory sites. -/
def label (δ : ℝ) (i : Fin 3) : ℝ := if i = 0 then 1 - δ else if i = 1 then 3 * δ / 10 else 7 * δ / 10

lemma label_total (δ : ℝ) : ∑ i, label δ i = 1 := by
  norm_num [Fin.sum_univ_succ, label]
  ring

lemma label_nn {δ : ℝ} (hl : 0 ≤ δ) (hu : δ ≤ 1) (i : Fin 3) : 0 ≤ label δ i := by
  unfold label
  split_ifs <;> linarith

lemma label_rate (δ : ℝ) : mass (label δ) (fun i ↦ i ≠ 0) = δ := by
  norm_num [mass, Fin.sum_univ_succ, label]
  ring

lemma required_rate (δ : ℝ) : mass (label δ) (fun i ↦ i = 2) = 7 * δ / 10 := by
  norm_num [mass, Fin.sum_univ_succ, label]

lemma label_exact (δ : ℝ) (j : Fin 3) : mass (label δ) (fun i ↦ i = j) = label δ j := by
  classical
  unfold mass
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp
  · intro i _ h; simp [h]

variable {α : Type*} [Fintype α] [DecidableEq α]

def draw (δ : ℝ) (ω : α → Fin 3) := productLaw (label δ) ω

lemma draw_total (δ : ℝ) : ∑ ω : α → Fin 3, draw δ ω = 1 := productLaw_total (label_total δ)

omit [DecidableEq α] in
lemma draw_nn {δ : ℝ} (hl : 0 ≤ δ) (hu : δ ≤ 1) (ω : α → Fin 3) : 0 ≤ draw δ ω :=
  prod_nonneg fun _ _ ↦ label_nn hl hu _

def possible (ω : α → Fin 3) := selected (fun j ↦ j ≠ 0) ω
def required (ω : α → Fin 3) := selected (fun j ↦ j = 2) ω

omit [DecidableEq α] in
lemma required_subset (ω : α → Fin 3) : required ω ⊆ possible ω := by
  intro i hi
  have h : ω i = 2 := (mem_selected (p := fun j : Fin 3 ↦ j = 2) (ω := ω) (i := i)).mp hi
  exact mem_selected.mpr (show ω i ≠ 0 by rw [h]; decide)

lemma draw_dominated (δ : ℝ) : Dominated (draw δ) (possible (α := α)) δ := by
  intro S
  have he : (fun ω : α → Fin 3 ↦ S ⊆ possible ω) = (fun ω ↦ ∀ i ∈ S, ω i ≠ 0) := by
    funext ω
    exact propext (forall_congr' fun i ↦ forall_congr' fun _ ↦ mem_selected)
  unfold draw
  rw [he, mass_sites (label_total δ) S (fun _ j ↦ j ≠ 0)]
  simp [label_rate]

lemma small_empty {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100) :
    (1 : ℝ) / 3 ≤ (1 - δ) ^ ⌈δ⁻¹⌉₊ := by
  have hd : 0 < 1 - δ := by linarith
  have hle : (⌈δ⁻¹⌉₊ : ℝ) * δ ≤ 1 + δ := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_pos.mpr hl).le).le hl.le
    rw [add_mul, inv_mul_cancel₀ hl.ne', one_mul] at h
    exact h
  have hb : -(1 + 1 / 20 : ℝ) ≤ (⌈δ⁻¹⌉₊ : ℝ) * log (1 - δ) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hd)
    rw [log_inv] at h
    have hh : -(δ / (1 - δ)) ≤ log (1 - δ) := by
      rw [show δ / (1 - δ) = (1 - δ)⁻¹ - 1 by field_simp; ring]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, div_le_iff₀ hd]
    linarith
  have ha : exp (1 + 1 / 20) ≤ 3 := by
    rw [exp_add]
    have hx := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (1 / 20)) (exp_pos (1 / 20)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hx
    nlinarith [exp_one_lt_d9, exp_pos (1 / 20)]
  rw [← log_pow, ← exp_le_exp] at hb
  rw [exp_log (by positivity), exp_neg] at hb
  exact (one_div_le_one_div_of_le (exp_pos _) ha |>.trans (by simpa only [one_div] using hb))

lemma parity_count {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100) :
    (1 : ℝ) / 9 ≤ ↑(⌈δ⁻¹⌉₊ / 2 : ℕ) * (7 * δ / 10) * (1 / 3) := by
  have hh : (⌈δ⁻¹⌉₊ : ℝ) ≤ 2 * ↑(⌈δ⁻¹⌉₊ / 2 : ℕ) + 1 := by
    exact_mod_cast (show ⌈δ⁻¹⌉₊ ≤ 2 * (⌈δ⁻¹⌉₊ / 2) + 1 by omega)
  have ha := mul_le_mul_of_nonneg_right ((Nat.le_ceil δ⁻¹).trans hh) hl.le
  rw [inv_mul_cancel₀ hl.ne'] at ha
  linarith

end AuxiliaryPrimes
