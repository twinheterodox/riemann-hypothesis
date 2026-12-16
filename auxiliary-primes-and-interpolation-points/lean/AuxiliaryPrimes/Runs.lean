module

public import AuxiliaryPrimes.Cells

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

def score (P : Prop) := 1 - flag P / 2

lemma score_nonneg (P : Prop) : 0 ≤ score P := by unfold score; linarith [flag_le P]

variable {Ω ι α : Type*} [Fintype Ω] {μ : Ω → ℝ}
lemma mean_score (hm : ∑ ω, μ ω = 1) (p : Ω → Prop) :
    mean μ (fun ω ↦ score (p ω)) = 1 - mass μ p / 2 := by
  rw [mass_flag]
  simp only [mean, score, mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, hm, ← sum_div]

open Classical in
def hits (I : Finset ι) (p : ι → Ω → Prop) (ω : Ω) : Finset ι := I.filter fun i ↦ p i ω

omit [Fintype Ω] in
lemma score_prod (I : Finset ι) (p : ι → Ω → Prop) (ω : Ω) :
    ∏ i ∈ I, score (p i ω) = (1 / 2 : ℝ) ^ (hits I p ω).card := by
  classical
  rw [← prod_const, hits, prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : p i ω <;> norm_num [score, h]

lemma low_count (hn : ∀ ω, 0 ≤ μ ω) (I : Finset ι) (p : ι → Ω → Prop) (J : ℕ) :
    mass μ (fun ω ↦ (hits I p ω).card ≤ J) ≤
      2 ^ J * mean μ (fun ω ↦ ∏ i ∈ I, score (p i ω)) := by
  rw [mass_flag, mean, mean, mul_sum]
  refine sum_le_sum fun ω _ ↦ ?_
  rw [score_prod, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hn ω)
  change flag ((hits I p ω).card ≤ J) ≤ _
  by_cases h : (hits I p ω).card ≤ J
  · rw [flag_true h, one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) h
  rw [flag_false h]
  positivity

variable [Fintype α] [DecidableEq α]

lemma run_bound {δ b : ℝ} (hl : 0 ≤ δ) (hu : δ ≤ 1) (I : Finset ι)
    (S : ι → Finset α) (p : ι → (α → Fin 3) → Prop) (J : ℕ)
    (hd : (I : Set ι).PairwiseDisjoint S) (hf : ∀ i ∈ I, DependsOn (p i) (S i))
    (hb : ∀ i ∈ I, b ≤ mass (draw δ) (p i)) :
    mass (draw δ) (fun ω ↦ (hits I p ω).card ≤ J) ≤
      2 ^ J * exp (I.card * (-(b / 2))) := by
  have h := low_count (draw_nn hl hu) I p J
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold draw
  rw [independent_product (label_total δ) I S (fun i ω ↦ score (p i ω)) hd
    (fun i hi _ _ he ↦ congrArg score (hf i hi he)), exp_nat_mul, ← prod_const]
  refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun ω _ ↦
    mul_nonneg (draw_nn hl hu ω) (score_nonneg _)) fun i hi ↦ ?_
  rw [mean_score (productLaw_total (α := α) (label_total δ))]
  apply le_trans _ (one_sub_le_exp_neg _)
  have hbi := hb i hi
  unfold draw at hbi
  linarith

end AuxiliaryPrimes
