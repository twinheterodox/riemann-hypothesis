module

public import ThreeSimplifications.Extensions
public import ThreeSimplifications.Shares

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

def idealMass (q : Q) : ℝ :=
  (3 + if q = 0 then 1 else 0) / (3 * Fintype.card Q + 1)

def fourierMass (p : Q → ℝ) (ω : AddChar Q ℂ) : ℂ :=
  ∑ q, (p q : ℂ) * ω q

open Classical in
def idealWeight (ω : AddChar Q ℂ) : ℝ :=
  if ω = 0 then 1 else 1 / (3 * Fintype.card Q + 1)

theorem ideal_transform (ω : AddChar Q ℂ) :
    fourierMass idealMass ω = (idealWeight ω : ℂ) := by
  classical
  have hd : (3 * (Fintype.card Q : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (3 * Fintype.card Q + 1 : ℕ) ≠ 0 by omega)
  unfold fourierMass idealWeight idealMass
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul, ← sum_div,
    sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, AddChar.map_zero_eq_one,
    AddChar.sum_eq_ite]
  split <;> simp [hd]

theorem ideal_upper {p : Q → ℝ} {ρ : ℝ}
    (h : ∀ q, |p q - idealMass q| ≤ ρ) (q : Q) :
    p q ≤ 4 / (3 * Fintype.card Q + 1) + ρ := by
  have h₁ : p q ≤ idealMass q + ρ := by linarith [(abs_le.mp (h q)).2]
  apply h₁.trans
  apply add_le_add_left
  unfold idealMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> norm_num

omit [DecidableEq Q] in
theorem fourier_error (p r : Q → ℝ) (ω : AddChar Q ℂ) :
    ‖fourierMass p ω - fourierMass r ω‖ ≤ ∑ q, |p q - r q| := by
  rw [fourierMass, fourierMass, ← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro q _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, AddChar.norm_apply, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

variable {I : Type*} (T : Finset I) (q : I → Q) (v : I → ℝ)

def assigned (a : Q) : ℝ := ∑ i ∈ T with q i = a, v i / ∑ j ∈ T, v j

def fractions (a : Q) : ℝ := ∑ _i ∈ T with q _i = a, (1 : ℝ) / T.card

omit [AddCommGroup Q] in
theorem grouping_error (ht : T.Nonempty) {x b : ℝ} (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1) :
    ∑ a, |assigned T q v a - fractions T q a| ≤ 1 / (x - 1) := by
  let W := ∑ i ∈ T, v i
  have hW : 0 < W := sum_pos (fun i hi ↦ (bounds hx hb (ho i hi)).1) ht
  have he : 0 < x - 1 := by linarith
  have hn : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  let f := fun i ↦ |v i - W / T.card|
  calc
    _ ≤ ∑ a, ∑ i ∈ T with q i = a, f i / W := by
      apply sum_le_sum
      intro a _
      rw [assigned, fractions, ← sum_sub_distrib]
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro i _
      have heq : v i / W - 1 / T.card = (v i - W / T.card) / W := by field_simp
      change |v i / W - 1 / T.card| ≤ _
      rw [heq, abs_div, abs_of_pos hW]
    _ ≤ _ := by
      rw [sum_fiberwise T q, ← sum_div, div_le_div_iff₀ hW he, one_mul]
      exact deviations ht hx hb ho

theorem assigned_error (ht : T.Nonempty) {x b ρ : ℝ} (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1)
    (hp : ∀ a, |fractions T q a - idealMass a| ≤ ρ) :
    ∑ a, |assigned T q v a - idealMass a| ≤ Fintype.card Q * ρ + 1 / (x - 1) := by
  have h := grouping_error T q v ht hx hb ho
  calc
    _ ≤ ∑ a, (ρ + |assigned T q v a - fractions T q a|) := by
      apply sum_le_sum
      intro a _
      exact (abs_sub_le _ (fractions T q a) _).trans
        ((add_le_add le_rfl (hp a)).trans (add_comm _ _).le)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      exact add_le_add le_rfl h

end ThreeSimplifications
