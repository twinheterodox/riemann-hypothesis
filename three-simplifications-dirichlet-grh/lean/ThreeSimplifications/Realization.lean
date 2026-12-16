module

public import ThreeSimplifications.Cosets

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open DirichletCharacter Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ) (j : ι)

def fixedCenter (i : ι) : ℂ :=
  if i = j then 1 + (Real.eulerMascheroniConstant : ℂ) else logDeriv (LFunction (χ i)) 1

theorem fixed_center_sum (hw : w j = 1) :
    ∑ i, (w i : ℂ) * fixedCenter d χ j i = familyCenter d χ w j := by
  rw [← add_sum_erase _ _ (mem_univ j), hw]
  simp only [fixedCenter, ite_true, Complex.ofReal_one, one_mul, familyCenter, add_assoc]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (D : PrimeData Γ) (ψ : ι ↪ AddChar Γ ℂ)

/-- The identification requires the actual local inertia and Frobenius data
for each primitive character, its standard centering, and the principal index. -/
def Realizes (x : ℝ) : Prop :=
  ψ j = 0 ∧ ∀ i, D.center (ψ i) = fixedCenter d χ j i ∧ Represents D (ψ i) x (χ i)

theorem realized_sum (hw : w j = 1) {x : ℝ} (h : Realizes d χ j D ψ x) :
    (∑ i, (w i : ℂ) * G D (ψ i) x) = centeredSum d χ w (familyCenter d χ w j) x := by
  classical
  have hi (i : ι) : G D (ψ i) x = primeSum (χ i) x + (x : ℂ) * fixedCenter d χ j i -
      if i = j then ((x * Real.log x : ℝ) : ℂ) else (0 : ℂ) := by
    have he : ψ i = 0 ↔ i = j := by rw [← h.1, ψ.injective.eq_iff]
    rw [G, (h.2 i).1, host_prime_sum D _ (χ i) (h.2 i).2, if_congr he rfl rfl]
  simp only [hi, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true, hw, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  have hs : (∑ i, (w i : ℂ) * ((x : ℂ) * fixedCenter d χ j i)) =
      (x : ℂ) * familyCenter d χ w j := by
    rw [← fixed_center_sum d χ w j hw, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [hs, centeredSum]
  ring

theorem realized_real_sum (hw : w j = 1) {x : ℝ} (h : Realizes d χ j D ψ x)
    (κ : AddChar Γ ℂ → ℝ) (hk : ∀ i, κ (ψ i) = w i) :
    realFamilySum d χ w j x = ∑ ξ ∈ univ.map ψ, κ ξ * (G D ξ x).re := by
  rw [realFamilySum, ← realized_sum d χ w j D ψ hw h, Complex.re_sum, sum_map]
  exact sum_congr rfl fun i _ ↦ by rw [hk, Complex.re_ofReal_mul]

theorem realized_uniform_bound {x : ℝ} (hx : 1 ≤ x) (h : Realizes d χ j D ψ x)
    (B : Finset (AddChar Γ ℂ)) (hb : B ⊆ univ.map ψ) :
    ∑ ξ ∈ B, ‖G D ξ x‖ ≤
      (4 * Fintype.card ι + ∑ i, ‖fixedCenter d χ j i‖) * x * Real.sqrt x := by
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun ξ ↦ ‖G D ξ x‖) hb
    (fun _ _ _ ↦ norm_nonneg _)
  apply hle.trans
  have ht := retained_sum_bound D (univ.map ψ) hx
  rw [card_map, card_univ] at ht
  simpa only [sum_map, fun i ↦ (h.2 i).1] using ht

end ThreeSimplifications
