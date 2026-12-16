module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- Local prime-power sets and the linear centering constants.
The finite cutoff can contain any extra terms above the arguments in use. -/
structure PrimeData (Γ : Type*) [AddCommGroup Γ] where
  P : Finset ℕ
  localSet : ℕ → Finset Γ
  center : AddChar Γ ℂ → ℂ
  positive : ∀ n ∈ P, 0 < n
  nonempty : ∀ n ∈ P, (localSet n).Nonempty

variable (D : PrimeData Γ)

def Λ (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

def psi (x : ℝ) := ∑ n ∈ D.P, if (n : ℝ) ≤ x then Λ n else 0

def A (χ : AddChar Γ ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ D.localSet n, χ k) / (D.localSet n).card

open Classical in
def G (χ : AddChar Γ ℂ) (y : ℝ) : ℂ :=
  (∑ n ∈ D.P, A D χ n * ((Λ n * max (y / n - 1) 0 : ℝ) : ℂ)) +
  (y : ℂ) * D.center χ - if χ = 0 then ((y * Real.log y : ℝ) : ℂ) else 0

/-- The real part of F times the centered average. -/
def J (g : Γ) (a w : ℝ) : ℝ :=
  (∑ χ : AddChar Γ ℂ, χ (-g) * ((w : ℂ) * G D χ (a/w))).re

def K (n : ℕ) (g : Γ) : ℝ :=
  if g ∈ D.localSet n then (Fintype.card Γ : ℝ) / (D.localSet n).card else 0

def mass (x : ℝ) (g : Γ) : ℝ :=
  ∑ n ∈ D.P, (if (n : ℝ) ≤ x then Λ n else 0) * K D n g

theorem local_kernel (n : ℕ) (g : Γ) :
    ∑ χ : AddChar Γ ℂ, χ (-g) * A D χ n = (K D n g : ℂ) := by
  unfold A
  simp only [← mul_div_assoc,mul_sum,← AddChar.map_add_eq_mul,← sum_div]
  rw [sum_comm]
  simp only [AddChar.sum_apply_eq_ite,neg_add_eq_zero]
  unfold K
  by_cases h : g ∈ D.localSet n <;> simp [h]

theorem K_nonneg (n : ℕ) (g : Γ) : 0 ≤ K D n g := by
  unfold K; split <;> positivity

theorem total_K {n : ℕ} (hn : n ∈ D.P) : ∑ g, K D n g = Fintype.card Γ := by
  have h : ((D.localSet n).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (D.nonempty n hn)).ne'
  simp only [K,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp

omit [Fintype Γ] [DecidableEq Γ] in
theorem psi_nonneg (x : ℝ) : 0 ≤ psi D x := by
  apply sum_nonneg
  intro n _
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem mass_nonneg (x : ℝ) (g : Γ) : 0 ≤ mass D x g := by
  apply sum_nonneg
  intro n _
  exact mul_nonneg (ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl) (K_nonneg D n g)

theorem total_mass (x : ℝ) : ∑ g, mass D x g = psi D x * Fintype.card Γ := by
  unfold mass psi
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum,total_K D hn]

end ThreeSimplifications
