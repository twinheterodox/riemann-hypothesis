module

public import AuxiliaryPrimes.Moment
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

/-- A finite list of distinct odd prime moduli, indexed without repetition. -/
structure Moduli (α : Type*) where
  p : α → ℕ
  prime : ∀ i, (p i).Prime
  odd : ∀ i, p i ≠ 2
  inj : Function.Injective p

variable {α : Type*} (D : Moduli α)

instance (i : α) : Fact (D.p i).Prime := ⟨D.prime i⟩

def symbol (i : α) (t : ℕ) : ℝ := legendreSym (D.p i) (t : ℤ)

theorem symbol_abs (i : α) (t : ℕ) : |symbol D i t| ≤ 1 := by
  unfold symbol
  by_cases h : ((t : ℤ) : ZMod (D.p i)) = 0
  · rw [(legendreSym.eq_zero_iff _ _).mpr h];norm_num
  rcases legendreSym.eq_one_or_neg_one (D.p i) h with hh|hh <;> rw [hh] <;> norm_num

theorem one_sign (i : α) (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ t : ℕ, t.Coprime (D.p i) ∧ symbol D i t = s := by
  rcases sq_eq_one_iff.mp hs with h|h
  · exact ⟨1,Nat.coprime_one_left _,by simp [symbol,h]⟩
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F := ZMod (D.p i))
    (by rw [ZMod.ringChar_zmod_n];exact D.odd i)
  have hne : z ≠ 0 := by
    intro he
    rw [he,quadraticChar_zero] at hz
    norm_num at hz
  refine ⟨z.val,(ZMod.isUnit_iff_coprime _ _).mp ?_,?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hne
  · simp [symbol,legendreSym,h,hz]

theorem all_signs [Finite α] (σ : α → ℝ) (hs : ∀ i, σ i ^ 2 = 1) :
    ∃ a : ℕ, ∀ i, a.Coprime (D.p i) ∧ symbol D i a = σ i := by
  let := Fintype.ofFinite α
  choose t ht hu using fun i ↦ one_sign D i (σ i) (hs i)
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset t D.p univ (fun i _ ↦ (D.prime i).ne_zero)
    (fun i _ j _ hij ↦ (Nat.coprime_primes (D.prime i) (D.prime j)).mpr (D.inj.ne hij))
  refine ⟨a,fun i ↦ ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha i (mem_univ i))
  constructor
  · rw [← ZMod.isUnit_iff_coprime,h,ZMod.isUnit_iff_coprime]; exact ht i
  · rw [← hu i]
    simp [symbol,legendreSym,h]

end AuxiliaryPrimes
