module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes

section
open Finset
variable {α : Type*} [DecidableEq α]

/-- Eligible obstructions contained in a short window. -/
def obstructions (S : Finset (Finset α)) (P : Finset α) (K : ℕ) :=
  S.biUnion fun W ↦ (P ∩ W).powersetCard (K + 1)

end

section
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

def fibre (f : α → β) (T : Finset α) (b : β) := T.filter fun a ↦ f a = b

def quota (e b : β) (a : ℕ) := if b = e then 4 * a else 3 * a

end

section
open Finset
variable {α : Type*} [DecidableEq α]

/-- Each tile in a run is a finite set of sites. The predicate on its trace
can encode the cell constraints and the parity relative to the chosen origin. -/
def Protected (L P : Finset α) (mark : Finset α → Finset α → Prop) (V : Finset α) :=
  P ∩ V = L ∩ V ∧ mark V (L ∩ V)

end

section
open Finset
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

theorem interpolation (f : α → β) (e : β) (a K N : ℕ)
    (S B : Finset (Finset α)) (run : ι → Finset (Finset α))
    (mark : ι → Finset α → Finset α → Prop) (L P : Finset α)
    (hl : L ⊆ P) (hlo : ∀ b, (fibre f L b).card ≤ quota e b a)
    (hhi : ∀ b, quota e b a + (obstructions S P K).card * (K + 1) ≤ (fibre f P b).card)
    (hbig : ∀ W ∈ B, (P ∩ W).card ≤ N)
    (hmarks : ∀ i, ∃ R ⊆ run i, (R : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ R, Protected L P (mark i) V) ∧ 2 * (K + 1) < R.card)
    (hlocal : ∀ F ⊆ obstructions S P K, (F : Set (Finset α)).PairwiseDisjoint id →
      ∀ i, (F.filter fun U ↦ ¬Disjoint U ((run i).biUnion id)).card ≤ 2) :
    ∃ T : Finset α, (∀ b, (fibre f T b).card = quota e b a) ∧
      T.card = (3 * Fintype.card β + 1) * a ∧
      (∀ W ∈ S, (T ∩ W).card ≤ K) ∧ (∀ W ∈ B, (T ∩ W).card ≤ N) ∧
      ∀ i, ∃ V ∈ run i, mark i V (T ∩ V) := by
  sorry

end

section
open Finset
variable {α ι : Type*} [DecidableEq α]
open scoped Classical

def candidates (S : Finset (Finset α)) (K : ℕ) :=
  S.biUnion fun W ↦ W.powersetCard (K + 1)

def inside (C : Finset (Finset α)) (P : Finset α) :=
  C.filter fun U ↦ U ⊆ P

def triples (S : Finset (Finset α)) (K : ℕ) (run : ι → Finset (Finset α)) :=
  (((candidates S K).powersetCard 3).filter fun F : Finset (Finset α) ↦
    (F : Set (Finset α)).PairwiseDisjoint id ∧
      ∃ i, ∀ U ∈ F, ¬Disjoint U ((run i).biUnion id)).image fun F ↦ F.biUnion id

end

section
open Finset
open scoped Classical
variable {α Ω : Type*} [DecidableEq α] [Fintype Ω]

def mass (μ : Ω → ℝ) (A : Ω → Prop) := ∑ ω, if A ω then μ ω else 0

/-- Only joint upper bounds on inclusion probabilities are needed to
control obstructions. They are equalities for independent sites of rate δ. -/
def Dominated (μ : Ω → ℝ) (P : Ω → Finset α) (δ : ℝ) :=
  ∀ U : Finset α, mass μ (fun ω ↦ U ⊆ P ω) ≤ δ ^ U.card

end

section
open Finset
open scoped Classical
variable {α β ι Ω : Type*} [DecidableEq α] [DecidableEq β] [Fintype β] [Fintype Ω]

/-- The reserves before deletion. The exceptional probability for this
predicate covers the coset margins and the occurrence of protected marks. -/
def Reserves (f : α → β) (e : β) (a K m : ℕ) (run : ι → Finset (Finset α))
    (mark : ι → Finset α → Finset α → Prop) (L P : Finset α) :=
  L ⊆ P ∧ (∀ b, (fibre f L b).card ≤ quota e b a) ∧
    (∀ b, quota e b a + m * (K+1) ≤ (fibre f P b).card) ∧
    (∀ i, ∃ R ⊆ run i, (R : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ R, Protected L P (mark i) V) ∧ 2 * (K + 1) < R.card)

theorem sampling (f : α → β) (e : β) (a K N m : ℕ)
    (S B : Finset (Finset α)) (run : ι → Finset (Finset α))
    (mark : ι → Finset α → Finset α → Prop) (L P : Ω → Finset α)
    (μ : Ω → ℝ) (δ : ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (hδ : Dominated μ P δ)
    (h : mass μ (fun ω ↦ ¬Reserves f e a K m run mark (L ω) (P ω)) +
      (candidates S K).card * δ^(K+1) / (m+1 : ℝ) +
      (candidates B N).card * δ^(N+1) +
      (triples S K run).card * δ^(3*(K+1)) < 1) :
    ∃ T : Finset α, (∀ b, (fibre f T b).card = quota e b a) ∧
      T.card = (3 * Fintype.card β + 1) * a ∧
      (∀ W ∈ S, (T ∩ W).card ≤ K) ∧ (∀ W ∈ B, (T ∩ W).card ≤ N) ∧
      ∀ i, ∃ V ∈ run i, mark i V (T ∩ V) := by
  sorry

end

section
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

end

section
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

theorem quadratic_moment (U k : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (b : α → ℂ) :
    ∑ t ∈ range U, ‖∑ i, b i * (symbol D i (t+1) : ℂ)‖ ^ (2*k) ≤
      U * (Nat.doubleFactorial (2*k-1) : ℝ) * (∑ i, ‖b i‖ ^ 2) ^ k +
      Z ^ (2*k) * (∑ i, ‖b i‖) ^ (2*k) := by
  sorry

end

section
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

def polynomial (b : α → ℂ) (t : ℕ) := ∑ i, b i * (symbol D i t : ℂ)

/-- A test consists of one choice of coefficients and a positive threshold. -/
structure Test (α : Type*) where
  b : α → ℂ
  H : ℝ
  hpos : 0 < H

def budget (U k : ℕ) (Z : ℝ) (A : Test α) :=
  (U * (Nat.doubleFactorial (2*k-1) : ℝ) * (∑ i, ‖A.b i‖ ^ 2) ^ k +
    Z ^ (2*k) * (∑ i, ‖A.b i‖) ^ (2*k)) / A.H ^ (2*k)

variable {ι : Type*}

def passes (I : Finset ι) (A : ι → Test α) (t : ℕ) :=
  ∀ i ∈ I, ‖polynomial D (A i).b t‖ ≤ (A i).H

end

section
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

def smooth (b : α → ℂ) (t : ℕ) (y : ℝ) :=
  polynomial D (fun i ↦ b i * ((min 1 (y/D.p i) : ℝ) : ℂ)) t

end

section
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

def grid (Y X : ℝ) : Finset ℝ :=
  insert Y (insert X ((univ.image fun i ↦ (D.p i : ℝ)).filter fun p ↦ Y ≤ p ∧ p ≤ X))

theorem all_heights (w : α → ℂ) (t : ℕ) (Y X s : ℝ) (hy : 0 ≤ Y)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : ∀ x ∈ grid D Y X, ‖smooth D w t x‖ ≤ x^s/4) :
    ∀ z ∈ Set.Icc Y X, ‖smooth D w t z‖ ≤ z^s/4 := by
  sorry

end

section
open Finset Real
open scoped Classical
variable {α : Type*} [Fintype α] (D : Moduli α)

def testAt (w : α → ℂ) (s y : ℝ) : Test α where
  b i := w i * ((min 1 (y/D.p i) : ℝ) : ℂ)
  H := max 1 (y^s/4)
  hpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem uniform_bound (U k : ℕ) (Z Y X c γ s : ℝ) (w : α → ℂ)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (hu : 1 ≤ (U:ℝ)) (hz : 0 < Z)
    (hy : 0 < Y) (hγ : γ ≤ 1/8) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : ∀ y ∈ grid D Y X, 1 ≤ y^s/4)
    (hb : ∀ y ∈ grid D Y X, (∑ i, ‖(testAt D w s y).b i‖) ≤ Z^2)
    (ht : ∀ y ∈ grid D Y X, 2*k*(∑ i, ‖(testAt D w s y).b i‖^2)/(y^s/4)^2 ≤ Y^(-c))
    (hl : 2*γ*log U ≤ c*k*log Y) (hr : 6*k*log Z ≤ 3/8*log U)
    (hi : ((grid D Y X).card : ℝ) ≤ (U:ℝ)^γ) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 2*(U:ℝ)^(1-γ) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ U → t ∉ E →
        ∀ y ∈ Set.Icc Y X, ‖smooth D w t y‖ ≤ y^s/4 := by
  sorry

end

section
open Finset

/-- The progression and size constraints for the first prime. -/
def First (M U q : ℕ) :=
  q.Prime ∧ U < q^2 ∧ q ≤ U ∧ q.Coprime M ∧ q % 8 = 3

/-- The product includes the odd primes up to z. The extra condition is
divisibility of d + 1 by the full modulus including q. -/
def Second (M U q z d : ℕ) :=
  d.Prime ∧ U < d^2 ∧ d ≤ U ∧ d.Coprime M ∧ d % 16 = 7 ∧
    q * (∏ p ∈ (range (z+1)).filter (fun p ↦ 3 ≤ p ∧ p.Prime), p) ∣ d + 1

variable {α ι : Type*} [Fintype α]

theorem two_primes (D : Moduli α) (M z U V k l : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z)
    (Q E : Finset ℕ) (R F : ℕ → Finset ℕ)
    (I J : Finset ι) (A : ι → Test α) (B : ℕ → ι → Test α)
    (hq : ∀ q ∈ Q, First M U q)
    (hb : (E.card : ℝ) + (∑ i ∈ I, budget U k Z (A i)) < Q.card)
    (hd : ∀ q ∈ Q, ∀ d ∈ R q, Second M V q z d)
    (hc : ∀ q ∈ Q, q ∉ E → passes D I A q →
      ((F q).card : ℝ) + (∑ i ∈ J, budget V l Z (B q i)) < (R q).card) :
    ∃ q d, First M U q ∧ Second M V q z d ∧
      q ∈ Q ∧ d ∈ R q ∧ q ∉ E ∧ d ∉ F q ∧ passes D I A q ∧ passes D J (B q) d := by
  sorry

theorem transfer (P : Finset ℕ) (a : ℕ → ℂ) (y r : ℝ) (L : ℂ)
    (h : ‖∑ n ∈ P, a n * ((min 1 (y/n) : ℝ) : ℂ)‖ ≤ r/2)
    (ht : ‖(y:ℂ) * (-L - ∑ n ∈ P, a n / n)‖ ≤ r/2) :
    let G := (∑ n ∈ P, a n * ((max (y/n-1) 0 : ℝ) : ℂ)) + (y:ℂ)*L
    G = -(∑ n ∈ P, a n * ((min 1 (y/n) : ℝ) : ℂ)) -
      (y:ℂ)*(-L - ∑ n ∈ P, a n / n) ∧ ‖G‖ ≤ r := by
  sorry

end

end AuxiliaryPrimes
