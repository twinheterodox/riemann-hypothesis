module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ThreeSimplifications

/- Slopes -/
section
open Finset MeasureTheory

variable {I J : Type*} [Fintype I] [Fintype J] {H U s d η e : ℝ}

def below (p a : I → ℝ) (s t : ℝ) := ∑ i, if a i < s-t then p i else 0

def loss (U H : ℝ) := U*H/(U+H)

theorem shortfall (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : ∀ i, a i ≤ s + U) (hs : s ≤ ∑ i, p i * a i) :
    (∫ t in (0:ℝ)..H, below p a s t) ≤ loss U H := by
  sorry

theorem integrated_rank (p a : I → ℝ) (q l : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hq : ∀ j, 0 ≤ q j) (hq' : ∑ j, q j = 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : ∀ i, a i ≤ s + U) (hs : s ≤ ∑ i, p i * a i)
    (hl : ∀ j, s - H ≤ l j) (hd : d < 1)
    (hr : ∀ t ∈ Set.Icc 0 H, (1 - d) * below q l s t ≤ η + 4 * Real.sqrt e + 4 * below p a s t) :
    s - (∑ j, q j * l j) ≤ ((η + 4 * Real.sqrt e) * H + 4 * loss U H) / (1 - d) := by
  sorry

end

/- Sharp -/
section
theorem sharp (s U H : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ p a : Bool → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, a i ≤ s+U) ∧
      (∑ i, p i*a i = s) ∧ (∫ t in (0:ℝ)..H, below p a s t) = loss U H := by
  sorry

end

/- Allowance -/
section
theorem loss_allowance {U H V B b d D : ℝ} (hu : 0 ≤ U) (hh : 0 ≤ H)
    (hv : U ≤ V) (hb : H ≤ B) (hp : 0 < b) (hd : d ≤ D) (hd' : D < 1) :
    4 * loss U H / (1 - d) ≤ 4 * V / (1 - D) ∧
    4 * loss U H / (1 - d) ≤ 4 * (V + b) * Real.log (1 + B / b) / (1 - D) := by
  sorry

end

/- Primes -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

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

def J (g : Γ) (a w : ℝ) : ℝ :=
  (∑ χ : AddChar Γ ℂ, χ (-g) * ((w : ℂ) * G D χ (a/w))).re

def K (n : ℕ) (g : Γ) : ℝ :=
  if g ∈ D.localSet n then (Fintype.card Γ : ℝ) / (D.localSet n).card else 0

theorem local_kernel (n : ℕ) (g : Γ) :
    ∑ χ : AddChar Γ ℂ, χ (-g) * A D χ n = (K D n g : ℂ) := by
  sorry

end

/- Ramp -/
section
open MeasureTheory Set

def ramp (n : ℕ) (x : ℝ) : ℂ := ↑(max (x / n - 1) 0 : ℝ)

end

/- Twist -/
section
open MeasureTheory Set DirichletCharacter

def smoothedSum (f : ℕ → ℂ) (x : ℝ) : ℂ := ∑' n, f n * ramp n x

variable {q : ℕ} [NeZero q]

def twistedMangoldt (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * ↑(ArithmeticFunction.vonMangoldt n)

def primeSum (χ : DirichletCharacter ℂ q) := smoothedSum (twistedMangoldt χ)

end

/- Translate -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

open Classical in
def thick (ι : Γ) (S : Finset Γ) (t u : Γ) : Finset Γ :=
  S.image fun s ↦ ι+u+s-t

variable (H : AddSubgroup Γ) (ι : Γ) {S T : Finset Γ}

open Classical in
def Spread (H : AddSubgroup Γ) (T : Finset Γ) (p : ℝ) : Prop :=
  ∀ q, ((T.filter fun t ↦ t-q ∈ H).card : ℝ) ≤ T.card * p

open Classical in
def fixed (H : AddSubgroup Γ) (χ : AddChar Γ ℂ) := χ.compAddMonoidHom H.subtype = 0

end

/- Cosets -/
section
open DirichletCharacter Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (D : PrimeData Γ) (ψ : AddChar Γ ℂ)

open Classical in
def localValue (ψ : AddChar Γ ℂ) (I : AddSubgroup Γ) (a : Γ) : ℂ :=
  if fixed I ψ then ψ a else 0

open Classical in
theorem coset_mean {n : ℕ} (I : AddSubgroup Γ) (a : Γ)
    (h : D.localSet n = univ.image (fun u : I ↦ a + u.val)) :
    A D ψ n = localValue ψ I a := by
  sorry

open Classical in
def Represents (x : ℝ) {q : ℕ} (ξ : DirichletCharacter ℂ q) : Prop :=
  ∀ n : ℕ, Λ n ≠ 0 → (n : ℝ) < x →
    n ∈ D.P ∧ ∃ (I : AddSubgroup Γ) (a : Γ),
      D.localSet n = univ.image (fun u : I ↦ a + u.val) ∧ localValue ψ I a = ξ n

theorem host_prime_sum {x : ℝ} {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (h : Represents D ψ x ξ) :
    (∑ n ∈ D.P, A D ψ n * ((Λ n * max (x / n - 1) 0 : ℝ) : ℂ)) = primeSum ξ x := by
  sorry

end

/- Fourier -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

variable (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) {S T : Finset Γ}

variable (v : Γ → ℝ) (x : ℝ)

open Classical in
def share (T : Finset Γ) (v : Γ → ℝ) (χ : AddChar Γ ℂ) :=
  (∑ t ∈ T, χ t * (v t : ℂ)) / ((∑ t ∈ T, v t : ℝ) : ℂ)

open Classical in
def average (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) (T : Finset Γ) (v : Γ → ℝ) (x : ℝ) :=
  (∑ χ : AddChar Γ ℂ, if fixed H χ then χ ι * share T v χ * G D χ x else 0).re

end

/- Stages -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

open Classical in
structure Inputs (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) (T S R : Finset Γ)
    (m : ℕ) (v : Γ → ℝ) (w : Γ → H → ℕ → Γ → ℝ) (x b h θ p E : ℝ) : Prop where
  hx : 3 ≤ x
  hb : 0 < b
  hh : 0 ≤ h
  ht : T.Nonempty
  hs : S.Nonempty
  hm : 0 < m
  hi : ι+ι = 0
  sub : ∀ s ∈ S, s ∈ H
  half : Fintype.card Γ = 2 * R.card
  spread : Spread H T p
  order : ∀ t ∈ T, |x * v t / b - x| ≤ 1
  inside : ∀ t ∈ T, ∀ u : H, thick ι S t u.val ⊆ R
  weight : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, ∀ g ∈ R, 0 < w t u j g
  large : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, ∀ g ∈ thick ι S t u.val, b ≤ w t u j g ∧ w t u j g ≤ b+h
  small : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, ∀ g ∈ R \ thick ι S t u.val,
    ∀ χ, ‖G D χ (x*v t/w t u j g)‖ ≤ x*v t/w t u j g * θ
  input : (∑ t ∈ T, ∑ u : H, ∑ j ∈ range m, ∑ g ∈ R, J D g (x*v t) (w t u j g)) ≤
    E * R.card * Fintype.card H

variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}

variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

end

/- Shares -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]

variable {T : Finset Γ} {v : Γ → ℝ} {x b : ℝ}

def uniformShare (T : Finset Γ) (χ : AddChar Γ ℂ) : ℂ := (∑ t ∈ T, χ t) / T.card

end

/- Average -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}

variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

open Classical in
theorem common_scale (z : Inputs D H ι T S R m v w x b h θ p E) :
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2 * (S.card:ℝ) / R.card
    let o := (R.card:ℝ) / (2 * Fintype.card H)
    average D H ι T v x ≤
      2 * E / (T.card * m * V * δ) + 4 * o * p * (h + b / x) * psi D x / V + x * Real.log (1 + 1 / x) +
        4 * ((R.card:ℝ) - S.card) * x * θ / δ := by
  sorry

end

/- Extensions -/
section
open Finset

variable {S Q : Type*} [AddCommGroup S] [AddCommGroup Q]

def restriction (ξ : AddChar (S × Q) ℂ) := ξ.compAddMonoidHom (AddMonoidHom.inr S Q)

variable [Fintype S] [Fintype Q]

open Classical in
def extensions (S : Type*) [AddCommGroup S] [Fintype S] (ω : AddChar Q ℂ) :=
  univ.filter (fun ξ : AddChar (S × Q) ℂ ↦ restriction ξ = ω)

theorem extension_count (ω : AddChar Q ℂ) : (extensions S ω).card = Fintype.card S := by
  sorry

open Classical in
theorem discarded_counts (hS : Fintype.card S = 4)
    (A : Finset (AddChar (S × Q) ℂ)) (hA : A.card = Fintype.card Q)
    (h₀ : 0 ∈ A) (he : ∀ ξ ∈ A, restriction ξ = 0 → ξ = 0) :
    let Z := univ \ A
    let U := Z ∩ extensions S (0 : AddChar Q ℂ)
    U.card = 3 ∧ (Z \ U).card = 3 * (Fintype.card Q - 1) := by
  sorry

end

/- CyclicWeights -/
section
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
  sorry

theorem ideal_upper {p : Q → ℝ} {ρ : ℝ}
    (h : ∀ q, |p q - idealMass q| ≤ ρ) (q : Q) :
    p q ≤ 4 / (3 * Fintype.card Q + 1) + ρ := by
  sorry

omit [DecidableEq Q] in
theorem fourier_error (p r : Q → ℝ) (ω : AddChar Q ℂ) :
    ‖fourierMass p ω - fourierMass r ω‖ ≤ ∑ q, |p q - r q| := by
  sorry

variable {I : Type*} (T : Finset I) (q : I → Q) (v : I → ℝ)

def assigned (a : Q) : ℝ := ∑ i ∈ T with q i = a, v i / ∑ j ∈ T, v j

def fractions (a : Q) : ℝ := ∑ _i ∈ T with q _i = a, (1 : ℝ) / T.card

theorem assigned_error (ht : T.Nonempty) {x b ρ : ℝ} (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1)
    (hp : ∀ a, |fractions T q a - idealMass a| ≤ ρ) :
    ∑ a, |assigned T q v a - idealMass a| ≤ Fintype.card Q * ρ + 1 / (x - 1) := by
  sorry

end

/- RetainedCosets -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}

variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

open Classical in
theorem retained_cosets (z : Inputs D H ι T S R m v w x b h θ p E)
    (A : Finset (AddChar Γ ℂ)) (q : Γ → Q) (ω : AddChar Γ ℂ → AddChar Q ℂ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hf : ∀ χ ∈ A, ∀ t ∈ T, χ t = ω χ (q t)) :
    let B := A.filter (fun χ ↦ ω χ ≠ 0)
    let κ := fun χ ↦ idealWeight (ω χ)
    let η := ∑ a, |assigned T q v a - idealMass a|
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2 * (S.card:ℝ) / R.card
    let o := (R.card:ℝ) / (2 * Fintype.card H)
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      2 * E / (T.card * m * V * δ) + 4 * o * p * (h + b / x) * psi D x / V + x * Real.log (1 + 1 / x) +
        4 * ((R.card:ℝ) - S.card) * x * θ / δ +
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
      η * ∑ χ ∈ B, ‖G D χ x‖ := by
  sorry

end

/- DiscardedExact -/
section
open Finset

variable {Γ Q : Type*} [AddCommGroup Γ] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  (T : Finset Γ) (q : Γ → Q) (v : Γ → ℝ)

theorem assigned_transform (ξ : AddChar Γ ℂ) (ω : AddChar Q ℂ)
    (h : ∀ t ∈ T, ξ t = ω (q t)) : fourierMass (assigned T q v) ω = share T v ξ := by
  sorry

variable {S : Type*} [AddCommGroup S] [Fintype S]

open Classical in
theorem discarded_exact (hS : Fintype.card S = 4)
    (A : Finset (AddChar (S × Q) ℂ)) (hA : A.card = Fintype.card Q)
    (h₀ : 0 ∈ A) (he : ∀ ξ ∈ A, restriction ξ = 0 → ξ = 0)
    {I : Type*} (U₀ : Finset I) (proj : I → Q) (w : I → ℝ)
    (ht : U₀.Nonempty) (hv : ∀ t ∈ U₀, 0 < w t)
    (G : AddChar (S × Q) ℂ → ℂ) (M : ℝ) (hm : ∀ ξ ∈ univ \ A, ‖G ξ‖ ≤ M) :
    let o := (Fintype.card Q : ℝ)
    let c := 1 / (3 * o + 1)
    let L := ∑ a, |assigned U₀ proj w a - idealMass a|
    (∑ ξ ∈ univ \ A, ‖fourierMass (assigned U₀ proj w) (restriction ξ)‖ * ‖G ξ‖) ≤
      (3 + 3 * (o - 1) * min 1 (c + L)) * M := by
  sorry

end

/- LimitCoefficient -/
section
open Filter Topology

theorem limiting_coefficient {I : Type*} {l : Filter I} {x ρ L : I → ℝ} {o : ℝ}
    (ho : 1 ≤ o) (hx : Tendsto x l atTop) (hr : Tendsto ρ l (𝓝 0))
    (h₀ : ∀ᶠ i in l, 0 ≤ L i)
    (hL : ∀ᶠ i in l, L i ≤ o * ρ i + 1 / (x i - 1)) :
    Tendsto (fun i ↦ 3 + 3 * (o - 1) * min 1 (1 / (3 * o + 1) + L i)) l
      (𝓝 (12 * o / (3 * o + 1))) ∧ 12 * o / (3 * o + 1) < 4 := by
  sorry

end

/- PrimeBound -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] (D : PrimeData Γ)

theorem psi_upper {x : ℝ} (hx : 0 ≤ x) : psi D x ≤ (Real.log 4 + 4) * x := by
  sorry

theorem smoothed_upper {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ D.P, Λ n * max (x / n - 1) 0 ≤ x * Real.log x := by
  sorry

end

/- CharacterBound -/
section
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (D : PrimeData Γ)

theorem character_log_bound (χ : AddChar Γ ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖G D χ x‖ ≤ x * (2 * Real.log x + ‖D.center χ‖) := by
  sorry

end

/- SizeBounds -/
section
theorem arithmetic_size {x ε C a m b k n N S E : ℝ}
    (hx : 1 ≤ x) (he : 0 < ε) (hb : 0 < b) (hn : 0 < n) (hN : 0 < N) (hs : 0 ≤ S)
    (ha : a ≤ 2 * x * b) (hr : n / N ≤ 2 * x ^ (ε / 8))
    (h₁ : x ^ (1 / 2 - ε) ≤ m) (h₂ : m ≤ x ^ (1 / 2 + ε / 2))
    (h₃ : x * m ≤ k) (h₄ : k ≤ n ^ 2 * x ^ (1 / 2 - ε)) (hS : S ≤ n)
    (hE : E / (N * m * b) / x ^ (C * ε) ≤
      a / (m * b) + a * m / (b * k) + 2 * n * m * x ^ ε / N +
        S * k * x ^ (2 * ε) / (N * n ^ 2)) :
    E / (N * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε) := by
  sorry

theorem thin_threshold {x a b b' w X : ℝ} (hx : 3 ≤ x) (hb : 0 < b)
    (hw : 0 < w) (ha : (x - 1) * b ≤ a) (hw' : w ≤ 2 * b') (hX : 0 ≤ X)
    (hb' : b' * X ≤ x * b) : X / 3 ≤ a / w := by
  sorry

end

/- BeforeAbsorption -/
section
open Finset Filter

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
  {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

open Classical in
theorem before_absorption (z : Inputs D H ι T S R m v w x b h θ p E)
    (A B : Finset (AddChar Γ ℂ)) (κ : AddChar Γ ℂ → ℝ) (η : ℝ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hb : B ⊆ A) (hu : ∀ χ ∈ B, ‖uniformShare T χ - (κ χ : ℂ)‖ ≤ η)
    (ht : ∀ χ ∈ A \ B, share T v χ = (κ χ : ℂ))
    {C ε L : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (hl : 1 ≤ L)
    (hE : 0 ≤ E) (har : E / (T.card * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε))
    (hδ : x ^ (-ε) ≤ 2 * (S.card : ℝ) / R.card)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ho : (R.card : ℝ) / (2 * Fintype.card H) ≤ L)
    (hθ : 0 ≤ θ) (hthin : 2 * R.card * (x + 1) * θ ≤ 1 / x)
    (hh : h / b ≤ L * x ^ (-1 / 2 + ε)) (hη : η ≤ L * x ^ (-1 + ε))
    (hlog : Real.log 4 + 4 ≤ L) (hfixed : 4 * B.card + ∑ χ ∈ B, ‖D.center χ‖ ≤ L)
    (hlarge : 33 + 6 * L ^ 2 * (L + 1) + (L + 2) * L ≤ x ^ (3 / 8 * ε)) :
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
        x ^ (1 / 2 + (C + 3) * ε) := by
  sorry

end

/- Principal -/
section
open Filter Topology

def positiveHalf : Set ℂ := {z | 0 < z.re}

end

/- Residues -/
section
open Filter Topology

open DirichletCharacter

variable {q : ℕ} [NeZero q]

section

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

def weightedOrder (z : ℂ) : ℝ :=
  ∑ i, w i * analyticOrderNatAt (LFunction (χ i)) z

def familyTransform (a s : ℂ) : ℂ :=
  (∑ i, (w i : ℂ) * logDeriv (LFunction (χ i)) s) / (s * (1 - s)) -
    1 / (s - 1) ^ 2 + a / (s - 1)

theorem family_residue (a : ℂ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    Tendsto (fun s ↦ (s - z) * familyTransform d χ w a s) (𝓝[≠] z)
      (𝓝 ((weightedOrder d χ w z : ℂ) / (z * (1 - z)))) := by
  sorry

theorem family_residue_real (a : ℂ) {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1)
    (hw : ∀ i, 0 < w i) (hi : ∃ i, LFunction (χ i) x = 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun s ↦ (s - x) * familyTransform d χ w a s)
      (𝓝[≠] (x : ℂ)) (𝓝 (r : ℂ)) := by
  sorry

end

end

/- Center -/
section
open Filter Topology DirichletCharacter

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

theorem family_zero_order (a : ℂ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1)
    (hw : ∀ i, 0 < w i) :
    meromorphicOrderAt (familyTransform d χ w a) z < 0 ↔ ∃ i, LFunction (χ i) z = 0 := by
  sorry

variable [DecidableEq ι] (j : ι)

def familyCenter : ℂ :=
  1 + ((Real.eulerMascheroniConstant : ℂ) +
    ∑ i ∈ Finset.univ.erase j, (w i : ℂ) * logDeriv (LFunction (χ i)) 1)

theorem centered_regular_one (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧
      familyTransform d χ w (familyCenter d χ w j) =ᶠ[𝓝[≠] 1] G := by
  sorry

theorem centered_meromorphic (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1) :
    MeromorphicOn (familyTransform d χ w (familyCenter d χ w j)) positiveHalf := by
  sorry

end

/- Mellin -/
section
open MeasureTheory Set DirichletCharacter

def HasMellin (f : ℝ → ℂ) (s v : ℂ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * f x) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) * f x) = v

namespace HasMellin

variable {f g : ℝ → ℂ} {s u v : ℂ}

end HasMellin

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

def centeredSum (a : ℂ) (x : ℝ) : ℂ :=
  (∑ i, (w i : ℂ) * primeSum (χ i) x) - x * (Real.log x : ℂ) + a * x

end

/- RealFamily -/
section
open Filter Topology MeasureTheory Set

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

def Paired : Prop :=
  ∃ e : Equiv.Perm ι, ∀ i, w (e i) = w i ∧ ∀ n : ℕ, χ (e i) n = conj (χ i n)

variable [DecidableEq ι] (j : ι)

def realFamilySum (x : ℝ) : ℝ := (centeredSum d χ w (familyCenter d χ w j) x).re

theorem real_mellin (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1)
    (hc : Paired d χ w) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x ↦ (realFamilySum d χ w j x : ℂ)) s
      (familyTransform d χ w (familyCenter d χ w j) s) := by
  sorry

end

/- Realization -/
section
open DirichletCharacter Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ) (j : ι)

def fixedCenter (i : ι) : ℂ :=
  if i = j then 1 + (Real.eulerMascheroniConstant : ℂ) else logDeriv (LFunction (χ i)) 1

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (D : PrimeData Γ) (ψ : ι ↪ AddChar Γ ℂ)

def Realizes (x : ℝ) : Prop :=
  ψ j = 0 ∧ ∀ i, D.center (ψ i) = fixedCenter d χ j i ∧ Represents D (ψ i) x (χ i)

theorem realized_real_sum (hw : w j = 1) {x : ℝ} (h : Realizes d χ j D ψ x)
    (κ : AddChar Γ ℂ → ℝ) (hk : ∀ i, κ (ψ i) = w i) :
    realFamilySum d χ w j x = ∑ ξ ∈ univ.map ψ, κ ξ * (G D ξ x).re := by
  sorry

end

/- Modulation -/
section
def Windows (g : ℝ → ℝ) (θ K l : ℝ) :=
  ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y^l), g x ≤ K*x^θ

end

/- Window -/
section
open Filter Topology Finset

def SignChange (θ : ℝ) (f : ℝ → ℝ) (M : ℂ → ℂ) : Prop :=
  ∀ B : ℝ, θ < B → (∀ z : ℂ, B < z.re → AnalyticAt ℂ M z) →
    (∀ b : ℝ, θ < b → b < B → ∃ z : ℂ, b < z.re ∧ ¬AnalyticAt ℂ M z) →
    AnalyticAt ℂ M B →
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
      ∃ N : ℝ, ∀ T : ℝ, N ≤ T → ∃ x ∈ Set.Icc (T^(1-α)) T, 0 ≤ f x

variable {θ K l u : ℝ} {M F : ℂ → ℂ} {g f : ℝ → ℝ} {P : Finset ℝ} {r : ℝ → ℝ}

end

/- Continuation -/
section
open Filter Topology

def OscillationLaw : Prop :=
  ∀ (θ : ℝ) (f : ℝ → ℝ) (M : ℂ → ℂ), 0 < θ → MeromorphicNFOn M positiveHalf →
    (∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧
      HasMellin (fun x ↦ (f x : ℂ)) z (M z)) → SignChange θ f M

end

/- Expansion -/
section
open Filter Topology Metric FormalMultilinearSeries

def Expansion (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ a n * z ^ n) (F z)

variable {F G : ℂ → ℂ} {a b : ℕ → ℂ} {R : ℝ} {p : ℂ}

end

/- Gap -/
section
open Filter Topology Metric Finset

def LocalGap (N : ℕ → ℕ) (p : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun j ↦ a (N j - k) * p ^ (N j - k)) atTop (𝓝 0)

variable {F G : ℂ → ℂ} {a : ℕ → ℂ} {p : ℂ} {R : ℝ} {N : ℕ → ℕ}

end

/- GapPole -/
section
open Filter Topology Metric Finset

variable {F : ℂ → ℂ} {a : ℕ → ℂ} {p : ℂ} {R : ℝ} {N : ℕ → ℕ}

theorem gap_excludes_pole (hn : Tendsto N atTop atTop) (h : LocalGap N p a)
    (he : Expansion F a) (hm : MeromorphicOn F (closedBall 0 R)) (hp : p ∈ ball 0 R)
    (hp' : p ≠ 0) : 0 ≤ meromorphicOrderAt F p := by
  sorry

end

/- Oscillation -/
section
open Filter Topology Metric

theorem oscillation : OscillationLaw := by
  sorry

end

/- WindowTransform -/
section
open Filter Topology DirichletCharacter

def PositiveResidues (M : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ x : ℝ, θ < x → meromorphicOrderAt M (x : ℂ) < 0 →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun s ↦ (s - x) * M s) (𝓝[≠] (x : ℂ)) (𝓝 (c : ℂ))

theorem transform_window {θ K l b : ℝ} {g : ℝ → ℝ} {M : ℂ → ℂ}
    (hθ : 0 < θ) (hl : 1 < l) (hw : Windows g θ K l)
    (hm : MeromorphicOn M positiveHalf)
    (hg : ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧ HasMellin (fun x ↦ (g x : ℂ)) z (M z))
    (hs : PositiveResidues M θ) :
    ∀ z : ℂ, θ < z.re → 0 ≤ meromorphicOrderAt M z := by
  sorry

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ) [DecidableEq ι] (j : ι)

theorem family_window (hj : d j = 1) (hw : w j = 1)
    (hn : ∀ i, i ≠ j → χ i ≠ 1) (hp : ∀ i, 0 < w i) (hc : Paired d χ w)
    {θ K l : ℝ} (hθ : 0 < θ) (hl : 1 < l) (hwin : Windows (realFamilySum d χ w j) θ K l)
    (i : ι) (z : ℂ) (hz : θ < z.re) (hz' : z.re < 1) : LFunction (χ i) z ≠ 0 := by
  sorry

end

/- Majorant -/
section
open MeasureTheory Set Filter

def weightIntegral (R : ℝ → ℝ) (θ v : ℝ) := R v * v ^ (-θ) / v

def MajorantOn (g R : ℝ → ℝ) (θ η Y l : ℝ) : Prop :=
  (∀ v ∈ Icc Y (Y ^ l), 0 ≤ R v ∧ g v ≤ R v) ∧
    IntegrableOn (weightIntegral R θ) (Icc Y (Y ^ l)) ∧
    (∫ v in Icc Y (Y ^ l), weightIntegral R θ v) ≤ Y ^ η

def IntegralWindows (g : ℝ → ℝ) (θ l : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ ∃ R : ℝ → ℝ, MajorantOn g R θ η Y l

end

/- IntegralCriterion -/
section
theorem integral_window {θ l b : ℝ} {g : ℝ → ℝ} {M : ℂ → ℂ}
    (hθ : 0 < θ) (hl : 1 < l) (hw : IntegralWindows g θ l)
    (hm : MeromorphicOn M positiveHalf)
    (hg : ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧ HasMellin (fun x ↦ (g x : ℂ)) z (M z))
    (hs : PositiveResidues M θ) :
    ∀ z : ℂ, θ < z.re → 0 ≤ meromorphicOrderAt M z := by
  sorry

end

/- PrimitivePowers -/
section
open DirichletCharacter

open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)

omit [NeZero n] in
def powerLevel (i : Subgroup.zpowers ψ) := i.val.conductor

instance powerLevel_ne (i : Subgroup.zpowers ψ) : NeZero (powerLevel ψ i) :=
  ⟨conductor_ne_zero _⟩

omit [NeZero n] in
def powerCharacter (i : Subgroup.zpowers ψ) : DirichletCharacter ℂ (powerLevel ψ i) :=
  i.val.primitiveCharacter

open Classical in
def powerWeight (i : Subgroup.zpowers ψ) : ℝ :=
  if i = 1 then 1 else 1 / ((3 * orderOf ψ + 1 : ℕ) : ℝ)

open Classical in
omit [NeZero n] in
theorem power_count : Fintype.card (Subgroup.zpowers ψ) = orderOf ψ := by
  sorry

omit [NeZero n] in
theorem power_primitive (i : Subgroup.zpowers ψ) : (powerCharacter ψ i).IsPrimitive := by
  sorry

omit [NeZero n] in
theorem power_distinct :
    Function.Injective (fun i : Subgroup.zpowers ψ ↦
      (⟨powerLevel ψ i, powerCharacter ψ i⟩ : Σ m, DirichletCharacter ℂ m)) := by
  sorry

open Classical in
theorem power_paired : Paired (powerLevel ψ) (powerCharacter ψ) (powerWeight ψ) := by
  sorry

end

/- CyclicHost -/
section
open Finset DirichletCharacter

variable {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)

open Classical in
def CyclicHost (C ε Dₕ x : ℝ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (D : PrimeData Γ) (H : AddSubgroup Γ) (a : Γ) (T S R : Finset Γ)
    (m : ℕ) (v : Γ → ℝ) (W : Γ → H → ℕ → Γ → ℝ) (b h θ p E : ℝ)
    (ξ : Subgroup.zpowers ψ ↪ AddChar Γ ℂ)
    (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (_ : DecidableEq Q)
    (q : Γ → Q) (ω : Subgroup.zpowers ψ → AddChar Q ℂ),
    let A := univ.map ξ
    let δ := 2 * (S.card : ℝ) / R.card
    let Z := univ.filter (fixed H) \ A
    Inputs D H a T S R m v W x b h θ p E ∧
    A ⊆ univ.filter (fixed H) ∧ (∀ χ ∈ A, χ a = 1) ∧
    Realizes (powerLevel ψ) (powerCharacter ψ) 1 D ξ x ∧
    Fintype.card Q = orderOf ψ ∧ (R.card : ℝ) / (2 * Fintype.card H) = Fintype.card Q ∧
    (∀ i, ∀ t ∈ T, ξ i t = ω i (q t)) ∧ (∀ i, i ≠ 1 → ω i ≠ 0) ∧
    (∀ c, |fractions T q c - idealMass c| ≤ x ^ (-1 + ε)) ∧
    0 ≤ E ∧ E / (T.card * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε) ∧ x ^ (-ε) ≤ δ ∧
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ θ ∧ 2 * R.card * (x + 1) * θ ≤ 1 / x ∧
    h / b ≤ Dₕ * x ^ (-1 / 2 + ε) ∧ ∀ χ ∈ Z, ‖G D χ x‖ ≤ x ^ (1 / 2 + ε)

open Classical in
theorem cyclic_criterion {C : ℝ} (hC : 0 ≤ C)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ Dₕ : ℝ, 0 < Dₕ ∧ ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧
        ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), CyclicHost ψ C ε Dₕ x)
    (i : Subgroup.zpowers ψ) (z : ℂ) (hz : 1 / 2 < z.re) (hz' : z.re < 1) :
    LFunction (powerCharacter ψ i) z ≠ 0 := by
  sorry

end

/- CyclicBound -/
section
open Filter DirichletCharacter

variable {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)

open Classical in
theorem cyclic_bound {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (Dₕ : ℝ) :
    ∀ᶠ x : ℝ in atTop, CyclicHost ψ C ε Dₕ x →
      realFamilySum (powerLevel ψ) (powerCharacter ψ) (powerWeight ψ) 1 x ≤
        x ^ (1 / 2 + (C + 3) * ε) := by
  sorry

end

end ThreeSimplifications
