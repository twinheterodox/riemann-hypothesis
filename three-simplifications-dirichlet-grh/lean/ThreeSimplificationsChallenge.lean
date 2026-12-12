module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ThreeSimplifications

section
open Finset MeasureTheory
variable {I J : Type*} [Fintype I] [Fintype J] {H U s d η e : ℝ}

def below (p a : I → ℝ) (s t : ℝ) := ∑ i, if a i < s-t then p i else 0

def loss (U H : ℝ) := U*H/(U+H)

theorem shortfall (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : ∀ i, a i ≤ s+U) (hs : s ≤ ∑ i, p i*a i) :
    (∫ t in (0:ℝ)..H, below p a s t) ≤ loss U H := by
  sorry

theorem integrated_rank (p a : I → ℝ) (q l : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hq : ∀ j, 0 ≤ q j) (hq' : ∑ j, q j = 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : ∀ i, a i ≤ s+U) (hs : s ≤ ∑ i, p i*a i)
    (hl : ∀ j, s-H ≤ l j) (hd : d < 1)
    (hr : ∀ t ∈ Set.Icc 0 H, (1-d)*below q l s t ≤ η+4*Real.sqrt e+4*below p a s t) :
    s - (∑ j, q j*l j) ≤ ((η+4*Real.sqrt e)*H+4*loss U H)/(1-d) := by
  sorry

end

section
theorem sharp (s U H : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ p a : Bool → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, a i ≤ s+U) ∧
      (∑ i, p i*a i = s) ∧ (∫ t in (0:ℝ)..H, below p a s t) = loss U H := by
  sorry

end

section
open Finset
open scoped Classical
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

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

def thick (ι : Γ) (S : Finset Γ) (t u : Γ) : Finset Γ :=
  S.image fun s ↦ ι+u+s-t

def Spread (H : AddSubgroup Γ) (T : Finset Γ) (p : ℝ) : Prop :=
  ∀ q, ((T.filter fun t ↦ t-q ∈ H).card : ℝ) ≤ T.card * p

def fixed (H : AddSubgroup Γ) (χ : AddChar Γ ℂ) := χ.compAddMonoidHom H.subtype = 0

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) {S T : Finset Γ}
variable (v : Γ → ℝ) (x : ℝ)

/-- Fourier transform of the distribution of the actual shares of the tops. -/
def share (T : Finset Γ) (v : Γ → ℝ) (χ : AddChar Γ ℂ) :=
  (∑ t ∈ T, χ t * (v t : ℂ)) / ((∑ t ∈ T, v t : ℝ) : ℂ)

def average (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) (T : Finset Γ) (v : Γ → ℝ) (x : ℝ) :=
  (∑ χ : AddChar Γ ℂ, if fixed H χ then χ ι * share T v χ * G D χ x else 0).re

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- Averages use the actual shares v(t) = a(t)/x. The raw contribution J
is scaled by the cardinality of R, the labels outside the first half. -/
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

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

theorem common_scale (z : Inputs D H ι T S R m v w x b h θ p E) :
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2*(S.card:ℝ)/R.card
    let o := (R.card:ℝ)/(2*Fintype.card H)
    average D H ι T v x ≤
      2*E/(T.card*m*V*δ) + 4*o*p*(h+b/x)*psi D x/V + x*Real.log (1+1/x) +
        4*((R.card:ℝ)-S.card)*x*θ/δ := by
  sorry

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
variable {T : Finset Γ} {v : Γ → ℝ} {x b : ℝ}

def uniformShare (T : Finset Γ) (χ : AddChar Γ ℂ) : ℂ := (∑ t ∈ T, χ t) / T.card

theorem share_error (ht : T.Nonempty) (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1) (χ : AddChar Γ ℂ) :
    ‖share T v χ - uniformShare T χ‖ ≤ 1/(x-1) := by
  sorry

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

theorem retained (z : Inputs D H ι T S R m v w x b h θ p E)
    (A B : Finset (AddChar Γ ℂ)) (κ : AddChar Γ ℂ → ℝ) (η : ℝ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hb : B ⊆ A) (he : ∀ χ ∈ B, ‖uniformShare T χ - (κ χ : ℂ)‖ ≤ η)
    (ht : ∀ χ ∈ A \ B, share T v χ = (κ χ : ℂ)) :
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2*(S.card:ℝ)/R.card
    let o := (R.card:ℝ)/(2*Fintype.card H)
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      2*E/(T.card*m*V*δ) + 4*o*p*(h+b/x)*psi D x/V + x*Real.log (1+1/x) +
        4*((R.card:ℝ)-S.card)*x*θ/δ +
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
      (η+1/(x-1)) * ∑ χ ∈ B, ‖G D χ x‖ := by
  sorry

end

section
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
variable {D : PrimeData Γ} {T : Finset Γ} {v : Γ → ℝ} {x b : ℝ}

theorem discarded (ht : T.Nonempty) (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x*v t/b-x| ≤ 1)
    (Z U : Finset (AddChar Γ ℂ)) (o c η M : ℝ) (hc : 0 ≤ c)
    (hs : U ⊆ Z) (hn : U.card = 3) (hn' : ((Z \ U).card : ℝ) = 3*(o-1))
    (he : ∀ χ ∈ Z \ U, ‖uniformShare T χ - (c : ℂ)‖ ≤ η)
    (hm : ∀ χ ∈ Z, ‖G D χ x‖ ≤ M) :
    (∑ χ ∈ Z, ‖share T v χ‖ * ‖G D χ x‖) ≤
      (3+3*(o-1)*min 1 (c+(η+1/(x-1))))*M := by
  sorry

end

section
open Filter Topology Finset
open scoped Classical

def poleTerm (a c z : ℂ) := c/(z-a)

def pair (β u r : ℝ) (z : ℂ) :=
  poleTerm ⟨β,u⟩ (r/2) z + poleTerm ⟨β,-u⟩ (r/2) z

/-- F is the remainder after subtracting the real principal parts. -/
def shifted (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ) (θ K u : ℝ) (z : ℂ) :=
  F z + (∑ β ∈ P, pair β u (r β) z) - poleTerm θ (↑(|K|+1)) z

end

section
open Filter Topology Finset
open scoped Classical

/-- The implication used from Kaczorowski and Pintz for a function and its
continued Mellin transform. We only need a nonnegative value in each interval. -/
def SignChange (θ : ℝ) (f : ℝ → ℝ) (M : ℂ → ℂ) : Prop :=
  ∀ B : ℝ, θ < B → (∀ z : ℂ, B < z.re → AnalyticAt ℂ M z) →
    (∀ b : ℝ, θ < b → b < B → ∃ z : ℂ, b < z.re ∧ ¬AnalyticAt ℂ M z) →
    AnalyticAt ℂ M B →
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
      ∃ N : ℝ, ∀ T : ℝ, N ≤ T → ∃ x ∈ Set.Icc (T^(1-α)) T, 0 ≤ f x

def Windows (g : ℝ → ℝ) (θ K l : ℝ) :=
  ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y^l), g x ≤ K*x^θ

def perturbed (g : ℝ → ℝ) (P : Finset ℝ) (r : ℝ → ℝ) (θ K u x : ℝ) : ℝ :=
  if 1 ≤ x then g x - (|K|+1)*x^θ -
    ∑ β ∈ P, r β * x^β * (1-Real.cos (u*Real.log x))
  else 0

end

section
open Finset
open scoped Classical

theorem upper_window (g : ℝ → ℝ) (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ)
    (θ K l : ℝ) (hl : 1 < l) (h : Windows g θ K l)
    (hp : ∀ β ∈ P, θ < β) (hr : ∀ β ∈ P, 0 < r β)
    (hb : ∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ F z)
    (hre : ∀ y : ℝ, θ < y → AnalyticAt ℂ F y)
    (kp : ∀ u : ℝ, 0 < u → SignChange θ (perturbed g P r θ K u) (shifted F P r θ K u)) :
    P = ∅ ∧ ∀ z : ℂ, θ < z.re → AnalyticAt ℂ F z := by
  sorry

end

section
/-- A family of characters whose conductors may differ. -/
abbrev Family := ∀ q : ℕ, DirichletCharacter ℂ q → Prop

/-- Explicit analytic inputs for the fixed Dirichlet family. F is the regular
remainder after removing the real principal parts above θ. The final implication
is the zero-to-pole input, including coincident zeros. -/
def PoleData (A : Family) (g : ℝ → ℝ) (θ : ℝ) :=
  ∃ (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ),
    (∀ β ∈ P, θ < β) ∧ (∀ β ∈ P, 0 < r β) ∧
    (∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ F z) ∧
    (∀ y : ℝ, θ < y → AnalyticAt ℂ F y) ∧
    (∀ u : ℝ, 0 < u → SignChange θ (perturbed g P r θ 1 u) (shifted F P r θ 1 u)) ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), A q χ →
      ∀ z : ℂ, θ < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
        z.re ∈ P ∨ ¬AnalyticAt ℂ F z

theorem zero_free (A : Family) (g : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (har : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      Windows g (1/2+(C+4)*ε) 1 (3/2))
    (han : ∀ θ : ℝ, 1/2 < θ → θ < 1 → PoleData A g θ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ha : A q χ)
    (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) : DirichletCharacter.LFunction χ z ≠ 0 := by
  sorry

end

section
open Finset Filter
open scoped Classical

/-- A finite host at one point of an arithmetic interval. The same g and L
work across the interval, but the host is allowed to vary. The constant L
dominates the fixed order, discarded count, Chebyshev bound, coefficient
error, height constant and the fixed-family estimate. -/
def HostAt (g : ℝ → ℝ) (C ε L x : ℝ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) (T S R : Finset Γ)
    (m : ℕ) (v : Γ → ℝ) (w : Γ → H → ℕ → Γ → ℝ) (b h θ p E η : ℝ)
    (A B : Finset (AddChar Γ ℂ)) (κ : AddChar Γ ℂ → ℝ),
    let δ := 2*(S.card:ℝ)/R.card
    let o := (R.card:ℝ)/(2*Fintype.card H)
    let Z := univ.filter (fixed H) \ A
    Inputs D H ι T S R m v w x b h θ p E ∧
    A ⊆ univ.filter (fixed H) ∧ (∀ χ ∈ A, χ ι = 1) ∧ B ⊆ A ∧
    (∀ χ ∈ B, ‖uniformShare T χ - (κ χ : ℂ)‖ ≤ η) ∧
    (∀ χ ∈ A \ B, share T v χ = (κ χ : ℂ)) ∧
    g x = ∑ χ ∈ A, κ χ * (G D χ x).re ∧
    0 ≤ E ∧ E/(T.card*m*b) ≤ 10*x^(1/2+(C+13/8)*ε) ∧ x^(-ε) ≤ δ ∧
    0 ≤ p ∧ p ≤ 1 ∧ o ≤ L ∧ 0 ≤ θ ∧ 2*R.card*(x+1)*θ ≤ 1/x ∧
    h/b ≤ L*x^(-1/2+ε) ∧ psi D x ≤ L*x ∧ η ≤ L*x^(-1+ε) ∧
    (∑ χ ∈ B, ‖G D χ x‖) ≤ L*x*Real.sqrt x ∧
    (Z.card : ℝ) ≤ L ∧ ∀ χ ∈ Z, ‖G D χ x‖ ≤ x^(1/2+ε)

end

section
open Filter

/-- Only the existence of the hosts in each window is assumed here. -/
def Arithmetic (g : ℝ → ℝ) (C ε : ℝ) :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧
    ∀ x ∈ Set.Icc Y (Y^(3/2 : ℝ)), HostAt g C ε L x

theorem intervals (g : ℝ → ℝ) (C ε : ℝ) (hc : 0 ≤ C) (he : 0 < ε)
    (har : Arithmetic g C ε) : Windows g (1/2+(C+3)*ε) 1 (3/2) := by
  sorry

theorem from_hosts (A : Family) (g : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (har : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Arithmetic g C ε)
    (han : ∀ θ : ℝ, 1/2 < θ → θ < 1 → PoleData A g θ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ha : A q χ)
    (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) :
    DirichletCharacter.LFunction χ z ≠ 0 := by
  sorry

end

end ThreeSimplifications
