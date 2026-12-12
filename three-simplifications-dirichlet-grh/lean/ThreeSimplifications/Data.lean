module

public import ThreeSimplifications.Shares
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology Finset
open scoped Classical

def poleTerm (a c z : ℂ) := c/(z-a)

def pair (β u r : ℝ) (z : ℂ) :=
  poleTerm ⟨β,u⟩ (r/2) z + poleTerm ⟨β,-u⟩ (r/2) z

/-- F is the remainder after subtracting the real principal parts. -/
def shifted (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ) (θ K u : ℝ) (z : ℂ) :=
  F z + (∑ β ∈ P, pair β u (r β) z) - poleTerm θ (↑(|K|+1)) z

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

/-- Only the existence of the hosts in each window is assumed here. -/
def Arithmetic (g : ℝ → ℝ) (C ε : ℝ) :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧
    ∀ x ∈ Set.Icc Y (Y^(3/2 : ℝ)), HostAt g C ε L x

end ThreeSimplifications
