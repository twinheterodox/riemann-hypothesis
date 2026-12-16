module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
namespace ThreeSimplifications

def poleTerm (a c z : ℂ) := c/(z-a)

def pair (β u r : ℝ) (z : ℂ) :=
  poleTerm ⟨β,u⟩ (r/2) z + poleTerm ⟨β,-u⟩ (r/2) z

/-- F is the remainder after subtracting the real principal parts. -/
def shifted (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ) (θ K u : ℝ) (z : ℂ) :=
  F z + (∑ β ∈ P, pair β u (r β) z) - poleTerm θ (↑(|K|+1)) z

def Windows (g : ℝ → ℝ) (θ K l : ℝ) :=
  ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y^l), g x ≤ K*x^θ

def perturbed (g : ℝ → ℝ) (P : Finset ℝ) (r : ℝ → ℝ) (θ K u x : ℝ) : ℝ :=
  if 1 ≤ x then g x - (|K|+1)*x^θ -
    ∑ β ∈ P, r β * x^β * (1-Real.cos (u*Real.log x))
  else 0

end ThreeSimplifications
