module

public import AuxiliaryPrimes.Tests
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

/-- Bound between two adjacent tests, provided there is no breakpoint
strictly inside the segment. -/
theorem chord {x y a b s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {u v : ℂ} (hu : ‖u‖ ≤ x ^ s / 4) (hv : ‖v‖ ≤ y ^ s / 4) :
    ‖(a : ℂ) * u + (b : ℂ) * v‖ ≤ (a * x + b * y) ^ s / 4 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans
  have h := (Real.concaveOn_rpow hs hs').2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) ha hb hab
  simp only [smul_eq_mul] at h
  linarith

theorem ramp {x y a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : 0 < p) (hxy : x ≤ y) (hn : p ≤ x ∨ y ≤ p) :
    min 1 ((a * x + b * y) / p) = a * min 1 (x / p) + b * min 1 (y / p) := by
  rcases hn with h|h
  · have h' : p ≤ a*x+b*y := by nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left (h.trans hxy) hb]
    rw [min_eq_left ((one_le_div hp).mpr h'),min_eq_left ((one_le_div hp).mpr h),
      min_eq_left ((one_le_div hp).mpr (h.trans hxy)),mul_one,mul_one,hab]
  · have h' : a*x+b*y ≤ p := by nlinarith [mul_le_mul_of_nonneg_left h hb, mul_le_mul_of_nonneg_left (hxy.trans h) ha]
    rw [min_eq_right ((div_le_one hp).mpr h'),min_eq_right ((div_le_one hp).mpr (hxy.trans h)),
      min_eq_right ((div_le_one hp).mpr h)]
    ring

variable {α : Type*} [Fintype α] (D : Moduli α)

def smooth (b : α → ℂ) (t : ℕ) (y : ℝ) :=
  polynomial D (fun i ↦ b i * ((min 1 (y/D.p i) : ℝ) : ℂ)) t

theorem between_tests (w : α → ℂ) (t : ℕ) {x y a b s : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hn : ∀ i, D.p i ≤ x ∨ y ≤ D.p i)
    (hu : ‖smooth D w t x‖ ≤ x ^ s / 4) (hv : ‖smooth D w t y‖ ≤ y ^ s / 4) :
    ‖smooth D w t (a * x + b * y)‖ ≤ (a * x + b * y) ^ s / 4 := by
  have he : smooth D w t (a*x+b*y) = (a : ℂ)*smooth D w t x + (b : ℂ)*smooth D w t y := by
    simp only [smooth,polynomial,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hp : (0 : ℝ) < D.p i := by exact_mod_cast (D.prime i).pos
    rw [ramp ha hb hab hp hxy (hn i),Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  rw [he]
  exact chord hx (hx.trans hxy) ha hb hab hs hs' hu hv

end AuxiliaryPrimes
