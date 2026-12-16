module

public import AuxiliaryPrimes.Grid
public import AuxiliaryPrimes.Saving

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real
variable {α : Type*} [Fintype α] (D : Moduli α)

open Classical in
def testAt (w : α → ℂ) (s y : ℝ) : Test α where
  b i := w i * ((min 1 (y/D.p i) : ℝ) : ℂ)
  H := max 1 (y^s/4)
  hpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

open Classical in
/-- A uniform exceptional-set bound for the odd-prime polynomial.
The hypotheses are finite numerical tests on the coefficients and scales. -/
theorem uniform_bound (U k : ℕ) (Z Y X c γ s : ℝ) (w : α → ℂ)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (hu : 1 ≤ (U : ℝ)) (hz : 0 < Z)
    (hy : 0 < Y) (hγ : γ ≤ 1 / 8) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : ∀ y ∈ grid D Y X, 1 ≤ y ^ s / 4)
    (hb : ∀ y ∈ grid D Y X, (∑ i, ‖(testAt D w s y).b i‖) ≤ Z ^ 2)
    (ht : ∀ y ∈ grid D Y X, 2 * k * (∑ i, ‖(testAt D w s y).b i‖ ^ 2) / (y ^ s / 4) ^ 2 ≤ Y ^ (-c))
    (hl : 2 * γ * log U ≤ c * k * log Y) (hr : 6 * k * log Z ≤ 3 / 8 * log U)
    (hi : ((grid D Y X).card : ℝ) ≤ (U : ℝ) ^ γ) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 2 * (U : ℝ) ^ (1 - γ) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ U → t ∉ E →
        ∀ y ∈ Set.Icc Y X, ‖smooth D w t y‖ ≤ y ^ s / 4 := by
  let A := testAt D w s
  have he (y : ℝ) (h : y ∈ grid D Y X) : (A y).H = y^s/4 := max_eq_right (hh y h)
  let E := (grid D Y X).biUnion fun y ↦ bad D U (A y)
  refine ⟨E,power_exceptions D U k Z Y c γ (grid D Y X) A hp hu hz hy hγ
    (fun y h ↦ by rw [he y h];exact hh y h) hb ?_ hl hr hi,?_⟩
  · intro y h
    rw [he y h]
    exact ht y h
  intro t ht1 htU hE
  apply all_heights D w t Y X s hy.le hs hs'
  intro y h
  by_contra! hn
  apply hE
  refine mem_biUnion.mpr ⟨y,h,mem_image.mpr ⟨t-1,mem_filter.mpr ⟨mem_range.mpr
    (by omega),?_⟩,by omega⟩⟩
  rw [Nat.sub_add_cancel ht1,he y h]
  exact hn

end AuxiliaryPrimes
