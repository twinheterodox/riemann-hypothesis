module

public import AuxiliaryPrimes.Chords

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

def grid (Y X : ℝ) : Finset ℝ :=
  insert Y (insert X ((univ.image fun i ↦ (D.p i : ℝ)).filter fun p ↦ Y ≤ p ∧ p ≤ X))

/-- Only the endpoints and actual prime breakpoints inside the interval
need to be tested. This is a subset of the paper's grid. -/
theorem all_heights (w : α → ℂ) (t : ℕ) (Y X s : ℝ) (hy : 0 ≤ Y)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : ∀ x ∈ grid D Y X, ‖smooth D w t x‖ ≤ x ^ s / 4) :
    ∀ z ∈ Set.Icc Y X, ‖smooth D w t z‖ ≤ z ^ s / 4 := by
  intro z hz
  let G := grid D Y X
  let L := G.filter fun x ↦ x ≤ z
  let R := G.filter fun x ↦ z ≤ x
  have hl : Y ∈ L := mem_filter.mpr ⟨by simp [G,grid],hz.1⟩
  have hr : X ∈ R := mem_filter.mpr ⟨by simp [G,grid],hz.2⟩
  let x := L.max' ⟨Y,hl⟩
  let y := R.min' ⟨X,hr⟩
  have hx : Y ≤ x := le_max' _ _ hl
  have hy' : y ≤ X := min'_le _ _ hr
  obtain ⟨hx',hxz⟩ := mem_filter.mp (show x ∈ L from max'_mem _ _)
  obtain ⟨hy'',hzy⟩ := mem_filter.mp (show y ∈ R from min'_mem _ _)
  rcases eq_or_lt_of_le (hxz.trans hzy) with he|hlt
  · have hze : z = x := by linarith
    exact hze.symm ▸ h x hx'
  have hn (i : α) : D.p i ≤ x ∨ y ≤ D.p i := by
    by_contra! hp
    have hi : (D.p i : ℝ) ∈ G := mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hx.trans hp.1.le,hp.2.le.trans hy'⟩))
    rcases le_total (D.p i : ℝ) z with hi'|hi'
    · exact hp.1.not_ge (le_max' L _ (mem_filter.mpr ⟨hi,hi'⟩))
    · exact hp.2.not_ge (min'_le R _ (mem_filter.mpr ⟨hi,hi'⟩))
  let a := (y-z)/(y-x)
  let b := (z-x)/(y-x)
  have hpos := sub_pos.mpr hlt
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hzy) hpos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxz) hpos.le
  have hab : a+b = 1 := by unfold a b;field_simp;ring
  have heq : a*x+b*y = z := by unfold a b;field_simp;ring
  rw [← heq]
  exact between_tests D w t (hy.trans hx) hlt.le ha hb hab hs hs' hn (h x hx') (h y hy'')

end AuxiliaryPrimes
