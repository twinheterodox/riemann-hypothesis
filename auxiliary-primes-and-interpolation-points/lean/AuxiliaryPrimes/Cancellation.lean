module

public import AuxiliaryPrimes.Periods

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

omit [Fintype α] in
theorem off_diagonal [Finite α] {n : ℕ} (f : Fin n → α) (hf : ¬Balanced f)
    (Z : ℝ) (hp : ∀ i, (D.p i : ℝ) ≤ Z) (U : ℕ) :
    ‖∑ t ∈ range U, ∏ j, (symbol D (f j) (t + 1) : ℂ)‖ ≤ Z ^ n := by
  unfold Balanced at hf
  push Not at hf
  obtain ⟨σ,hσ,hn⟩ := hf
  obtain ⟨a,ha⟩ := all_signs D σ hσ
  let M := ∏ j, D.p (f j)
  have hM : 0 < M := prod_pos (fun j _ ↦ (D.prime _).pos)
  let : NeZero M := ⟨hM.ne'⟩
  have hd (j : Fin n) : D.p (f j) ∣ M := dvd_prod_of_mem _ (mem_univ j)
  let π (j : Fin n) := ZMod.castHom (hd j) (ZMod (D.p (f j)))
  let F (z : ZMod M) := ∏ j, ((quadraticChar (ZMod (D.p (f j))) (π j z)) : ℂ)
  have he (t : ℕ) : F t = ∏ j, (symbol D (f j) t : ℂ) := by
    simp only [F,map_natCast]
    simp [symbol,legendreSym]
  have hu : IsUnit (a : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_prod_right_iff.mpr fun j _ ↦ (ha (f j)).1
  have hne : F a ≠ 1 := by
    rw [he]
    simp_rw [fun j ↦ (ha (f j)).2]
    rw [← Complex.ofReal_prod]
    exact_mod_cast hn
  have hm (z : ZMod M) : F (a*z) = F a * F z := by
    simp only [F,map_mul,Int.cast_mul,prod_mul_distrib]
  have hz := zero_average F a hu hne hm
  have ht (t : ℕ) : F ((t : ZMod M)+1) = ∏ j, (symbol D (f j) (t+1) : ℂ) := by
    simpa using he (t+1)
  have hb (t : ℕ) : ‖F ((t : ZMod M)+1)‖ ≤ 1 := by
    rw [ht,norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ by simpa using symbol_abs D (f j) (t+1))
  have h := incomplete F hz hb U
  simp_rw [ht] at h
  refine h.trans ?_
  unfold M
  rw [Nat.cast_prod]
  exact (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ hp (f j))).trans
    (by simp)

theorem quadratic_moment (U k : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (b : α → ℂ) :
    ∑ t ∈ range U, ‖∑ i, b i * (symbol D i (t + 1) : ℂ)‖ ^ (2 * k) ≤
      U * (Nat.doubleFactorial (2 * k - 1) : ℝ) * (∑ i, ‖b i‖ ^ 2) ^ k +
      Z ^ (2 * k) * (∑ i, ‖b i‖) ^ (2 * k) := by
  simpa only [card_range] using moment (range U) (fun i t ↦ symbol D i (t+1)) k b
    (Z ^ (2*k)) (by positivity) (fun i t ↦ symbol_abs D i (t+1))
    (fun f hf ↦ off_diagonal D f hf Z hp U)

end AuxiliaryPrimes
