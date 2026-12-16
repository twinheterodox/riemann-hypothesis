module

public import AuxiliaryPrimes.Margins

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]

def quotaFailure (f : α → β) (δ : ℝ) (n : ℕ) (ω : α → Fin 3) :=
  ∃ b, miss (fun i ↦ i = 2) δ n (groupSet f b) ω ∨ miss (fun i ↦ i ≠ 0) δ n (groupSet f b) ω

def markFailure (V : ι → Layout α) (s m K : ℕ) (ω : α → Fin 3) :=
  ∃ i, (tileHits s m (V i) ω).card ≤ 2 * (K + 1)

lemma quota_failure_bound {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1) {n : ℕ}
    (h : 300 ≤ δ * n) (f : α → β) (hs : ∀ b, (groupSet f b).card = n) :
    mass (draw δ) (quotaFailure f δ n) ≤
      Fintype.card β * (n / margin δ n ^ 2 + n / margin δ n ^ 2) := by
  let q (b : β) := miss (fun i ↦ i = 2) δ n (groupSet f b)
  let r (b : β) := miss (fun i ↦ i ≠ 0) δ n (groupSet f b)
  refine (mass_le_union (draw_nn hl.le hu) _ univ (fun b ω ↦ q b ω ∨ r b ω) ?_).trans ?_
  · rintro ω ⟨b, hb⟩
    exact ⟨b, mem_univ _, hb⟩
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun b _ ↦
    (mass_split_le (draw_nn hl.le hu) _ (q b) (r b) (fun _ h' ↦ h')).trans
      (add_le_add (miss_bound hl hu _ (hs b) h) (miss_bound hl hu _ (hs b) h))

lemma mark_failure_bound {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100)
    {s m : ℕ} (K : ℕ) (V : ι → Layout α) (hv : ∀ i, RunLayout ⌈δ⁻¹⌉₊ s m (V i)) :
    mass (draw δ) (markFailure V s m K) ≤
      Fintype.card ι * (2 ^ (2 * (K + 1)) * exp (m * (-((1 / 9 : ℝ) ^ s / 2)))) := by
  refine (mass_le_union (draw_nn hl.le (by linarith : δ ≤ 1)) _ univ
    (fun i ω ↦ (tileHits s m (V i) ω).card ≤ 2 * (K + 1)) ?_).trans ?_
  · rintro ω ⟨i, hi⟩
    exact ⟨i, mem_univ _, hi⟩
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ ↦ run_failure hl hu (hv i) _

def reserveCost (δ : ℝ) (n g r s m K : ℕ) : ℝ :=
  g * (n / margin δ n ^ 2 + n / margin δ n ^ 2) +
  r * (2 ^ (2 * (K + 1)) * exp (m * (-((1 / 9 : ℝ) ^ s / 2))))

lemma reserve_cost {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100) {n s m : ℕ} (h : 300 ≤ δ * n)
    (f : α → β) (e : β) (K : ℕ) (hf : ∀ b, (groupSet f b).card = n)
    (V : ι → Layout α) (hv : ∀ i, RunLayout ⌈δ⁻¹⌉₊ s m (V i)) (hs : 0 < s) :
    mass (draw δ) (fun ω ↦ ¬Reserves f e (allocation δ n) K (maxDeletions δ n K)
      (fun i ↦ tileSet s m (V i)) (fun i ↦ traceMark s m (V i)) (required ω) (possible ω)) ≤
      reserveCost δ n (Fintype.card β) (Fintype.card ι) s m K := by
  have hu' : δ ≤ 1 := by linarith
  refine (mass_split_le (draw_nn hl.le hu') _ (quotaFailure f δ n) (markFailure V s m K) ?_).trans
    (add_le_add (quota_failure_bound hl hu' h f hf) (mark_failure_bound hl hu K V hv))
  intro ω hbad
  by_contra! hn
  apply hbad
  have hq (b : β) := quotas_hold hl h K f e b (hf b) (ω := ω)
    (fun hh ↦ hn.1 ⟨b, .inl hh⟩) (fun hh ↦ hn.1 ⟨b, .inr hh⟩)
  refine ⟨required_subset _, fun b ↦ (hq b).1, fun b ↦ (hq b).2, fun i ↦ ?_⟩
  exact protected_subfamily (hv i) hs (Nat.ceil_pos.mpr (inv_pos.mpr hl))
    (lt_of_not_ge fun hi ↦ hn.2 ⟨i, hi⟩)

end AuxiliaryPrimes
