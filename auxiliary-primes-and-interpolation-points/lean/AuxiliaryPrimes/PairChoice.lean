module

public import AuxiliaryPrimes.Pick
public import Development.AutomorphicArithmetic.MeanSquareBounds.LogOddM
public import Development.AutomorphicArithmetic.MeanSquareBounds.ExistsCoprimePrimePairSetSecondEqPPset
public import Development.AutomorphicArithmetic.MeanSquareBounds.RowsOfMem

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Finset Formalism.HermitianLattices.ZeroFreeRegionGL2


lemma first_ap (z : ℝ) : candidatesAP 8 3 (exp z) = QH.primePairSetFirst z := by
  unfold QH.primePairSetFirst candidatesAP PPset
  rw [Real.sqrt_eq_rpow]

lemma oddM_pos {z : ℝ} {q : ℕ} (hq : q.Prime) : 0 < oddM z q := by
  apply Nat.mul_pos hq.pos
  exact prod_pos fun p h ↦ (mem_filter.mp h).2.pos

lemma second_ap {q : ℕ} {z : ℝ} (hq : q.Prime) (ho : q ≠ 2) (hz : log 16 ≤ z)
    (hz' : 0 ≤ z) (hup : (q : ℝ) ≤ exp z) (w : ℝ) :
    ∃ b : ℕ, b.Coprime (16 * oddM z q) ∧
      log ((16 * oddM z q : ℕ) : ℝ) ≤ 4 * z ∧
      candidatesAP (16 * oddM z q) b (exp w) = QH.primeSetTwoBounds z w q := by
  obtain ⟨b,hb,he⟩ := QH.exists_coprime_primePairSetSecond_eq_PPset z w q hq ho
  refine ⟨b,hb,?_,?_⟩
  · have hq' := (Real.log_le_iff_le_exp (by exact_mod_cast hq.pos : (0 : ℝ) < q)).mpr hup
    have h4 : log 4 ≤ 2 := (log_le_iff_le_exp (by norm_num)).mpr
      (by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
    exact (QH.log_oddM z q hz' hq.pos).trans (by nlinarith)
  · rw [he]
    unfold candidatesAP PPset
    rw [Real.sqrt_eq_rpow]

structure Picks (M : ℕ) (ε B Y z w : ℝ) (q d : ℕ) : Prop where
  rows : QH.Rows z w q d
  safeQ : safeAt (exp z) q
  safeD : safeAt (exp w) d
  checksQ : ∀ [Fact q.Prime], ∀ ξ : DirichletCharacter ℂ M,
    smallSums ε B Y q (initSeq ξ)
  checksD : ∀ [Fact d.Prime], ∀ (ξ : DirichletCharacter ℂ M) (i : Fin 2),
    smallSums ε B Y d (nextSeq q ξ i)

lemma pick_pair {ε B : ℝ} (M : ℕ) [NeZero M] (he : 0 < ε)
    (hs : ∀ K, APSelection ε B (1 / 2) K) :
    ∀ᶠ Y : ℝ in atTop, ∃ q d, Picks M ε B Y (Y ^ (ε / 5)) (Y ^ (ε / 5) * log Y ^ 2) q d := by
  have he5 : 0 < ε / 5 := by linarith
  filter_upwards [can_pick (DirichletCharacter ℂ M) (hs _),
    can_pick (DirichletCharacter ℂ M × Fin 2) (hs _), eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop he5).eventually_ge_atTop (log 16), tendsto_log_atTop.eventually_ge_atTop 2,
    log_absorb (log 8 / 4) 2 he5] with Y hP hP' hy hl h2 h8
  let z := Y ^ (ε / 5)
  let w := z * log Y ^ 2
  have hz : 0 < z := by unfold z; positivity
  have hzw : 2 * z ≤ w := by
    rw [mul_comm (2 : ℝ) z]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hz.le
  rw [Real.rpow_two] at h8
  obtain ⟨q,hq,hQ,tQ⟩ := hP (exp z) 8 3 (exp_pos _) (by decide) (by decide) (by decide)
    (by rw [log_exp]; norm_num; unfold z; linarith) (by rw [log_exp])
    (by rw [log_exp]; change z ≤ w; linarith) initSeq init_norm
  obtain ⟨hp,hm,-,hu⟩ := in_AP (exp_pos _).le hq
  have hq2 : q ≠ 2 := by omega
  obtain ⟨b,hb,hm',heq⟩ := second_ap hp hq2 hl hz.le hu w
  have hlog : log Y ^ 2 / 4 * log ((16 * oddM z q : ℕ) : ℝ) ≤ log (exp w) := by
    rw [log_exp]
    unfold w
    nlinarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg (log Y))]
  obtain ⟨d,hd,hD,tD⟩ := hP' (exp w) (16 * oddM z q) b (exp_pos _)
    (Nat.mul_pos (by decide) (oddM_pos hp)) (dvd_mul_of_dvd_left (by decide) _) hb hlog
    (by rw [log_exp]; change z ≤ w; linarith) (by rw [log_exp])
    (fun p ↦ nextSeq q p.1 p.2) (fun p ↦ next_norm hp p.1 p.2)
  rw [heq] at hd
  rw [first_ap] at hq
  exact ⟨q,d,QH.rows_of_mem z w q d hz hzw hq hd,hQ,hD,tQ,by intro _ ξ i; exact tD (ξ,i)⟩

end AuxiliaryPrimes
