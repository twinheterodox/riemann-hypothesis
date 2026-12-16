module

public import ThreeSimplifications.Mellin

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

/-- Pairing characters requires only equality of their values and weights.
The conductors can be indexed by a dependent family. -/
def Paired : Prop :=
  ∃ e : Equiv.Perm ι, ∀ i, w (e i) = w i ∧ ∀ n : ℕ, χ (e i) n = conj (χ i n)

omit [∀ i, NeZero (d i)] in
theorem sum_real (hc : Paired d χ w) (a : ℂ) (ha : conj a = a) (x : ℝ) :
    conj (centeredSum d χ w a x) = centeredSum d χ w a x := by
  obtain ⟨e, he⟩ := hc
  have heq (i : ι) : conj (primeSum (χ i) x) = primeSum (χ (e i)) x := by
    unfold primeSum smoothedSum
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro n
    simp only [twistedMangoldt, ramp, map_mul, Complex.conj_ofReal, (he i).2 n]
  unfold centeredSum
  simp only [map_add, map_sub, map_mul, map_sum, Complex.conj_ofReal, ha, heq]
  rw [← Equiv.sum_comp e (fun i ↦ (w i : ℂ) * primeSum (χ i) x)]
  exact congrArg (fun y : ℂ ↦ y - x * (Real.log x : ℂ) + a * x)
    (Finset.sum_congr rfl fun i _ ↦ by rw [(he i).1])

theorem uncentered_real (hc : Paired d χ w) {t : ℝ} (ht : 1 < t) :
    conj (familyTransform d χ w 0 t) = familyTransform d χ w 0 t := by
  have h := (centered_mellin d χ w 0 (s := t) ht).2
  rw [← h, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have he : (x : ℂ) ^ (-(t : ℂ) - 1) = ↑(x ^ (-t - 1) : ℝ) := by
    rw [Complex.ofReal_cpow (zero_le_one.trans (mem_Ioi.mp hx).le)]
    push_cast
    rfl
  dsimp only
  rw [map_mul, he, Complex.conj_ofReal, sum_real d χ w hc 0 (map_zero _) x]

variable [DecidableEq ι] (j : ι)

/-- Reality of the centering coefficient follows by taking the right limit at one. -/
theorem center_real (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1)
    (hc : Paired d χ w) : conj (familyCenter d χ w j) = familyCenter d χ w j := by
  let a := familyCenter d χ w j
  obtain ⟨G, hg, he⟩ := centered_regular_one d χ w j hj hw hn
  have ht : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).continuousWithinAt
        (s := Ioi 1) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact show (x : ℂ) ≠ 1 by exact_mod_cast (mem_Ioi.mp hx).ne'
  let f := fun t : ℝ ↦ -((t : ℂ) - 1) * familyTransform d χ w 0 t
  have ht' : Tendsto f (𝓝[>] 1) (𝓝 a) := by
    have hg' : ContinuousAt (fun z : ℂ ↦ a - (z - 1) * G z) 1 :=
      continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt)
    have hu := hg'.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    simp only [sub_self, zero_mul, sub_zero] at hu
    apply hu.congr'
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t h ht₁
    have htne : (t : ℂ) ≠ 1 := by exact_mod_cast (mem_Ioi.mp ht₁).ne'
    have h₀ := sub_ne_zero.mpr htne
    change a - ((t : ℂ) - 1) * G t = _
    rw [← h]
    change a - ((t : ℂ) - 1) * familyTransform d χ w a t = _
    unfold f familyTransform
    rw [mul_add, mul_div_cancel₀ _ h₀, zero_div, add_zero]
    ring
  refine tendsto_nhds_unique_of_eventuallyEq
    (Complex.continuous_conj.continuousAt.tendsto.comp ht') ht' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht₁
  simp only [Function.comp_apply, f, map_mul, map_neg, map_sub, Complex.conj_ofReal, map_one,
    uncentered_real d χ w hc (mem_Ioi.mp ht₁)]

def realFamilySum (x : ℝ) : ℝ := (centeredSum d χ w (familyCenter d χ w j) x).re

theorem real_mellin (hj : d j = 1) (hw : w j = 1) (hn : ∀ i, i ≠ j → χ i ≠ 1)
    (hc : Paired d χ w) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x ↦ (realFamilySum d χ w j x : ℂ)) s
      (familyTransform d χ w (familyCenter d χ w j) s) := by
  have h := sum_real d χ w hc _ (center_real d χ w j hj hw hn hc)
  have he : (fun x ↦ (realFamilySum d χ w j x : ℂ)) =
      centeredSum d χ w (familyCenter d χ w j) :=
    funext fun x ↦ Complex.conj_eq_iff_re.mp (h x)
  rw [he]
  exact centered_mellin d χ w _ hs

end ThreeSimplifications
