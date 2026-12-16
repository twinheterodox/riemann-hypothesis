module

public import ThreeSimplifications.Twist
public import ThreeSimplifications.LogIntegral
public import ThreeSimplifications.Center

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set DirichletCharacter

/-- Absolute convergence and evaluation in the sign convention of the paper. -/
def HasMellin (f : ℝ → ℂ) (s v : ℂ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * f x) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) * f x) = v

namespace HasMellin
variable {f g : ℝ → ℂ} {s u v : ℂ}

theorem add (hf : HasMellin f s u) (hg : HasMellin g s v) :
    HasMellin (fun x ↦ f x + g x) s (u + v) := by
  simp only [HasMellin, mul_add]
  exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : HasMellin f s u) (hg : HasMellin g s v) :
    HasMellin (fun x ↦ f x - g x) s (u - v) := by
  simp only [HasMellin, mul_sub]
  exact ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem scale (a : ℂ) (hf : HasMellin f s u) :
    HasMellin (fun x ↦ a * f x) s (a * u) := by
  unfold HasMellin
  simp_rw [mul_left_comm ((_ : ℂ) ^ (-s - 1)) a]
  exact ⟨hf.1.const_mul a, by rw [integral_const_mul, hf.2]⟩

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℂ} {V : ι → ℂ}
    (h : ∀ i, HasMellin (F i) s (V i)) :
    HasMellin (fun x ↦ ∑ i, F i x) s (∑ i, V i) := by
  simp only [HasMellin, Finset.mul_sum]
  have hi := fun i (_ : i ∈ Finset.univ) ↦ (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).2

end HasMellin

theorem linear_transform {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x : ℝ ↦ (x : ℂ)) s (1 / (s - 1)) := by
  have he : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * x)
      (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (Ioi 1) := by
    intro x hx
    have h := (zero_lt_one.trans (mem_Ioi.mp hx)).ne'
    simpa only [sub_add_cancel, Complex.cpow_one] using
      (Complex.cpow_add (-s - 1) 1 (Complex.ofReal_ne_zero.mpr h)).symm
  have h : (-s).re < -1 := by simpa using hs
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr
    (integrableOn_Ioi_cpow_of_lt h zero_lt_one), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_cpow_of_lt h zero_lt_one]
  rw [Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]

theorem logarithmic_transform {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x : ℝ ↦ (x : ℂ) * Real.log x) s (1 / (s - 1) ^ 2) := by
  have he : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * (x * (Real.log x : ℂ)))
      (fun x : ℝ ↦ (x : ℂ) ^ (1 - s - 1) * Real.log x) (Ioi 1) := by
    intro x hx
    have h := (zero_lt_one.trans (mem_Ioi.mp hx)).ne'
    dsimp
    rw [← mul_assoc, show 1 - s - 1 = -s - 1 + 1 by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h), Complex.cpow_one]
  have ht := log_integral (z := 1 - s) (by simpa using hs)
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr ht.1, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, ht.2, show 1 - s = -(s - 1) by ring, neg_sq]

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

/-- The centered character sum before passage to real parts. -/
def centeredSum (a : ℂ) (x : ℝ) : ℂ :=
  (∑ i, (w i : ℂ) * primeSum (χ i) x) - x * (Real.log x : ℂ) + a * x

theorem centered_mellin (a : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (centeredSum d χ w a) s (familyTransform d χ w a s) := by
  have ht (i : ι) : HasMellin (primeSum (χ i)) s
      (logDeriv (LFunction (χ i)) s / (s * (1 - s))) := prime_transform _ hs
  have hsum := HasMellin.sum (fun i ↦ (ht i).scale (w i))
  simp only [← mul_div_assoc, ← Finset.sum_div] at hsum
  have he := (hsum.sub (logarithmic_transform hs)).add ((linear_transform hs).scale a)
  rw [← mul_div_assoc, mul_one] at he
  exact he

end ThreeSimplifications
