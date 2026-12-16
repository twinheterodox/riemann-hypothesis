module

public import AuxiliaryPrimes.Symbols

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

variable {M : ℕ} [NeZero M]

theorem zero_average (F : ZMod M → ℂ) (a : ZMod M) (ha : IsUnit a)
    (h : F a ≠ 1) (hm : ∀ t, F (a * t) = F a * F t) :
    ∑ t : ZMod M, F t = 0 := by
  obtain ⟨u,rfl⟩ := ha
  let e : Equiv.Perm (ZMod M) :=
    ⟨fun t ↦ u.val * t,fun t ↦ (↑u⁻¹ : ZMod M) * t,
     fun t ↦ by simp [← mul_assoc],fun t ↦ by simp [← mul_assoc]⟩
  have he : F u.val * ∑ t, F t = ∑ t, F t := by
    rw [mul_sum]
    exact Fintype.sum_equiv e _ _ fun t ↦ (hm t).symm
  exact (mul_eq_zero.mp (show (F u.val - 1) * (∑ t, F t) = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr h)

theorem range_period (F : ZMod M → ℂ) (hz : ∑ t, F t = 0) :
    ∑ t ∈ range M, F ((t : ZMod M) + 1) = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) F
  rw [← hz,← h]
  refine sum_bij' (fun t _ ↦ (t : ZMod M)) (fun z _ ↦ z.val)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_range.mpr (ZMod.val_lt _))
    (fun t ht ↦ ZMod.val_natCast_of_lt (mem_range.mp ht))
    (fun z _ ↦ ZMod.natCast_zmod_val _) (fun _ _ ↦ rfl)

theorem incomplete (F : ZMod M → ℂ) (hz : ∑ t, F t = 0)
    (hb : ∀ t : ℕ, ‖F ((t : ZMod M) + 1)‖ ≤ 1) (U : ℕ) :
    ‖∑ t ∈ range U, F ((t : ZMod M) + 1)‖ ≤ M := by
  induction U using Nat.strong_induction_on with
  | ind U ih =>
    by_cases hu : U < M
    · apply (norm_sum_le _ _).trans
      have h : (∑ t ∈ range U, ‖F ((t : ZMod M)+1)‖) ≤ ∑ _t ∈ range U, (1 : ℝ) :=
        sum_le_sum fun t _ ↦ hb t
      exact h.trans (by simpa using (show (U : ℝ) ≤ M by exact_mod_cast hu.le))
    have hm : 0 < M := NeZero.pos _
    have h := ih (U-M) (by omega)
    calc
      _ = ‖∑ t ∈ range (M + (U-M)), F ((t : ZMod M)+1)‖ := by rw [Nat.add_sub_of_le (by omega : M ≤ U)]
      _ ≤ _ := by
        rw [sum_range_add,range_period F hz]
        simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using h

end AuxiliaryPrimes
