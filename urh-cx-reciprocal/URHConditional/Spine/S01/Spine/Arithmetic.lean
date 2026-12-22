import URHConditional.Spine.S01.Spine.Full
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sufficient local conditions for the coefficient envelope. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.Full
open TheEndOfRH

/-- For each exponent there may be a different contributing norm. Every
proper base is at most the integer square root of the common argument. -/
theorem log_power_bases (a : ℕ) (ha : 2 ≤ a) :
    (∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
      if q^e = a then Real.log q else 0) ≤ (a : ℝ) := by
  let s := Nat.sqrt a
  let I := Finset.Icc 2 a
  have bound (q : ℕ) (hq : 2 ≤ q) : Real.log q ≤ (q : ℝ) / 2 := by
    have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q / (2 : ℝ) by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have row (q : ℕ) (hq : q ∈ I) :
      (∑ e ∈ Finset.Icc 1 a, if q^e = a then Real.log q else 0) ≤
        (if q = a then (a : ℝ) / 2 else 0) +
        (if q ≤ s then (s : ℝ) / 2 else 0) := by
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have h1 : (0 : ℝ) ≤ (if q = a then (a : ℝ) / 2 else 0) := by
      split <;> positivity
    have h2 : (0 : ℝ) ≤ (if q ≤ s then (s : ℝ) / 2 else 0) := by
      split <;> positivity
    by_cases h : ∃ e ∈ Finset.Icc 1 a, q^e = a
    · obtain ⟨e, he, heq⟩ := h
      rw [Finset.sum_eq_single_of_mem e he]
      · rw [if_pos heq]
        by_cases hqa : q = a
        · rw [if_pos hqa]
          exact (bound q hq2).trans (by rw [hqa] at h2 ⊢; exact le_add_of_nonneg_right h2)
        · have he2 : 2 ≤ e := by
            have he1 := (Finset.mem_Icc.mp he).1
            have hne : e ≠ 1 := fun hh => hqa (by simpa only [hh, pow_one] using heq)
            omega
          have hqs : q ≤ s := Nat.le_sqrt'.mpr
            ((pow_le_pow_right₀ (by omega : 1 ≤ q) he2).trans heq.le)
          rw [if_pos hqs]
          exact (bound q hq2).trans ((div_le_div_of_nonneg_right
            (by exact_mod_cast hqs : (q : ℝ) ≤ s) (by norm_num : (0 : ℝ) ≤ 2)).trans
            (le_add_of_nonneg_left h1))
      · intro j _ hj
        exact if_neg (fun hje => hj (Nat.pow_right_injective hq2 (hje.trans heq.symm)))
    · rw [Finset.sum_eq_zero (fun e he => if_neg (fun heq => h ⟨e, he, heq⟩))]
      exact add_nonneg h1 h2
  have hi : a ∈ I := Finset.mem_Icc.mpr ⟨ha, le_rfl⟩
  have hc : (I.filter (fun q => q ≤ s)).card ≤ s := by
    have sub : I.filter (fun q => q ≤ s) ⊆ Finset.Icc 1 s := by
      intro q hq
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hm).1, hl⟩
    exact (Finset.card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ q ∈ I, ((if q = a then (a : ℝ) / 2 else 0) +
        (if q ≤ s then (s : ℝ) / 2 else 0)) := Finset.sum_le_sum row
    _ = (a : ℝ) / 2 + ((I.filter (fun q => q ≤ s)).card : ℝ) * (s / 2 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hsingle : I.filter (fun q => q = a) = {a} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨(by rw [h]; exact hi), h⟩⟩
      rw [hsingle, Finset.sum_singleton, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (a : ℝ) / 2 + (s : ℝ) * (s / 2 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
    _ ≤ _ := by
      have hh : (s : ℝ)^2 ≤ a := by exact_mod_cast (Nat.sqrt_le' a)
      linarith

private theorem coefficient_bound (a D : ℕ) (ha : 2 ≤ a) (t : ℕ → ℕ → ℝ)
    (ht : ∀ q e : ℕ, 2 ≤ q → 1 ≤ e → |t q e| ≤ D) :
    |∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
      if q^e = a then Real.log q * t q e else 0| ≤ ((D + 1 : ℕ) : ℝ) * a := by
  calc
    _ ≤ (D : ℝ) * (∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
        if q^e = a then Real.log q else 0) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have hq' := (Finset.mem_Icc.mp hq).1
      have hlog := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast (show 1 ≤ q by omega))
      by_cases h : q^e = a
      · rw [if_pos h, if_pos h, abs_mul, abs_of_nonneg hlog, mul_comm (D : ℝ)]
        exact mul_le_mul_of_nonneg_left (ht q e hq' (Finset.mem_Icc.mp he).1) hlog
      · simp [h]
    _ ≤ (D : ℝ) * a := mul_le_mul_of_nonneg_left (log_power_bases a ha) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show D ≤ D + 1 by omega)) (by positivity)

def LocalFactors.TraceBound (L : LocalFactors) : Prop :=
  ∀ q e : ℕ, 2 ≤ q → 1 ≤ e →
    |((L.roots q).map (fun z => (z^e).re)).sum| ≤ (L.degreeBound : ℝ)

theorem LocalFactors.bound_of_trace (L : LocalFactors) (h : L.TraceBound)
    (a : ℕ) (ha : 2 ≤ a) :
    |L.coefficient a| ≤ ((L.degreeBound + 1 : ℕ) : ℝ) * a :=
  coefficient_bound a L.degreeBound ha
    (fun (q e : ℕ) => ((L.roots q).map (fun z : ℂ => Complex.re (z^e))).sum) h

private theorem sum_roots (l : List ℂ) (e : ℕ) (h : ∀ z ∈ l, ‖z‖ ≤ 1) :
    |(l.map (fun z => (z^e).re)).sum| ≤ (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz : |(z^e).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (h z (by simp))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)]
    exact (abs_add_le _ _).trans (add_le_add hz (ih (fun u hu => h u (by simp [hu]))))

/-- This convenient sufficient condition is optional. No global
temperedness hypothesis is used in the registry theorem. -/
theorem LocalFactors.trace_of_roots (L : LocalFactors)
    (lengths : ∀ q : ℕ, 2 ≤ q → (L.roots q).length ≤ L.degreeBound)
    (norms : ∀ q : ℕ, 2 ≤ q → ∀ z ∈ L.roots q, ‖z‖ ≤ 1) :
    L.TraceBound := by
  intro q e hq _
  exact (sum_roots (L.roots q) e (norms q hq)).trans (by exact_mod_cast lengths q hq)

theorem field_bound_of_places (K : Type) [Field K] [NumberField K]
    (places : ∀ q : ℕ, 2 ≤ q → primePlaces K q ≤ Module.finrank ℚ K)
    (a : ℕ) (ha : 2 ≤ a) :
    |(fieldData K).coeff a| ≤ ((fieldData K).bound : ℝ) * a := by
  have ht (q e : ℕ) (hq : 2 ≤ q) (_ : 1 ≤ e) :
      |(primePlaces K q : ℝ)| ≤ (Module.finrank ℚ K : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast places q hq
  simpa only [fieldData, mul_comm (Real.log _)] using
    (coefficient_bound a (Module.finrank ℚ K) ha (fun q _ => (primePlaces K q : ℝ)) ht)

end URHConditional.S01Core.Full
end

#print axioms URHConditional.S01Core.Full.LocalFactors.bound_of_trace
#print axioms URHConditional.S01Core.Full.LocalFactors.trace_of_roots
#print axioms URHConditional.S01Core.Full.field_bound_of_places
