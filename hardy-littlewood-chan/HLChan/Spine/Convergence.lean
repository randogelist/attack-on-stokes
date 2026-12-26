import MasterPackage.HardyLittlewood.main

/-!
# Convergence of the Euler product for admissible shifts

Above the largest shift the killed residues are distinct. Bernoulli's
inequality bounds the local factor by one there, so the existing V33
lower defect bound controls the entire absolute defect on the tail.
-/

set_option autoImplicit false
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.AffineSingularSeriesPositivityV33

namespace MasterPackage.HardyLittlewood

private theorem shiftRoots_eq_card (H : ShiftPattern) (hadm : H.Admissible)
    {p : ℕ} (hp : p.Prime) (hlarge : H.shifts.sup (fun h => h) < p) :
    H.toAffineSystem.localRootCount p = H.toAffineSystem.forms.card := by
  classical
  apply le_antisymm (localRootCount_le_card H.toAffineSystem hadm p hp)
  rw [forms_card H]
  unfold FiniteAffineSystem.localRootCount
  let r (h : ℕ) := if h = 0 then 0 else p - h
  have hlt (h : ℕ) (hh : h ∈ H.shifts) : h < p :=
    lt_of_le_of_lt (Finset.le_sup (f := fun t : ℕ => t) hh) hlarge
  apply Finset.card_le_card_of_injOn r
  · intro h hh
    have hh' : h ∈ H.shifts := hh
    have hhp := hlt h hh'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ⟨⟨1, h⟩, ?_, ?_⟩⟩
    · dsimp [r]
      split <;> omega
    · change (⟨1, h⟩ : AffineForm) ∈
        H.shifts.image (fun a => (⟨1, a⟩ : AffineForm))
      exact Finset.mem_image.mpr ⟨h, hh', rfl⟩
    · simp only [AffineForm.eval, one_mul]
      by_cases hz : h = 0
      · simp [r, hz]
      · simp only [r, if_neg hz, Nat.sub_add_cancel hhp.le, Nat.mod_self]
  · intro h hh k hk heq
    have hhp := hlt h hh
    have hkp := hlt k hk
    dsimp [r] at heq
    split_ifs at heq <;> omega

private theorem shiftBernoulli (t : ℝ) (ht : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have h : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht)

private theorem shiftFactor_le_one (H : ShiftPattern) (hadm : H.Admissible)
    (p : ℕ) (hlarge : H.shifts.sup (fun h => h) < p) :
    H.toAffineSystem.singularFactor p ≤ 1 := by
  unfold FiniteAffineSystem.singularFactor
  by_cases hp : p.Prime
  · rw [if_pos hp, shiftRoots_eq_card H hadm hp hlarge]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have ht : 1 / (p : ℝ) < 1 := (div_lt_iff₀ hp0).2 (by linarith)
    have hb : 0 < (1 - 1 / (p : ℝ)) ^ H.toAffineSystem.forms.card :=
      pow_pos (sub_pos.mpr ht) _
    apply (div_le_iff₀ hb).2
    simpa [div_eq_mul_inv] using
      shiftBernoulli (1 / (p : ℝ)) ht.le H.toAffineSystem.forms.card
  · simp [hp]

/-- Every admissible fixed-shift pattern has a convergent Euler product. -/
theorem shiftSeries_converges (H : ShiftPattern) (hadm : H.Admissible) :
    H.SingularSeriesConverges := by
  change Multipliable H.toAffineSystem.singularFactor
  let f := H.toAffineSystem.singularFactor
  let D := (H.toAffineSystem.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ H.toAffineSystem.forms.card
  let N := H.shifts.sup (fun h => h) + 1
  have hmajor : Summable (fun n : ℕ => D / (n : ℝ) ^ 2) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using hs.mul_left D
  have hnorm : Summable (fun n : ℕ => ‖f n - 1‖) := by
    rw [← summable_nat_add_iff N] at hmajor ⊢
    refine hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    have hlarge : H.shifts.sup (fun h => h) < n + N := by
      dsimp [N]
      omega
    have hle : f (n + N) ≤ 1 := shiftFactor_le_one H hadm (n + N) hlarge
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact singularFactor_lower_defect_bound H.toAffineSystem hadm (n + N)
  have hsum : Summable (fun n : ℕ => f n - 1) := hnorm.of_norm
  have hlog : Summable (fun n : ℕ => Real.log (f n)) := by
    convert Real.summable_log_one_add_of_summable hsum using 1
    funext n
    congr 1
    ring
  exact Real.multipliable_of_summable_log
    (singularFactor_pos H.toAffineSystem hadm) hlog

end MasterPackage.HardyLittlewood
