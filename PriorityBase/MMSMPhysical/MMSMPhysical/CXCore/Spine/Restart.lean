import MMSMPhysical.Spine.Flow
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-!
P04. A restart estimate at the physical charge scale suffices for calibration.
If the maximal lifetime is finite, each successive half of the remaining
time contributes at least c / 4 to the unscaled action. The argument uses
superadditivity of the lower integral and requires no time measurability input.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

/-- The constant can depend on the dimension, domain and viscosity. -/
def CriticalRestart (F : Flow i ν) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a : Data i) (s δ : ℝ), 0 ≤ s →
    ENNReal.ofReal s < F.lifetime a → 0 < δ →
    F.evolution.criticalNorm a s ^ 4 < ENNReal.ofReal (c / δ) →
    ENNReal.ofReal (s + δ) ≤ F.lifetime a

private def massTo (f : ℝ → ℝ≥0∞) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ s : ℝ, (Iio b).indicator f s

private theorem massTo_le (f : ℝ → ℝ≥0∞) (b : ℝ) :
    massTo f b ≤ ∫⁻ s : ℝ, f s := by
  unfold massTo
  apply lintegral_mono
  intro s
  change (Iio b).indicator f s ≤ f s
  by_cases hs : s ∈ Iio b
  · simp only [Set.indicator_of_mem hs, le_refl]
  · rw [Set.indicator_of_notMem hs]
    exact bot_le

private theorem massTo_add (f : ℝ → ℝ≥0∞) {b m : ℝ} (hbm : b < m) (k : ℝ≥0∞)
    (lower : ∀ s ∈ Ico b m, k ≤ f s) :
    massTo f b + k * ENNReal.ofReal (m - b) ≤ massTo f m := by
  have he : (∫⁻ s : ℝ, (Ico b m).indicator (fun _ => k) s) =
      k * ENNReal.ofReal (m - b) := by
    rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
  unfold massTo
  rw [← he]
  refine (le_lintegral_add (μ := volume) ((Iio b).indicator f)
    ((Ico b m).indicator (fun _ => k))).trans (lintegral_mono ?_)
  intro s
  change (Iio b).indicator f s + (Ico b m).indicator (fun _ => k) s ≤
    (Iio m).indicator f s
  by_cases hs : s ∈ Iio b
  · have hsm : s ∈ Iio m := lt_trans (show s < b from hs) hbm
    have hno : s ∉ Ico b m := fun h => (not_lt_of_ge h.1) hs
    simp only [Set.indicator_of_mem hs, Set.indicator_of_notMem hno, Set.indicator_of_mem hsm,
      add_zero, le_refl]
  · rw [Set.indicator_of_notMem hs, zero_add]
    by_cases h : s ∈ Ico b m
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show s ∈ Iio m from h.2)]
      exact lower s h
    · rw [Set.indicator_of_notMem h]
      exact bot_le

private theorem infinite_of_terminal (f : ℝ → ℝ≥0∞) {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (lower : ∀ b : ℝ, 0 ≤ b → b < T → ∀ s ∈ Ico b T,
      ENNReal.ofReal (c / (2 * (T - b))) ≤ f s) :
    (∫⁻ s : ℝ, f s) = ∞ := by
  have many (k : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ b < T ∧
      ENNReal.ofReal ((k : ℝ) * (c / 4)) ≤ massTo f b := by
    induction k with
    | zero =>
      refine ⟨0, le_rfl, hT, ?_⟩
      rw [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
    | succ k ih =>
      obtain ⟨b, hb, hbt, hk⟩ := ih
      let m := (b + T) / 2
      have hbm : b < m := by dsimp [m]; linarith only [hbt]
      have hmt : m < T := by dsimp [m]; linarith only [hbt]
      have hd : 0 < 2 * (T - b) := by linarith only [hbt]
      have harea : c / (2 * (T - b)) * (m - b) = c / 4 := by
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff hd.ne').mpr
        dsimp [m]
        ring
      have step := massTo_add f hbm (ENNReal.ofReal (c / (2 * (T - b))))
        (fun s hs => lower b hb hbt s ⟨hs.1, hs.2.trans hmt⟩)
      rw [← ENNReal.ofReal_mul (div_pos hc hd).le, harea] at step
      refine ⟨m, hb.trans hbm.le, hmt, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ENNReal.ofReal_add_le.trans ((add_le_add hk le_rfl).trans step)
  by_contra hf
  have hc' : 0 < c / 4 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((∫⁻ s : ℝ, f s).toReal / (c / 4))
  obtain ⟨b, _, _, hb⟩ := many k
  have hle := (ENNReal.ofReal_le_iff_le_toReal hf).mp (hb.trans (massTo_le f b))
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hc').mp hk)

private theorem survives_of_restart (F : Flow i ν) (hr : CriticalRestart F)
    (n : ℕ) (a : Data i) (hf : F.evolution.action ν n a ≠ ∞) :
    a ∈ F.evolution.survives n := by
  classical
  obtain ⟨c, hc, restart⟩ := hr
  by_contra h
  change ¬ ((n + 1 : ℕ) : ℝ≥0∞) < F.lifetime a at h
  have hend : F.lifetime a ≤ ((n + 1 : ℕ) : ℝ≥0∞) := le_of_not_gt h
  have hfin : F.lifetime a ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_lt_top _).ne hend
  let T := (F.lifetime a).toReal
  have hT : 0 < T := ENNReal.toReal_pos (F.positive a).ne' hfin
  let f : ℝ → ℝ≥0∞ := fun s =>
    if F.evolution.active n a s then F.evolution.criticalNorm a s ^ 4 else 0
  change ((ENNReal.ofReal ν.val) ^ 3)⁻¹ * (∫⁻ s : ℝ, f s) ≠ ∞ at hf
  have hf' : (∫⁻ s : ℝ, f s) < ∞ := ENNReal.lt_top_of_mul_ne_top_right hf
    (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  apply hf'.ne
  apply infinite_of_terminal f hT hc
  intro b hb hbt s hs
  have hs0 : 0 ≤ s := hb.trans hs.1
  have hsτ : ENNReal.ofReal s < F.lifetime a :=
    (ENNReal.ofReal_lt_iff_lt_toReal hs0 hfin).mpr hs.2
  have hsn : s < ((n + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_lt_natCast (Nat.succ_ne_zero n)).mp (hsτ.trans_le hend)
  have ha : F.evolution.active n a s := ⟨hs0, hsn, hsτ⟩
  change _ ≤ (if F.evolution.active n a s then F.evolution.criticalNorm a s ^ 4 else 0)
  rw [if_pos ha]
  by_contra hlow
  have hd : 0 < 2 * (T - b) := by linarith only [hbt]
  have hstep := restart a s _ hs0 hsτ hd (lt_of_not_ge hlow)
  have hle : s + 2 * (T - b) ≤ T := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hstep
  linarith only [hs.1, hbt, hle]

private theorem finite_of_survival (F : Flow i ν) (n : ℕ) (a : Data i)
    (ha : a ∈ F.evolution.survives n) : F.evolution.action ν n a ≠ ∞ := by
  classical
  let t : ℝ := ((n + 1 : ℕ) : ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hl : ENNReal.ofReal t < F.lifetime a := by
    unfold t
    rw [ENNReal.ofReal_natCast]
    exact ha
  obtain ⟨B, hB, hbound⟩ := F.compact_charge a t ht hl
  unfold Evolution.action
  apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero 3
    (ENNReal.ofReal_ne_zero_iff.mpr ν.property)))
  have hdom : (∫⁻ s : ℝ, (Ico 0 t).indicator (fun _ => B ^ 2) s) ≠ ∞ := by
    rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hB.ne) ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hdom (lintegral_mono ?_)
  intro s
  change (if F.evolution.active n a s then F.evolution.criticalNorm a s ^ 4 else 0) ≤
    (Ico 0 t).indicator (fun _ => B ^ 2) s
  by_cases hs : F.evolution.active n a s
  · have hst : s ∈ Ico 0 t := ⟨hs.1, hs.2.1⟩
    rw [if_pos hs, Set.indicator_of_mem hst, F.critical_fourth]
    exact ENNReal.pow_le_pow_left (hbound s ⟨hst.1, hst.2.le⟩)
  · rw [if_neg hs]
    exact bot_le

/-- Finite physical action is equivalent to strict survival, also when the
finite maximal lifetime coincides with the integer horizon. -/
theorem restart_calibrated (F : Flow i ν) (hr : CriticalRestart F) :
    F.evolution.Calibrated ν :=
  fun n a => ⟨survives_of_restart F hr n a, finite_of_survival F n a⟩

end MMSMPhysical.CXCore
end
