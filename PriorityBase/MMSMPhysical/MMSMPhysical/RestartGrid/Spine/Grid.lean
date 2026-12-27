import MMSMPhysical.RestartGrid.Spine.Survival
import MMSMPhysical.CXCore.Spine.Mild

/-!
Finite samples of the physical charge on a uniform grid. A quiet sample
extends the front by two steps, so the next sample is strictly preterminal.
The same margin handles breakdown exactly at the horizon.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace MMSMPhysical.RestartGrid
open CXCore

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} (F : Flow i ν)

def step (n k : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)

theorem step_pos (n k : ℕ) : 0 < step n k := by
  unfold step
  positivity

theorem step_mul (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * step n k = ((n + 1 : ℕ) : ℝ) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [step, mul_comm, div_mul_cancel₀ _ hk]

def alarm (c : ℝ) (n k j : ℕ) : Set (Data i) :=
  {a | ENNReal.ofReal ((j : ℝ) * step n k) < F.lifetime a ∧
    ENNReal.ofReal (c / (2 * step n k)) ≤ charge i (F.velocity a ((j : ℝ) * step n k)) ^ 2}

def flagged (c : ℝ) (n k : ℕ) : Set (Data i) :=
  ⋃ j ∈ Finset.range (k + 1), alarm F c n k j

/-- The actual one-step implication at a specified positive constant. -/
def RestartAt (c : ℝ) : Prop :=
  ∀ (a : Data i) (s δ : ℝ), 0 ≤ s → ENNReal.ofReal s < F.lifetime a →
    0 < δ → F.evolution.criticalNorm a s ^ 4 < ENNReal.ofReal (c / δ) →
    ENNReal.ofReal (s + δ) ≤ F.lifetime a

/-- Keep the mild solver's explicit scale in every grid threshold. -/
theorem mild_bound (M : Mild F) : RestartAt F (1 / (256 * M.K)) := by
  intro a s δ hs hpre hδ hsmall
  obtain ⟨x, hx, he⟩ := small_mild_solution (M.heat δ (F.velocity a s)) (M.Q δ)
    (M.small a s δ hs hpre hδ hsmall)
  obtain ⟨u, p, hu⟩ := M.extend a s δ hs hpre hδ x hx he
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact (F.front a).1.maximal (s + δ) u p (add_pos_of_nonneg_of_pos hs hδ) hu
  | wholeSpace => exact (F.front a).1.maximal (ENNReal.ofReal (s + δ)) u p hu

theorem loss_subset_alarm (c : ℝ) (bound : RestartAt F c) (n k j : ℕ) :
    alive F ((j : ℝ) * step n k) \ alive F (((j+1 : ℕ) : ℝ) * step n k) ⊆
      alarm F c n k j := by
  intro a ha
  have hs := step_pos n k
  refine ⟨ha.1, ?_⟩
  rw [← F.critical_fourth]
  apply le_of_not_gt
  intro hlow
  have he := bound a ((j : ℝ) * step n k) (2 * step n k)
    (mul_nonneg (Nat.cast_nonneg _) hs.le) ha.1 (by positivity) hlow
  apply ha.2
  change ENNReal.ofReal (((j+1 : ℕ) : ℝ) * step n k) < F.lifetime a
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hs.le)).mpr ?_) he
  rw [Nat.cast_succ, add_mul, one_mul]
  linarith only [hs]

theorem failure_subset_of_bound (c : ℝ) (bound : RestartAt F c) (n k : ℕ) :
    (F.evolution.survives n)ᶜ ⊆ flagged F c n k := by
  intro a ha
  by_contra hquiet
  unfold flagged at hquiet
  have safe (j : ℕ) (hj : j ≤ k + 1) :
      a ∈ alive F ((j : ℝ) * step n k) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, zero_mul, alive_nonpos F 0 le_rfl]
      exact mem_univ _
    | succ j ih =>
      have hj' : j < k + 1 := hj
      by_contra hstop
      have hh : a ∈ alarm F c n k j :=
        loss_subset_alarm F c bound n k j ⟨ih hj'.le, hstop⟩
      exact hquiet (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj', hh⟩⟩)
  have hend := safe (k + 1) le_rfl
  change ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * step n k) < F.lifetime a at hend
  rw [step_mul, ENNReal.ofReal_natCast] at hend
  exact ha hend

theorem eventually_clear {c : ℝ} (hc : 0 < c) (n : ℕ) {a : Data i}
    (ha : a ∈ F.evolution.survives n) :
    ∀ᶠ k in Filter.atTop, a ∉ flagged F c n k := by
  let H := ((n + 1 : ℕ) : ℝ)
  have hl : ENNReal.ofReal H < F.lifetime a := by
    unfold H
    rw [ENNReal.ofReal_natCast]
    exact ha
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨B, hB, hbound⟩ := F.compact_charge a H hH hl
  let C := (B ^ 2).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (2 * H) / c)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hs := step_pos n k
  have hsize : C * (2 * H) < ((k + 1 : ℕ) : ℝ) * c :=
    (div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr (hk.trans (Nat.le_succ k))))
  have hcut : C < c / (2 * step n k) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * step n k), step,
      ← mul_div_assoc, ← mul_div_assoc,
      div_lt_iff₀ (by positivity : 0 < ((k + 1 : ℕ) : ℝ))]
    exact hsize.trans_eq (mul_comm _ _)
  intro halarm
  unfold flagged at halarm
  obtain ⟨j, hj⟩ := mem_iUnion.mp halarm
  obtain ⟨hj', _, hhigh⟩ := mem_iUnion.mp hj
  have ht : (j : ℝ) * step n k ≤ H :=
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hj').le) hs.le).trans_eq (step_mul n k)
  have hb := hbound ((j : ℝ) * step n k) ⟨mul_nonneg (Nat.cast_nonneg _) hs.le, ht⟩
  have hbad : ENNReal.ofReal (c / (2 * step n k)) ≤ B ^ 2 :=
    hhigh.trans (ENNReal.pow_le_pow_left hb)
  exact (not_le_of_gt hcut)
    ((ENNReal.ofReal_le_iff_le_toReal (ENNReal.pow_ne_top hB.ne)).mp hbad)

end MMSMPhysical.RestartGrid
end
