import BUGEAUD_DURAND.PrimeLowerSupport
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Prime-only transport of the existing verified ArithmeticSchedule donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.

 Local finite arithmetic occupancy -> actual infinite hit schedule.
The only research input is cofinal local reduced-rational collision
control. All probabilities, gap choices and Hausdorff consequences
are constructed from that input. Source-only PreLean. -/
namespace BugeaudDurand.PrimeArithmeticSchedule

open Set MeasureTheory
open scoped ENNReal
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.PrimeHitSeed
open BugeaudDurand.WeightedFlow BugeaudDurand.PrimeLowerSupport

open BugeaudDurand.PrimeHitSandwich

noncomputable section

/-- Finite data at a prescribed parent depth. All constraints concern
integer hit counts and the numerical shell/depth scale. -/
structure ArithmeticStage (t u K : ℝ) (h Qmin r : ℕ) where
  q : ℕ
  m : ℕ
  strictDepth : h < m
  shellMin : Qmin ≤ q
  depthMin : h+r ≤ m
  scale : (3 : ℝ)*cylinderRadius m < (2*(q : ℝ))^(-t)
  localBound : ∀ w : Word h,
    LocalCollisionEstimate strictDepth.le (primeHitMultiplicity q 2) w u K

/-- WX-B3, expressed solely in finite arithmetic terms. Requiring
cofinal depth and shell cutoffs lets us select a common stage for all
parent prefixes, with arbitrarily large separation between stages. -/
def CofinalOccupancy (t u K : ℝ) : Prop :=
  ∀ h Qmin r : ℕ, Nonempty (ArithmeticStage t u K h Qmin r)

/-- A fixed natural separation absorbs the constant for all parent depths.
This is a numerical consequence of positive exponent slack, not WX. -/
theorem BD_exists_depth_slack (u v K : ℝ) (hvu : v < u) :
    ∃ r : ℕ, ∀ h m : ℕ, h+r ≤ m →
      K ≤ weight h m (u-v) := by
  have hc : 0 < (u-v)*Real.log 3 :=
    mul_pos (sub_pos.mpr hvu) (Real.log_pos (by norm_num))
  have hM : 0 < max (1:ℝ) K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨r, hr⟩ := exists_nat_gt (Real.log (max 1 K) / ((u-v)*Real.log 3))
  refine ⟨r,?_⟩
  intro h m hm
  have hr' : Real.log (max 1 K) ≤ (r:ℝ)*((u-v)*Real.log 3) :=
    ((div_lt_iff₀ hc).mp hr).le
  have hnat : r ≤ m-h := by omega
  have hcast : (r:ℝ) ≤ ((m-h:ℕ):ℝ) := by exact_mod_cast hnat
  have hex : Real.log (max 1 K) ≤ Real.log 3 * ((u-v)*((m-h:ℕ):ℝ)) := by
    calc
      _ ≤ (r:ℝ)*((u-v)*Real.log 3) := hr'
      _ ≤ ((m-h:ℕ):ℝ)*((u-v)*Real.log 3) :=
        mul_le_mul_of_nonneg_right hcast hc.le
      _ = _ := by ring
  calc
    K ≤ max 1 K := le_max_right _ _
    _ = Real.exp (Real.log (max 1 K)) := (Real.exp_log hM).symm
    _ ≤ Real.exp (Real.log 3 * ((u-v)*((m-h:ℕ):ℝ))) :=
      Real.exp_le_exp.mpr hex
    _ = weight h m (u-v) := by
      unfold weight
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]

variable {t u K : ℝ} (A : CofinalOccupancy t u K) (r : ℕ)

def pick (h L : ℕ) : ArithmeticStage t u K h L r :=
  Classical.choice (A h L r)

/-- State records the current depth and the minimum next denominator. -/
def states : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 =>
      let old := states j
      let S := pick A r old.1 old.2
      (S.m,2*S.q)

def chosenStage (j : ℕ) :
    ArithmeticStage t u K (states A r j).1 (states A r j).2 r :=
  pick A r (states A r j).1 (states A r j).2

theorem BD_state_next (j : ℕ) :
    states A r (j+1) = ((chosenStage A r j).m,2*(chosenStage A r j).q) := rfl

theorem BD_state_min_positive (j : ℕ) : 0 < (states A r j).2 := by
  induction j with
  | zero => norm_num [states]
  | succ j ih =>
    rw [BD_state_next]
    have h := ih.trans_le (chosenStage A r j).shellMin
    omega

theorem BD_state_depth_strict : StrictMono (fun j => (states A r j).1) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [BD_state_next]
  exact (chosenStage A r j).strictDepth

/-- The probability alphabet is instantiated by the selected literal
integer hits. No assumed existence of a measure or limit law. -/
def schedule : HitSchedule where
  depth := fun j => (states A r j).1
  shell := fun j => (chosenStage A r j).q
  c := 2
  depth_zero := rfl
  depth_strict := BD_state_depth_strict A r
  occupancy := by
    intro j w
    exact ((chosenStage A r j).localBound w).1

theorem BD_schedule_shell_positive (j : ℕ) :
    0 < (schedule A r).shell j :=
  (BD_state_min_positive A r j).trans_le (chosenStage A r j).shellMin

theorem BD_schedule_shell_gap (j : ℕ) :
    2*(schedule A r).shell j ≤ (schedule A r).shell (j+1) := by
  change 2*(chosenStage A r j).q ≤ (chosenStage A r (j+1)).q
  exact (chosenStage A r (j+1)).shellMin

theorem BD_schedule_scale (j : ℕ) :
    (((schedule A r).c : ℝ)+1)*cylinderRadius ((schedule A r).depth (j+1)) <
      (2*((schedule A r).shell j : ℝ))^(-t) := by
  simpa [schedule,BD_state_next,show (2:ℝ)+1 = 3 by norm_num] using (chosenStage A r j).scale

theorem BD_schedule_local (j : ℕ) (w : Word ((schedule A r).depth j)) :
    LocalCollisionEstimate (stepLE (schedule A r) j)
      (primeHitMultiplicity ((schedule A r).shell j) (schedule A r).c) w u K :=
  (chosenStage A r j).localBound w

theorem BD_schedule_depth_slack (v : ℝ)
    (hr : ∀ h m : ℕ, h+r ≤ m → K ≤ weight h m (u-v)) (j : ℕ) :
    K ≤ weight ((schedule A r).depth j) ((schedule A r).depth (j+1)) (u-v) :=
  hr _ _ (chosenStage A r j).depthMin

/-- The finite occupancy estimate alone gives the lower branch at every
positive s strictly below its controlled exponent u (s ≤ 1).
No lower-dimensional inequality is assumed. -/
theorem BD_lower_from_cofinal_occupancy (A : CofinalOccupancy t u K)
    (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hsu : s < u) (ht : 0 < t)
    (hK : 0 ≤ K) :
    ENNReal.ofReal s ≤ dimH (approximationSet t) := by
  let v : ℝ := (s+u)/2
  have hsv : s < v := by dsimp [v]; linarith
  have hvu : v < u := by dsimp [v]; linarith
  obtain ⟨r,hr⟩ := BD_exists_depth_slack u v K hvu
  exact BD_lower_from_schedule (schedule A r) s u v K t hs hs1 hsv hvu.le hK ht
    (BD_schedule_shell_positive A r) (BD_schedule_shell_gap A r)
    (BD_schedule_scale A r) (BD_schedule_local A r)
    (BD_schedule_depth_slack A r v hr)

#print axioms BD_exists_depth_slack
#print axioms BD_schedule_local
#print axioms BD_schedule_depth_slack
#print axioms BD_lower_from_cofinal_occupancy

end
end BugeaudDurand.PrimeArithmeticSchedule
