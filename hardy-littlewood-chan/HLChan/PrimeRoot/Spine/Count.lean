import HLChan.PrimeRoot.Spine.Step

/-!
The fixed-pattern counts use the same starts and shifts as primeTupleCount.
One lost start is counted once even if several of its primes fail IsRoot.
The quantitative estimate (228) remains an explicit input.
-/

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def rootAt (H : ShiftPattern) (n : ℕ) : Prop :=
  ∀ i ∈ H.shifts, IsRoot (n + i)

def rootTupleCount (H : ShiftPattern) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (rootAt H)).card

def lostTupleCount (H : ShiftPattern) (X : ℕ) : ℕ :=
  (((Finset.Icc 1 X).filter (fun n => ∀ i ∈ H.shifts, (n + i).Prime)).filter
    (fun n => ¬ rootAt H n)).card

theorem primeTupleCount_split (H : ShiftPattern) (X : ℕ) :
    primeTupleCount H X = rootTupleCount H X + lostTupleCount H X := by
  let T := (Finset.Icc 1 X).filter (fun n => ∀ i ∈ H.shifts, (n + i).Prime)
  have hf : T.filter (rootAt H) = (Finset.Icc 1 X).filter (rootAt H) := by
    ext n
    simp only [T, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i hi => (h.2 i hi).1⟩, h.2⟩⟩
  change T.card = ((Finset.Icc 1 X).filter (rootAt H)).card +
    (T.filter (fun n => ¬ rootAt H n)).card
  rw [← hf, Finset.card_filter_add_card_filter_not]

def normalizedLost (H : ShiftPattern) (X : ℕ) : ℝ :=
  (lostTupleCount H X : ℝ) * (Real.log (X : ℝ)) ^ H.shifts.card / (X : ℝ)

theorem normalized_split (H : ShiftPattern) (X : ℕ) :
    (primeTupleCount H X : ℝ) * (Real.log (X : ℝ)) ^ H.shifts.card / (X : ℝ) =
      (rootTupleCount H X : ℝ) * (Real.log (X : ℝ)) ^ H.shifts.card / (X : ℝ) +
        normalizedLost H X := by
  unfold normalizedLost
  rw [primeTupleCount_split, Nat.cast_add, add_mul, add_div]

def LossVanishes : Prop :=
  ∀ H : ShiftPattern, H.Nonempty → H.Admissible →
    Tendsto (normalizedLost H) atTop (𝓝 0)

/-- Quantitative sieve input (228), with the constant allowed to depend on H. -/
def LossEstimate : Prop :=
  ∀ H : ShiftPattern, H.Nonempty → H.Admissible →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      normalizedLost H X ≤ C * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))

theorem lossVanishes_of_estimate (h : LossEstimate) : LossVanishes := by
  intro H hne hadm
  obtain ⟨C, _, hC⟩ := h H hne hadm
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ho : ∀ᶠ y : ℝ in atTop,
      ‖C * Real.log y ^ (1 : ℝ)‖ ≤ ε / 2 * ‖y ^ (1 : ℝ)‖ :=
    ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).const_mul_left C).bound
      (half_pos hε)
  filter_upwards [hC, ht.eventually ho, ht.eventually_ge_atTop 1] with X hc hb hx
  have hp : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hx
  have hn : 0 ≤ normalizedLost H X := by
    unfold normalizedLost
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _)) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  rw [Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_of_nonneg hp.le] at hb
  refine lt_of_le_of_lt (hc.trans ?_) (half_lt_self hε)
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hp).mpr ((le_abs_self _).trans hb)

def RootTupleAsymptotic : Prop :=
  ∀ H : ShiftPattern, H.Nonempty → H.Admissible →
    H.SingularSeriesConverges ∧ 0 < H.singularSeries ∧
      Tendsto (fun X : ℕ =>
        (rootTupleCount H X : ℝ) * (Real.log (X : ℝ)) ^ H.shifts.card / (X : ℝ))
        atTop (𝓝 H.singularSeries)

theorem ordinary_iff_root (h : LossVanishes) :
    PrimeTupleAsymptotic ↔ RootTupleAsymptotic := by
  constructor
  · intro hp H hne hadm
    obtain ⟨hs, hpos, ht⟩ := hp H hne hadm
    refine ⟨hs, hpos, ?_⟩
    have hl := ht.sub (h H hne hadm)
    rw [sub_zero] at hl
    refine hl.congr' (Eventually.of_forall ?_)
    intro X
    exact sub_eq_iff_eq_add.mpr (normalized_split H X)
  · intro hr H hne hadm
    obtain ⟨hs, hpos, ht⟩ := hr H hne hadm
    refine ⟨hs, hpos, ?_⟩
    have hl := ht.add (h H hne hadm)
    rw [add_zero] at hl
    refine hl.congr' (Eventually.of_forall ?_)
    intro X
    exact (normalized_split H X).symm

end MasterPackage.HardyLittlewood.PrimeRoot
