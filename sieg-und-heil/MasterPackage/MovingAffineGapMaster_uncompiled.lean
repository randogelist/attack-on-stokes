import MasterPackage.SlowUniformDiagonal_uncompiled
import MasterPackage.AffineMixedCountAsymptotics_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.MovingAffineGapMaster

open ChallengerDefinitions ArithmeticSpecialisations AffineCorrelationSectorGPRib
open AffinePrimePowerStrippingV31 AffinePrimePowerNativeBoundV32
open AffineSingularSeriesConvergenceV34 AffineMixedCountAsymptotics
open AffineDyadicAbundance_uncompiled SlowUniformDiagonal

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
One growing task budget controls raw affine correlation, actual prime-only
affine mass, and actual unweighted consecutive-prime gap counts.
The affine systems are ordered by the existing injective Encodable code;
positive even gaps are ordered by their numerical size. The resulting
existential uniform criterion is equivalent to the full fixed-system
normalized affine correlation law, not an unconditional proof of it.
The same budget gives shrinking relative weighted windows.
-/

def affineRawPrefix (S : FiniteAffineSystem) (X : ℕ) : ℝ :=
  S.weightedCorrelation X / (X : ℝ)

def affinePrimePrefix (S : FiniteAffineSystem) (X : ℕ) : ℝ :=
  affinePrimePatternMass S 1 X / (X : ℝ)

def consecutiveGapPrefix (d X : ℕ) : ℝ :=
  (consecutiveGapCount d X : ℝ) * (Real.log (X : ℝ))^2 / (X : ℝ)

def affineRelativeError (f : FiniteAffineSystem → ℕ → ℝ) (m X : ℕ) : ℝ :=
  match decodedCorrelationSystem m with
  | none => 0
  | some S =>
      if S.Eligible then (f S X - S.singularSeries) / S.singularSeries else 0

def gapRelativeError (d X : ℕ) : ℝ :=
  if 0 < d ∧ 2 ∣ d then
    (consecutiveGapPrefix d X - (pairPattern d).singularSeries) /
      (pairPattern d).singularSeries
  else 0

theorem relative_error_tendsto_iff (f : ℕ → ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    Tendsto (fun X : ℕ => (f X - σ) / σ) atTop (𝓝 0) ↔
      Tendsto f atTop (𝓝 σ) := by
  constructor
  · intro h
    have hm := h.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ) atTop (𝓝 σ))
    have ha := hm.add (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ) atTop (𝓝 σ))
    have he : (fun X : ℕ => (f X - σ) / σ * σ + σ) = f := by
      funext X
      field_simp [hσ] <;> ring
    simpa only [he, zero_mul, zero_add] using ha
  · intro h
    have hh := (h.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ) atTop (𝓝 σ))).div
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => σ) atTop (𝓝 σ)) hσ
    simpa only [sub_self, zero_div] using hh

theorem affine_relative_error_zero
    (f : FiniteAffineSystem → ℕ → ℝ)
    (h : ∀ S : FiniteAffineSystem, S.Eligible →
      Tendsto (f S) atTop (𝓝 S.singularSeries)) (m : ℕ) :
    Tendsto (affineRelativeError f m) atTop (𝓝 (0 : ℝ)) := by
  classical
  cases hd : decodedCorrelationSystem m with
  | none =>
    simpa [affineRelativeError, hd] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | some S =>
    by_cases he : S.Eligible
    · have hσ := (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S he).2
      have ht := (relative_error_tendsto_iff (f S) S.singularSeries hσ.ne').mpr
        (h S he)
      simpa [affineRelativeError, hd, he] using ht
    · simpa [affineRelativeError, hd, he] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem gap_relative_error_zero (h : AffineNormalizedCorrelationSector)
    (d : ℕ) : Tendsto (gapRelativeError d) atTop (𝓝 (0 : ℝ)) := by
  classical
  by_cases hd : 0 < d ∧ 2 ∣ d
  · obtain ⟨hσ,hlim⟩ := CONSECUTIVE_GAP_POSITIVE_COUNT_ASYMPTOTIC h d hd.1 hd.2
    have hf : Tendsto (consecutiveGapPrefix d) atTop
        (𝓝 (pairPattern d).singularSeries) := hlim
    have ht := (relative_error_tendsto_iff (consecutiveGapPrefix d)
      (pairPattern d).singularSeries hσ.ne').mpr hf
    simpa [gapRelativeError, hd] using ht
  · simpa [gapRelativeError, hd] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

def movingMasterError (m X : ℕ) : ℝ :=
  |affineRelativeError affineRawPrefix m X| +
    |affineRelativeError affinePrimePrefix m X| +
    |gapRelativeError m X|

theorem movingMasterError_nonneg (m X : ℕ) :
    0 ≤ movingMasterError m X := by
  unfold movingMasterError
  positivity

theorem movingMasterError_bounds (m X : ℕ) :
    |affineRelativeError affineRawPrefix m X| ≤ movingMasterError m X ∧
    |affineRelativeError affinePrimePrefix m X| ≤ movingMasterError m X ∧
    |gapRelativeError m X| ≤ movingMasterError m X := by
  unfold movingMasterError
  constructor
  · linarith [abs_nonneg (affineRelativeError affinePrimePrefix m X),
      abs_nonneg (gapRelativeError m X)]
  · constructor
    · linarith [abs_nonneg (affineRelativeError affineRawPrefix m X),
        abs_nonneg (gapRelativeError m X)]
    · linarith [abs_nonneg (affineRelativeError affineRawPrefix m X),
        abs_nonneg (affineRelativeError affinePrimePrefix m X)]

/-- All three relative errors converge for each fixed task. -/
theorem movingMasterError_pointwise_zero (h : AffineNormalizedCorrelationSector) :
    ∀ m : ℕ, Tendsto (movingMasterError m) atTop (𝓝 (0 : ℝ)) := by
  intro m
  have hRaw := affine_relative_error_zero affineRawPrefix h m
  have hPrime := affine_relative_error_zero affinePrimePrefix
    (fun S he => primePatternMass_normalized_limit S he.2.1 (h S he)) m
  have hGap := gap_relative_error_zero h m
  simpa [movingMasterError] using (hRaw.abs.add hPrime.abs).add hGap.abs

/-- Raw affine correlation is recovered from the growing uniform criterion.
Thus the extra count/window consequences do not strengthen its root. -/
theorem AFFINE_CORRELATION_IFF_MOVING_MASTER :
    AffineNormalizedCorrelationSector ↔
      ∃ B : ℕ → ℕ, SlowUniform movingMasterError B := by
  constructor
  · intro h
    exact POINTWISE_ZERO_TO_SLOW_UNIFORM movingMasterError
      (movingMasterError_pointwise_zero h)
  · rintro ⟨B,hB⟩
    have hlim := SLOW_UNIFORM_TO_POINTWISE_ZERO movingMasterError B hB
    intro S he
    let m := affineCorrelationTaskCode S
    have hσ := (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S he).2
    have hRel : Tendsto (affineRelativeError affineRawPrefix m)
        atTop (𝓝 (0 : ℝ)) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp (hlim m)) ε hε
      refine ⟨N, fun X hX => ?_⟩
      have h := hN X hX
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (movingMasterError_nonneg m X)] at h
      rw [Real.dist_eq, sub_zero]
      exact ((movingMasterError_bounds m X).1).trans_lt h
    have hRaw : Tendsto
        (fun X : ℕ => (affineRawPrefix S X - S.singularSeries) / S.singularSeries)
        atTop (𝓝 (0 : ℝ)) := by
      simpa [m, affineRelativeError, he] using hRel
    exact (relative_error_tendsto_iff (affineRawPrefix S)
      S.singularSeries hσ.ne').mp hRaw

/-- Convert a bound on normalized relative error into an absolute
bound at the original normalization. -/
theorem abs_error_of_relative_bound (v σ e : ℝ) (hσ : 0 < σ)
    (h : |(v-σ)/σ| ≤ e) : |v-σ| ≤ σ*e := by
  rw [abs_div, abs_of_pos hσ] at h
  simpa only [mul_comm] using (div_le_iff₀ hσ).mp h

theorem affine_prime_prefix_bound (B : ℕ → ℕ)
    (hB : SlowUniform movingMasterError B) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
      ∀ S : FiniteAffineSystem, S.Eligible →
        affineCorrelationTaskCode S ≤ B X →
        |affinePrimePrefix S Y - S.singularSeries| ≤
          S.singularSeries * stageError (B X) := by
  filter_upwards [hB.2.2.2] with X hX
  intro Y hXY S he hm
  let m := affineCorrelationTaskCode S
  have hu := hX Y hXY m hm
  rw [abs_of_nonneg (movingMasterError_nonneg m Y)] at hu
  have hRel := (movingMasterError_bounds m Y).2.1.trans hu
  have h' : |(affinePrimePrefix S Y-S.singularSeries)/S.singularSeries| ≤
      stageError (B X) := by
    simpa [m, affineRelativeError, he] using hRel
  exact abs_error_of_relative_bound _ _ _
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S he).2 h'

/-- Uniform ordinary consecutive-gap asymptotics over all even gaps
not exceeding the same unbounded moving budget. -/
theorem MOVING_MASTER_TO_UNIFORM_CONSECUTIVE_GAPS
    (B : ℕ → ℕ) (hB : SlowUniform movingMasterError B) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
      ∀ d : ℕ, 0 < d → 2 ∣ d → d ≤ B X →
        |consecutiveGapPrefix d Y - (pairPattern d).singularSeries| ≤
          (pairPattern d).singularSeries * stageError (B X) := by
  filter_upwards [hB.2.2.2] with X hX
  intro Y hXY d hd he hdB
  have hu := hX Y hXY d hdB
  rw [abs_of_nonneg (movingMasterError_nonneg d Y)] at hu
  have hr := (movingMasterError_bounds d Y).2.2.trans hu
  have hr' : |(consecutiveGapPrefix d Y-(pairPattern d).singularSeries) /
      (pairPattern d).singularSeries| ≤ stageError (B X) := by
    simpa [gapRelativeError, hd, he] using hr
  have hne : (pairPattern d).Nonempty := by
    simp [pairPattern, ShiftPattern.Nonempty]
  have hσ := (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE _
    (shiftPattern_eligible _ hne (ExactPrimeWordEdges.even_pair_admissible d he))).2
  exact abs_error_of_relative_bound _ _ _ hσ hr'

/-- Elementary endpoint subtraction: the error from two normalized
prefix estimates is bounded by the sum of their absolute budgets. -/
theorem window_error_of_prefix_bounds
    (pX pY x y σ e : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hX : |pX/x-σ| ≤ σ*e) (hY : |pY/y-σ| ≤ σ*e) :
    |(pY-pX)-σ*(y-x)| ≤ σ*e*(x+y) := by
  have hPX : |pX-σ*x| ≤ σ*e*x := by
    calc
      _ = |(pX/x-σ)*x| := by
        congr 1
        field_simp [hx.ne'] <;> ring
      _ = |pX/x-σ|*x := by rw [abs_mul, abs_of_pos hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hx.le
  have hPY : |pY-σ*y| ≤ σ*e*y := by
    calc
      _ = |(pY/y-σ)*y| := by
        congr 1
        field_simp [hy.ne'] <;> ring
      _ = |pY/y-σ|*y := by rw [abs_mul, abs_of_pos hy]
      _ ≤ _ := mul_le_mul_of_nonneg_right hY hy.le
  calc
    _ = |(pY-σ*y)-(pX-σ*x)| := by congr 1; ring
    _ ≤ |pY-σ*y| + |pX-σ*x| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (pY-σ*y) (-(pX-σ*x)))
    _ ≤ σ*e*y + σ*e*x := add_le_add hPY hPX
    _ = _ := by ring

/-- A moving window whose length is at least Y/(B(X)+1) inherits a
relative error at most 2/(B(X)+1). This is an existential shrinking-window
scale, not a prescribed power-saving short-interval result. -/
theorem MOVING_MASTER_TO_SHRINKING_RELATIVE_WINDOWS
    (B : ℕ → ℕ) (hB : SlowUniform movingMasterError B) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
      (Y : ℝ)/((B X : ℝ)+1) ≤ (Y : ℝ)-(X : ℝ) →
      ∀ S : FiniteAffineSystem, S.Eligible →
        affineCorrelationTaskCode S ≤ B X →
        |affinePrimePatternMass S (X+1) Y -
          S.singularSeries*((Y : ℝ)-(X : ℝ))| ≤
          (2/((B X : ℝ)+1))*S.singularSeries*((Y : ℝ)-(X : ℝ)) := by
  filter_upwards [affine_prime_prefix_bound B hB,
    eventually_ge_atTop (1 : ℕ)] with X hX hX1
  intro Y hXY hRel S he hm
  let σ := S.singularSeries
  let s : ℝ := (B X : ℝ)+1
  let e := stageError (B X)
  have hσ : 0 < σ :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S he).2
  have hs : 0 < s := by dsimp [s]; positivity
  have he' : 0 ≤ e := (stageError_pos _).le
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hxy : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hPX := hX X le_rfl S he hm
  have hPY := hX Y hXY S he hm
  have hErr := window_error_of_prefix_bounds
    (affinePrimePatternMass S 1 X) (affinePrimePatternMass S 1 Y)
    (X : ℝ) (Y : ℝ) σ e hx hy hPX hPY
  have hSplit := primePatternMass_split S X Y hXY
  have hWindow : affinePrimePatternMass S 1 Y - affinePrimePatternMass S 1 X =
      affinePrimePatternMass S (X+1) Y := by linarith
  rw [hWindow] at hErr
  have hYle : (Y : ℝ) ≤ ((Y : ℝ)-(X : ℝ))*s :=
    (div_le_iff₀ hs).mp hRel
  calc
    _ ≤ σ*e*((X : ℝ)+(Y : ℝ)) := hErr
    _ ≤ σ*e*(2*(Y : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hσ.le he')
    _ ≤ σ*e*(2*(((Y : ℝ)-(X : ℝ))*s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYle (by norm_num))
        (mul_nonneg hσ.le he')
    _ = _ := by
      dsimp [e, stageError, s, σ]
      field_simp [show ((B X : ℝ)+1) ≠ 0 by positivity] <;> ring

/-- Direct root from the literal affine GP coordinate. -/
theorem LITERAL_AFFINE_GP_IFF_MOVING_MASTER :
    GPTraceMomentRib.GPTraceMomentAt affineCorrelationTraceData
      .affineCorrelation ↔ ∃ B : ℕ → ℕ, SlowUniform movingMasterError B :=
  AFFINE_CORRELATION_SECTOR_IFF_TRACE.symm.trans AFFINE_CORRELATION_IFF_MOVING_MASTER

#print axioms AFFINE_CORRELATION_IFF_MOVING_MASTER
#print axioms MOVING_MASTER_TO_UNIFORM_CONSECUTIVE_GAPS
#print axioms MOVING_MASTER_TO_SHRINKING_RELATIVE_WINDOWS
#print axioms LITERAL_AFFINE_GP_IFF_MOVING_MASTER

end MasterPackage.MovingAffineGapMaster
