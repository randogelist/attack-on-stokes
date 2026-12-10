import Ramanujanse.Spine.AN02Physical
import Ramanujanse.Spine.AnalyticalExclusion

/-!
AN02 AC08--AC09: uniform continuity of the exact rational drift on a
compact scalar box bounded away from its pole, then literal root
assembly. The target has no conjectural hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory SingularClosure
open RamanujansPackage MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped Topology ENNReal

namespace Ramanujanse
noncomputable section

def an02ScalarProduction (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  b * z.2 / (b + z.1) ^ 2

theorem AN02_SCALAR_PRODUCTION_CONTINUOUS_ON (b : ℝ) (hb : 0 < b) :
    ContinuousOn (an02ScalarProduction b) {z : ℝ × ℝ | 0 ≤ z.1} := by
  unfold an02ScalarProduction
  apply ContinuousOn.div
  · exact (continuous_const.mul continuous_snd).continuousOn
  · exact ((continuous_const.add continuous_fst).pow 2).continuousOn
  · intro z hz
    have hz0 : 0 ≤ z.1 := hz
    exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg hb hz0))

theorem AN02_CANONICAL_DRIFT_IDENTITY
    (a : SmoothDatum) (n : ℕ) (t b : ℝ) (ht : 0 ≤ t) (hb : 0 < b) :
    canonicalDrift 1 unitViscosity_pos a b n t =
      -an02ScalarProduction b
        (canonicalEnstrophy 1 unitViscosity_pos a n t,
          an02PhysicalRate ((canonicalFamily 1 unitViscosity_pos a n).velocity t)) := by
  rw [AN02_CANONICAL_PHYSICAL_RATE a n t ht]
  let c := (canonicalFamily 1 unitViscosity_pos a n).coeff t
  have he : 0 ≤ halfEnstrophy (n + 1) c := halfEnstrophy_nonneg _ _
  have hden : 0 < 1 + halfEnstrophy (n + 1) c / b := reciprocal_denominator_pos b hb _ _
  have hbden : 0 < b + halfEnstrophy (n + 1) c := add_pos_of_pos_of_nonneg hb he
  change (1 * coefficientLaplacianSquare (n + 1) c + coefficientEnstrophyNonlinearPower (n + 1) c) /
    (b * (1 + halfEnstrophy (n + 1) c / b) ^ 2) =
      -(b * (-(coefficientLaplacianSquare (n + 1) c +
        coefficientEnstrophyNonlinearPower (n + 1) c)) /
          (b + halfEnstrophy (n + 1) c) ^ 2)
  field_simp [hb.ne', hden.ne', hbden.ne'] <;> ring

theorem AN02_REFERENCE_OBSERVABLE_CONTINUOUS
    (a : SmoothDatum) (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront 1 S a.val u p) (hTS : T < S) :
    ContinuousOn (fun t => (physicalHalfEnstrophy (u t), an02PhysicalRate (u t)))
      (Icc (0 : ℝ) T) := by
  apply ContinuousOn.prodMk
  · exact (initial_physicalDissipation_continuousOn_Icc u S H.velocity_smooth T hTS).div_const 2
  · exact (initial_physicalEnstrophyRate_continuousOn_Icc 1 u S H.velocity_smooth T hTS).div_const 2

theorem SMOOTH_SLAB_CALIBRATION : SmoothSlabCalibration := by
  unfold SmoothSlabCalibration
  intro a S u p H T hT hTS b eps hb heps
  let q : ℝ → ℝ × ℝ := fun t => (physicalHalfEnstrophy (u t), an02PhysicalRate (u t))
  let qN : ℕ → ℝ → ℝ × ℝ := fun n t =>
    (canonicalEnstrophy 1 unitViscosity_pos a n t,
      an02PhysicalRate ((canonicalFamily 1 unitViscosity_pos a n).velocity t))
  have hq : ContinuousOn q (Icc (0 : ℝ) T) :=
    AN02_REFERENCE_OBSERVABLE_CONTINUOUS a S T u p H hTS
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn hq
  let B : ℝ := max 1 M + 1
  let K : Set (ℝ × ℝ) := Metric.closedBall 0 B ∩ {z | 0 ≤ z.1}
  have hclosed : IsClosed ({z : ℝ × ℝ | 0 ≤ z.1}) :=
    isClosed_le continuous_const continuous_fst
  have hcompact : IsCompact K := (isCompact_closedBall _ _).inter_right hclosed
  have hcont : ContinuousOn (an02ScalarProduction b) K :=
    (AN02_SCALAR_PRODUCTION_CONTINUOUS_ON b hb).mono (fun z hz => hz.2)
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hcont) eps heps
  let e : ℝ := min eps (min 1 δ)
  have he : 0 < e := lt_min heps (lt_min zero_lt_one hδ)
  have hev := AN02_OBSERVABLES_UNIFORM a S T u p H hTS e he
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, ?_⟩
  intro n hn t ht
  obtain ⟨heclose, hrclose⟩ := hn₀ n hn t ht
  have hdist : dist (qN n t) (q t) < e := by
    change max (dist (canonicalEnstrophy 1 unitViscosity_pos a n t)
      (physicalHalfEnstrophy (u t)))
      (dist (an02PhysicalRate ((canonicalFamily 1 unitViscosity_pos a n).velocity t))
        (an02PhysicalRate (u t))) < e
    simpa only [Real.dist_eq, max_lt_iff] using And.intro heclose hrclose
  have hdist1 : dist (qN n t) (q t) < 1 :=
    hdist.trans_le ((min_le_right eps _).trans (min_le_left 1 δ))
  have hdistδ : dist (qN n t) (q t) < δ :=
    hdist.trans_le ((min_le_right eps _).trans (min_le_right 1 δ))
  have hqK : q t ∈ K := by
    refine ⟨?_, physicalHalfEnstrophy_nonneg (u t)⟩
    change dist (q t) 0 ≤ B
    rw [dist_zero_right]
    exact (hM t ht).trans (by dsimp [B]; linarith [le_max_right (1 : ℝ) M])
  have hqNK : qN n t ∈ K := by
    refine ⟨?_, canonical_enstrophy_nonneg 1 unitViscosity_pos a n t⟩
    change dist (qN n t) 0 ≤ B
    rw [dist_zero_right]
    have hh := norm_add_le (qN n t - q t) (q t)
    rw [sub_add_cancel] at hh
    rw [dist_eq_norm] at hdist1
    dsimp [B]
    linarith only [hh, hdist1, hM t ht, le_max_right (1 : ℝ) M]
  have hprod := hnear (qN n t) hqNK (q t) hqK hdistδ
  rw [Real.dist_eq] at hprod
  refine ⟨heclose.trans_le (min_le_left eps _), ?_⟩
  rw [AN02_CANONICAL_DRIFT_IDENTITY a n t b ht.1 hb]
  change |-(an02ScalarProduction b (qN n t)) + an02ScalarProduction b (q t)| < eps
  rw [show -(an02ScalarProduction b (qN n t)) + an02ScalarProduction b (q t) =
      -(an02ScalarProduction b (qN n t) - an02ScalarProduction b (q t)) by ring, abs_neg]
  exact hprod

theorem RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB_CALIBRATED
    (F : RSFamily) (hExcl : AnalyticalExclusion F) :
    RAMANUJAN_1_4 F → StoppedCommutatorBound 1 :=
  RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB F SMOOTH_SLAB_CALIBRATION hExcl

theorem RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CALIBRATED
    (F : RSFamily) (hExcl : AnalyticalExclusion F) :
    RAMANUJAN_1_4 F → ∃ nu : ℝ, 0 < nu ∧ StoppedCommutatorBound nu :=
  RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CONDITIONAL F SMOOTH_SLAB_CALIBRATION hExcl

end
end Ramanujanse
