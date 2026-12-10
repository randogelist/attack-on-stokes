import Ramanujanse.Spine.AN02Error
import MethbokeAddon.EhrenfestObstruction.FourierL1
import MethbokeAddon.EhrenfestObstruction.ProjectedC1
import SingularClosure.PhysicalBilinear
import SingularClosure.SmoothFourierLaplacian
import SingularClosure.SmoothSixChannels
import SingularClosure.SobolevSmoothRealization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
AN02 AC07. Uniform H4 coefficient error controls the actual physical
velocity, first derivatives and Laplacian, through the H2 Fourier l1
bound. Integrate continuous polynomials in this finite-dimensional jet.
No limit of derivatives of the enstrophy curve is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped BigOperators ContDiff Topology RealInnerProductSpace

namespace Ramanujanse
noncomputable section

def an02EmbeddingConstant : ℝ := Real.sqrt latticeSobolevConstant

theorem an02EmbeddingConstant_pos : 0 < an02EmbeddingConstant :=
  Real.sqrt_pos.2 latticeSobolevConstant_pos

/-- Full smooth Fourier inversion extends the native finite H2 l1 estimate
to the actual periodic physical field, not just its finite projections. -/
theorem AN02_SMOOTH_COMPONENT_H2
    (v : Field) (hv : ContDiff ℝ ∞ v) (hp : SpatialPeriodic v)
    (c : TorusSobolev 2) (hc : c.val = datumFourierCoeff v)
    (x : Vec) (i : Fin 3) :
    |v x i| ≤ an02EmbeddingConstant * ‖c‖ := by
  have hfinite (s : Finset Frequency) :
      ∑ k ∈ s, ‖c.val k i‖ ≤ an02EmbeddingConstant * ‖c‖ :=
    finite_component_l1_le_H2_norm s c i
  have hs : Summable (fun k : Frequency => ‖c.val k i‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfinite
  have hsum : ∑' k : Frequency, ‖c.val k i‖ ≤ an02EmbeddingConstant * ‖c‖ :=
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfinite
  have hterm (k : Frequency) : ‖fourierCharacter k x * c.val k i‖ = ‖c.val k i‖ := by
    rw [norm_mul, ehrenfest_fourierCharacter_norm, one_mul]
  have hst : Summable (fun k : Frequency => ‖fourierCharacter k x * c.val k i‖) :=
    hs.congr (fun k => (hterm k).symm)
  have heq : v x i = (∑' k : Frequency, fourierCharacter k x * c.val k i).re := by
    calc
      v x i = smoothFourierSynthesis (datumFourierCoeff v) x i := by
        rw [smoothFourierSynthesis_datum_eq v hv hp]
      _ = _ := by rw [← hc] <;> rfl
  rw [heq]
  calc
    _ ≤ ‖∑' k : Frequency, fourierCharacter k x * c.val k i‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∑' k : Frequency, ‖fourierCharacter k x * c.val k i‖ :=
      norm_tsum_le_tsum_norm hst
    _ = ∑' k : Frequency, ‖c.val k i‖ := tsum_congr hterm
    _ ≤ _ := hsum

abbrev AN02Jet := (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)

def an02Jet (v : Field) (x : Vec) : AN02Jet :=
  (fun i => v x i, fun j i => coordinateDerivative v j x i, fun i => laplacian v x i)

theorem AN02_JET_NORM_H4
    (v : Field) (hv : ContDiff ℝ ∞ v) (hp : SpatialPeriodic v)
    (c : TorusSobolev 4) (hc : c.val = datumFourierCoeff v)
    (x : Vec) :
    ‖an02Jet v x‖ ≤ an02EmbeddingConstant * ‖c‖ := by
  let c2 : TorusSobolev 2 := torusSobolevLower 2 4 (by norm_num) c
  let c3 : TorusSobolev 3 := torusSobolevLower 3 4 (by norm_num) c
  have hc2 : c2.val = datumFourierCoeff v :=
    (torusSobolevLower_coeff 2 4 (by norm_num) c).trans hc
  have hc3 : c3.val = datumFourierCoeff v :=
    (torusSobolevLower_coeff 3 4 (by norm_num) c).trans hc
  have hn2 : ‖c2‖ ≤ ‖c‖ := torusSobolevLower_norm_le 2 4 (by norm_num) c
  have hn3 : ‖c3‖ ≤ ‖c‖ := torusSobolevLower_norm_le 3 4 (by norm_num) c
  have hB : 0 ≤ an02EmbeddingConstant * ‖c‖ :=
    mul_nonneg an02EmbeddingConstant_pos.le (norm_nonneg _)
  have hvb (i : Fin 3) : |v x i| ≤ an02EmbeddingConstant * ‖c‖ :=
    (AN02_SMOOTH_COMPONENT_H2 v hv hp c2 hc2 x i).trans
      (mul_le_mul_of_nonneg_left hn2 an02EmbeddingConstant_pos.le)
  have hdb (j i : Fin 3) :
      |coordinateDerivative v j x i| ≤ an02EmbeddingConstant * ‖c‖ := by
    let d := ehrenfestTorusSobolevCoordinateDerivative 2 j c3
    have hd : d.val = datumFourierCoeff (coordinateDerivative v j) := by
      change (ehrenfestTorusSobolevCoordinateDerivative 2 j c3).val = _
      rw [ehrenfestTorusSobolevCoordinateDerivative_coeff, hc3,
        datumFourierCoeff_coordinateDerivative j v hv hp]
    have hn : ‖d‖ ≤ ‖c‖ :=
      (ehrenfestTorusSobolevCoordinateDerivative_norm_le 2 j c3).trans hn3
    exact (AN02_SMOOTH_COMPONENT_H2 (coordinateDerivative v j)
      (coordinateDerivative_smooth hv j) (coordinateDerivative_spatialPeriodic j v hp)
      d hd x i).trans (mul_le_mul_of_nonneg_left hn an02EmbeddingConstant_pos.le)
  have hlb (i : Fin 3) : |laplacian v x i| ≤ an02EmbeddingConstant * ‖c‖ := by
    let d : TorusSobolev 2 := torusSobolevLaplacian 2 c
    have hd : d.val = datumFourierCoeff (laplacian v) := by
      change (torusSobolevLaplacian 2 c).val = _
      rw [torusSobolevLaplacian_coeff, hc, datumFourierCoeff_laplacian v hv hp] <;> rfl
    have hn : ‖d‖ ≤ ‖c‖ := by
      change ‖torusSobolevMultiplierLinear 2 4 (fun k => -(laplacianFrequency k : ℂ))
        1 zero_le_one (torusSobolev_laplacian_multiplier_bound 2) c‖ ≤ _
      simpa only [one_mul] using
        torusSobolevMultiplierLinear_norm_le 2 4 (fun k => -(laplacianFrequency k : ℂ))
          1 zero_le_one (torusSobolev_laplacian_multiplier_bound 2) c
    exact (AN02_SMOOTH_COMPONENT_H2 (laplacian v) (laplacian_contDiff v hv)
      (laplacian_spatialPeriodic v hp) d hd x i).trans
        (mul_le_mul_of_nonneg_left hn an02EmbeddingConstant_pos.le)
  rw [an02Jet, Prod.norm_def, Prod.norm_def]
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun i => by simpa [Real.norm_eq_abs] using hvb i)
  · apply max_le
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun j =>
        (pi_norm_le_iff_of_nonneg hB).mpr (fun i => by simpa [Real.norm_eq_abs] using hdb j i))
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun i => by simpa [Real.norm_eq_abs] using hlb i)

theorem AN02_LAPLACIAN_SUB (v w : Field)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : Vec) :
    laplacian (v - w) x = laplacian v x - laplacian w x := by
  have hd (j : Fin 3) :
      coordinateDerivative (coordinateDerivative (v - w) j) j =
        coordinateDerivative (coordinateDerivative v j) j -
          coordinateDerivative (coordinateDerivative w j) j := by
    rw [coordinateDerivative_sub_smooth hv hw,
      coordinateDerivative_sub_smooth (coordinateDerivative_smooth hv j)
        (coordinateDerivative_smooth hw j)]
  change (∑ j : Fin 3, coordinateDerivative (coordinateDerivative (v - w) j) j x) =
    (∑ j : Fin 3, coordinateDerivative (coordinateDerivative v j) j x) -
      ∑ j : Fin 3, coordinateDerivative (coordinateDerivative w j) j x
  simp only [hd, Pi.sub_apply, Finset.sum_sub_distrib]

theorem AN02_JET_SUB (v w : Field)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : Vec) :
    an02Jet (v - w) x = an02Jet v x - an02Jet w x := by
  apply Prod.ext
  · funext i
    rfl
  · apply Prod.ext
    · funext j i
      change coordinateDerivative (v - w) j x i =
        coordinateDerivative v j x i - coordinateDerivative w j x i
      rw [coordinateDerivative_sub_smooth hv hw j] <;> rfl
    · funext i
      change laplacian (v - w) x i = laplacian v x i - laplacian w x i
      rw [AN02_LAPLACIAN_SUB v w hv hw x] <;> rfl

theorem AN02_JET_CONTINUOUS (v : Field) (hv : ContDiff ℝ ∞ v) :
    Continuous (an02Jet v) := by
  unfold an02Jet
  apply Continuous.prodMk
  · exact continuous_pi (fun i => (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp hv.continuous)
  · apply Continuous.prodMk
    · exact continuous_pi (fun j => continuous_pi (fun i =>
        (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp (coordinateDerivative_smooth hv j).continuous))
    · exact continuous_pi (fun i =>
        (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp (laplacian_contDiff v hv).continuous)

def an02JetEnstrophy (z : AN02Jet) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, (z.2.1 i j) ^ 2) / 2

def an02JetProduction (z : AN02Jet) : ℝ :=
  (∑ i : Fin 3, (∑ j : Fin 3, z.1 j * z.2.1 j i) * z.2.2 i) -
    ∑ i : Fin 3, (z.2.2 i) ^ 2

theorem AN02_JET_ENSTROPHY_CONTINUOUS : Continuous an02JetEnstrophy := by
  unfold an02JetEnstrophy
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => by fun_prop))

theorem AN02_JET_PRODUCTION_CONTINUOUS : Continuous an02JetProduction := by
  unfold an02JetProduction
  apply Continuous.sub
  · exact continuous_finsetSum _ (fun i _ => by
      apply Continuous.mul
      · exact continuous_finsetSum _ (fun j _ => by fun_prop)
      · fun_prop)
  · exact continuous_finsetSum _ (fun i _ => by fun_prop)

theorem AN02_ENSTROPHY_INTEGRAL (v : Field) :
    physicalHalfEnstrophy v = ∫ x in unitCube, an02JetEnstrophy (an02Jet v x) := by
  unfold physicalHalfEnstrophy physicalDissipation
  simp only [an02JetEnstrophy, an02Jet, gradientSquareDensity, integral_div]

def an02PhysicalRate (v : Field) : ℝ := physicalEnstrophyRate 1 v / 2

theorem AN02_PRODUCTION_INTEGRAL (v : Field) (hv : ContDiff ℝ ∞ v) :
    an02PhysicalRate v = ∫ x in unitCube, an02JetProduction (an02Jet v x) := by
  have hconv : Continuous (convection v) := convection_continuous hv
  have hlap : Continuous (laplacian v) := (laplacian_contDiff v hv).continuous
  have hi : IntegrableOn (fun x => inner ℝ (convection v x) (laplacian v x)) unitCube volume :=
    (hconv.inner hlap).continuousOn.integrableOn_compact isCompact_unitCube
  have hz : IntegrableOn (fun x => ‖laplacian v x‖ ^ 2) unitCube volume :=
    (hlap.norm.pow 2).continuousOn.integrableOn_compact isCompact_unitCube
  have hpoint (x : Vec) : an02JetProduction (an02Jet v x) =
      inner ℝ (convection v x) (laplacian v x) - ‖laplacian v x‖ ^ 2 := by
    unfold an02JetProduction an02Jet
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    change (∑ i : Fin 3, (∑ j : Fin 3, v x j * coordinateDerivative v j x i) *
      laplacian v x i) - (∑ i : Fin 3, (laplacian v x i)^2) =
        (∑ i : Fin 3, laplacian v x i * convection v x i) -
          (∑ i : Fin 3, (laplacian v x i)^2)
    simp_rw [convection_component_eq_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  simp only [hpoint]
  rw [integral_sub hi hz]
  unfold an02PhysicalRate physicalEnstrophyRate physicalLaplacianSquare physicalFieldInner
  ring

/-- Integral of any continuous function of the finite-dimensional physical
jet converges uniformly on each closed smooth slab. The compact ball
contains all reference jets and all sufficiently close canonical jets. -/
theorem AN02_JET_INTEGRAL_UNIFORM
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S)
    (P : AN02Jet → ℝ) (hP : Continuous P)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      |(∫ x in unitCube, P (an02Jet ((canonicalFamily ν hν a n).velocity t) x)) -
        (∫ x in unitCube, P (an02Jet (u t) x))| < eps := by
  obtain ⟨K, hK, hKbound⟩ := initial_front_uniform_sobolev_norm ν S a.val u p H 4 T hTS
  let B : ℝ := an02EmbeddingConstant * K + 1
  let η : ℝ := eps / (2 * (volume.real unitCube + 1))
  have hm : 0 ≤ volume.real unitCube := ENNReal.toReal_nonneg
  have hη : 0 < η := by dsimp [η]; positivity
  have hηbound : volume.real unitCube * η < eps := by
    dsimp [η]
    have hd : 0 < 2 * (volume.real unitCube + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [hm, heps, mul_nonneg hm heps.le]
  let ball : Set AN02Jet := Metric.closedBall 0 B
  have hcball : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hcball.uniformContinuousOn_of_continuous hP.continuousOn) η hη
  let e : ℝ := min 1 δ / an02EmbeddingConstant
  have he : 0 < e := div_pos (lt_min zero_lt_one hδ) an02EmbeddingConstant_pos
  filter_upwards [AN02_FRONT_H4_COEFFICIENT_ERROR ν hν a S T u p H hTS e he] with n hn
  intro t ht
  let g : Field := (canonicalFamily ν hν a n).velocity t
  have htime : t ∈ Ico (0 : ℝ) S := ⟨ht.1, ht.2.trans_lt hTS⟩
  have hu := initial_front_smooth_slices ν S a.val u p H t htime
  have hg : ContDiff ℝ ∞ g :=
    finiteSynthesis_contDiff (n + 1) ((canonicalFamily ν hν a n).coeff t)
  have hgp : SpatialPeriodic g :=
    finiteSynthesis_periodic (n + 1) ((canonicalFamily ν hν a n).coeff t)
  have hdiffp : SpatialPeriodic (g - u t) := by
    intro x j
    change g (x + unitVector j) - u t (x + unitVector j) = g x - u t x
    rw [hgp x j, hu.periodic x j]
  obtain ⟨c, hc, hcn⟩ := hn t ht
  have hδclose : an02EmbeddingConstant * ‖c‖ < min 1 δ := by
    change ‖c‖ < min 1 δ / an02EmbeddingConstant at hcn
    have h := (lt_div_iff₀ an02EmbeddingConstant_pos).mp hcn
    simpa only [mul_comm] using h
  have hnorm (x : Vec) : ‖an02Jet g x - an02Jet (u t) x‖ < min 1 δ := by
    rw [← AN02_JET_SUB g (u t) hg hu.smooth x]
    exact (AN02_JET_NORM_H4 _ (hg.sub hu.smooth) hdiffp c hc x).trans_lt hδclose
  have href (x : Vec) : ‖an02Jet (u t) x‖ ≤ an02EmbeddingConstant * K := by
    exact (AN02_JET_NORM_H4 (u t) hu.smooth hu.periodic
      (initialFrontSobolev 4 ν S a.val u p H t htime)
      (initialFrontSobolev_coeff 4 ν S a.val u p H t htime) x).trans
      (mul_le_mul_of_nonneg_left (hKbound t ht) an02EmbeddingConstant_pos.le)
  have hpoint (x : Vec) : |P (an02Jet g x) - P (an02Jet (u t) x)| ≤ η := by
    have huBall : an02Jet (u t) x ∈ ball := by
      change dist (an02Jet (u t) x) 0 ≤ B
      rw [dist_zero_right]
      exact (href x).trans (by dsimp [B]; linarith)
    have hgBall : an02Jet g x ∈ ball := by
      change dist (an02Jet g x) 0 ≤ B
      rw [dist_zero_right]
      have h := norm_add_le (an02Jet g x - an02Jet (u t) x) (an02Jet (u t) x)
      rw [sub_add_cancel] at h
      have hh := (hnorm x).trans_le (min_le_left 1 δ)
      dsimp [B]
      linarith only [h, hh, href x]
    have hdist : dist (an02Jet g x) (an02Jet (u t) x) < δ := by
      rw [dist_eq_norm]
      exact (hnorm x).trans_le (min_le_right 1 δ)
    exact (by simpa only [Real.dist_eq] using (hnear _ hgBall _ huBall hdist).le)
  let f : Vec → ℝ := fun x => P (an02Jet g x)
  let k : Vec → ℝ := fun x => P (an02Jet (u t) x)
  have hf : Continuous f := hP.comp (AN02_JET_CONTINUOUS g hg)
  have hk : Continuous k := hP.comp (AN02_JET_CONTINUOUS (u t) hu.smooth)
  have hfi : IntegrableOn f unitCube volume := hf.continuousOn.integrableOn_compact isCompact_unitCube
  have hki : IntegrableOn k unitCube volume := hk.continuousOn.integrableOn_compact isCompact_unitCube
  have habs : IntegrableOn (fun x => |f x - k x|) unitCube volume :=
    (hf.sub hk).abs.continuousOn.integrableOn_compact isCompact_unitCube
  have hconst : IntegrableOn (fun _ : Vec => η) unitCube volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_unitCube
  change |(∫ x in unitCube, f x) - ∫ x in unitCube, k x| < eps
  rw [← integral_sub hfi hki]
  calc
    _ ≤ ∫ x in unitCube, |f x - k x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun x => f x - k x) (μ := volume.restrict unitCube))
    _ ≤ ∫ _x in unitCube, η := setIntegral_mono_on habs hconst isCompact_unitCube.measurableSet
      (fun x _ => hpoint x)
    _ = volume.real unitCube * η := by rw [setIntegral_const, smul_eq_mul]
    _ < eps := hηbound

theorem AN02_CANONICAL_PHYSICAL_ENSTROPHY
    (a : SmoothDatum) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    canonicalEnstrophy 1 unitViscosity_pos a n t =
      physicalHalfEnstrophy ((canonicalFamily 1 unitViscosity_pos a n).velocity t) := by
  unfold canonicalEnstrophy halfEnstrophy physicalHalfEnstrophy
  rw [(canonicalFamily 1 unitViscosity_pos a n).physicalDissipation_eq ht]

theorem AN02_CANONICAL_PHYSICAL_RATE
    (a : SmoothDatum) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    an02PhysicalRate ((canonicalFamily 1 unitViscosity_pos a n).velocity t) =
      -(coefficientLaplacianSquare (n + 1) ((canonicalFamily 1 unitViscosity_pos a n).coeff t) +
        coefficientEnstrophyNonlinearPower (n + 1) ((canonicalFamily 1 unitViscosity_pos a n).coeff t)) := by
  let g := canonicalFamily 1 unitViscosity_pos a n
  let c := g.coeff t
  have hZ : physicalLaplacianSquare (g.velocity t) = coefficientLaplacianSquare (n + 1) c :=
    finite_laplacian_integral_norm_sq (n + 1) c (g.real_symmetry t ht)
  have hP : coefficientEnstrophyNonlinearPower (n + 1) c =
      -physicalFieldInner (convection (g.velocity t)) (laplacian (g.velocity t)) :=
    coefficientEnstrophyNonlinearPower_eq_physical (n + 1) c
      (g.mode_support t ht) (g.real_symmetry t ht) (g.solenoidal t ht)
  change an02PhysicalRate (g.velocity t) =
    -(coefficientLaplacianSquare (n + 1) c + coefficientEnstrophyNonlinearPower (n + 1) c)
  unfold an02PhysicalRate physicalEnstrophyRate
  rw [hZ, hP]
  ring

theorem AN02_OBSERVABLES_UNIFORM
    (a : SmoothDatum) (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront 1 S a.val u p) (hTS : T < S)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      |canonicalEnstrophy 1 unitViscosity_pos a n t - physicalHalfEnstrophy (u t)| < eps ∧
      |an02PhysicalRate ((canonicalFamily 1 unitViscosity_pos a n).velocity t) -
        an02PhysicalRate (u t)| < eps := by
  filter_upwards [
    AN02_JET_INTEGRAL_UNIFORM 1 unitViscosity_pos a S T u p H hTS
      an02JetEnstrophy AN02_JET_ENSTROPHY_CONTINUOUS eps heps,
    AN02_JET_INTEGRAL_UNIFORM 1 unitViscosity_pos a S T u p H hTS
      an02JetProduction AN02_JET_PRODUCTION_CONTINUOUS eps heps] with n hn hr
  intro t ht
  have hu := initial_front_smooth_slices 1 S a.val u p H t ⟨ht.1, ht.2.trans_lt hTS⟩
  have hg : ContDiff ℝ ∞ ((canonicalFamily 1 unitViscosity_pos a n).velocity t) :=
    finiteSynthesis_contDiff (n + 1) ((canonicalFamily 1 unitViscosity_pos a n).coeff t)
  constructor
  · rw [AN02_CANONICAL_PHYSICAL_ENSTROPHY a n t ht.1,
      AN02_ENSTROPHY_INTEGRAL ((canonicalFamily 1 unitViscosity_pos a n).velocity t),
      AN02_ENSTROPHY_INTEGRAL (u t)]
    exact hn t ht
  · rw [AN02_PRODUCTION_INTEGRAL _ hg, AN02_PRODUCTION_INTEGRAL _ hu.smooth]
    exact hr t ht

end
end Ramanujanse
