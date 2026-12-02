import Emperor.Homeo
import Emperor.Topology
import Emperor.Forward
import SingularClosure.SmoothFourierLaplacian

/-! Equality of the Sobolev-level topology and the usual uniform smooth
topology of periodic physical fields. -/

set_option autoImplicit false

open Filter MeasureTheory SingularClosure
open scoped BigOperators ContDiff Topology

namespace Emperor

noncomputable section

local instance compactCubeForSpatialJets : CompactSpace unitCube :=
  isCompact_iff_compactSpace.mp isCompact_unitCube

def spatialJet (n : ℕ) (a : SmoothField) : CubeJet n :=
  cubeJet n a.val (contDiff_infty.mp a.property.smooth n)

@[instance_reducible] def physicalJetTopology : TopologicalSpace SmoothField :=
  cubeJetTopology (fun a : SmoothField => a.val) (fun a => a.property.smooth)

set_option backward.isDefEq.respectTransparency false in
private theorem sub_jet_le_dist (n : ℕ) (a b : SmoothField) (x : Vec) (hx : x ∈ unitCube) :
    ‖iteratedFDeriv ℝ n (a.val - b.val) x‖ ≤ dist (spatialJet n a) (spatialJet n b) := by
  rw [iteratedFDeriv_sub_apply (contDiff_infty.mp a.property.smooth n).contDiffAt
    (contDiff_infty.mp b.property.smooth n).contDiffAt]
  let y : unitCube := ⟨x, hx⟩
  change ‖(spatialJet n a) y - (spatialJet n b) y‖ ≤
    dist (spatialJet n a) (spatialJet n b)
  calc
    ‖(spatialJet n a) y - (spatialJet n b) y‖ =
        dist ((spatialJet n a) y) ((spatialJet n b) y) :=
      (dist_eq_norm ((spatialJet n a) y) ((spatialJet n b) y)).symm
    _ ≤ dist (spatialJet n a) (spatialJet n b) :=
      ContinuousMap.dist_apply_le_dist (f := spatialJet n a) (g := spatialJet n b) y

private theorem physicalCoeff_sub (a b : SmoothField) :
    datumFourierCoeff (a.val - b.val) = datumFourierCoeff a.val - datumFourierCoeff b.val := by
  have hn : datumFourierCoeff (-b.val) = -datumFourierCoeff b.val := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      (datumFourierCoeff_real_smul (-1 : ℝ) b.val)
  rw [sub_eq_add_neg, datumFourierCoeff_add _ _ a.property.smooth.continuous
    b.property.smooth.continuous.neg, hn, sub_eq_add_neg]

/-- The finite physical-jet order and constant needed to control a Sobolev level. -/
def physicalJetOrder (s : ℕ) := 2 * ((s + 2) + 2)

def physicalJetFactor (s : ℕ) : ℝ :=
  3 * 4 ^ ((s + 2) + 2) * 12 * volume.real unitCube *
    ∑' k : Frequency, (torusSobolevWeight k)⁻¹ ^ 4

theorem spatialLevels_dist_le_jets (s : ℕ) (a b : SmoothField) :
    dist (spatialLevels a s) (spatialLevels b s) ≤ physicalJetFactor s *
      (dist (spatialJet 0 a) (spatialJet 0 b) +
        dist (spatialJet (physicalJetOrder s) a) (spatialJet (physicalJetOrder s) b)) := by
  let f := a.val - b.val
  let d := spatialLevels a s - spatialLevels b s
  let B := dist (spatialJet 0 a) (spatialJet 0 b) +
    dist (spatialJet (physicalJetOrder s) a) (spatialJet (physicalJetOrder s) b)
  let S := ∑' k : Frequency, (torusSobolevWeight k)⁻¹ ^ 4
  have hS : 0 ≤ S := tsum_nonneg (fun k => pow_nonneg (inv_nonneg.mpr (torusSobolevWeight_pos k).le) _)
  have hf : ContDiff ℝ ∞ f := a.property.smooth.sub b.property.smooth
  have hp : SpatialPeriodic f := spatialPeriodic_sub a.property.periodic b.property.periodic
  have hc : d.val = datumFourierCoeff f := (physicalCoeff_sub a b).symm
  have h0 (x : Vec) (hx : x ∈ unitCube) : ‖f x‖ ≤ B := by
    have h := sub_jet_le_dist 0 a b x hx
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_add_of_nonneg_right dist_nonneg)
  have hN (x : Vec) (hx : x ∈ unitCube) : ‖iteratedFDeriv ℝ (physicalJetOrder s) f x‖ ≤ B :=
    (sub_jet_le_dist (physicalJetOrder s) a b x hx).trans (le_add_of_nonneg_left dist_nonneg)
  have hdec : smoothDatumDecayConstant (s + 2) f ≤
      (4 : ℝ) ^ ((s + 2) + 2) * (12 * (volume.real unitCube * B)) :=
    mul_le_mul_of_nonneg_left (fourierDecayConstant_le_frechetJets f hf
      (physicalJetOrder s) B h0 hN) (by positivity)
  have hn := sobolevNorm_le_weightedMoments s d (by
    rw [hc]
    exact smoothPeriodic_weightedMoments f hf hp s)
  rw [hc] at hn
  calc
    dist (spatialLevels a s) (spatialLevels b s) = ‖d‖ := dist_eq_norm _ _
    _ ≤ ∑ i : Fin 3, ∑' k : Frequency, torusSobolevWeight k ^ s * ‖datumFourierCoeff f k i‖ := hn
    _ ≤ ∑ _i : Fin 3, ((4 : ℝ) ^ ((s + 2) + 2) * (12 * (volume.real unitCube * B))) * S :=
      Finset.sum_le_sum fun i _ => (weightedMoment_le_decay f hf hp s i).trans
        (mul_le_mul_of_nonneg_right hdec hS)
    _ = physicalJetFactor s * B := by simp [physicalJetFactor, S] <;> ring

private theorem continuous_spatialLevel_of_jets {X : Type*} [TopologicalSpace X]
    (g : X → SmoothField) (hj : ∀ n, Continuous (fun x => spatialJet n (g x))) (s : ℕ) :
    Continuous (fun x => spatialLevels (g x) s) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg) (fun y => spatialLevels_dist_le_jets s (g y) (g x))
  have h : Continuous (fun y => physicalJetFactor s *
      (dist (spatialJet 0 (g y)) (spatialJet 0 (g x)) +
        dist (spatialJet (physicalJetOrder s) (g y)) (spatialJet (physicalJetOrder s) (g x)))) :=
    continuous_const.mul (((hj 0).dist continuous_const).add
      ((hj (physicalJetOrder s)).dist continuous_const))
  simpa only [dist_self, add_zero, mul_zero] using (h.continuousAt (x := x)).tendsto

/-- The canonical topology defined by physical jets equals the topology defined
by all the actual Fourier Sobolev levels. -/
theorem physicalJetTopology_eq_spatialTopology :
    physicalJetTopology = smoothFieldTopologicalSpace := by
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    letI : TopologicalSpace SmoothField := physicalJetTopology
    have hj : ∀ n, Continuous (fun a : SmoothField => spatialJet n a) :=
      (continuous_cubeJetTopology_iff (fun a : SmoothField => a.val)
        (fun a => a.property.smooth) id).1 continuous_id
    apply continuous_induced_rng.2
    exact continuous_pi fun n => continuous_spatialLevel_of_jets id hj n
  · apply continuous_id_iff_le.mp
    letI : TopologicalSpace SmoothField := smoothFieldTopologicalSpace
    apply continuous_to_cubeJetTopology_of_sobolev (fun a : SmoothField => a.val)
      (fun a => a.property.smooth) id (fun n a => spatialLevels a (n + 4))
    · intro n
      have h : Continuous spatialLevels := continuous_induced_dom
      exact (continuous_apply (n + 4)).comp h
    · intro n a
      exact smoothFourierSynthesis_datumFourierCoeff a.val a.property

end

end Emperor
