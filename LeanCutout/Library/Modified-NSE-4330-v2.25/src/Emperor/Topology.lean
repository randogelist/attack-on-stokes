import SingularClosure.SmoothEvaluation
import SingularClosure.PhysicalEnstrophy
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Uniform spatial jets of real Fourier synthesis on the period cube. -/

set_option autoImplicit false

open SingularClosure
open scoped BigOperators ContDiff NNReal Topology

namespace Emperor

noncomputable section

local instance compactCubeForSobolevJets : CompactSpace unitCube :=
  isCompact_iff_compactSpace.mp isCompact_unitCube

/-- A continuous derivative field on the period cube, with the uniform norm. -/
abbrev CubeJet (n : ℕ) := C(unitCube, Vec [×n]→L[ℝ] Vec)

def cubeJet (n : ℕ) (a : Field) (ha : ContDiff ℝ n a) : CubeJet n where
  toFun x := iteratedFDeriv ℝ n a x.val
  continuous_toFun := ha.continuous_iteratedFDeriv'.comp continuous_subtype_val

/-- The usual smooth topology given by uniform convergence of every spatial
derivative on the period cube. This definition uses only the physical field. -/
@[instance_reducible] def cubeJetTopology {S : Type*} (a : S → Field) (ha : ∀ s, ContDiff ℝ ∞ (a s)) :
    TopologicalSpace S :=
  ⨅ n : ℕ, TopologicalSpace.induced (fun s => cubeJet n (a s) (contDiff_infty.mp (ha s) n))
    inferInstance

theorem continuous_cubeJetTopology_iff {S X : Type*} [tX : TopologicalSpace X]
    (a : S → Field) (ha : ∀ s, ContDiff ℝ ∞ (a s)) (g : X → S) :
    Continuous[tX, cubeJetTopology a ha] g ↔
      ∀ n : ℕ, Continuous (fun x => cubeJet n (a (g x)) (contDiff_infty.mp (ha (g x)) n)) := by
  let jet (n : ℕ) (s : S) : CubeJet n :=
    cubeJet n (a s) (contDiff_infty.mp (ha s) n)
  change Continuous[tX, ⨅ n : ℕ, TopologicalSpace.induced (jet n) inferInstance] g ↔
    ∀ n : ℕ, Continuous (jet n ∘ g)
  constructor
  · intro h n
    exact continuous_induced_rng.mp (continuous_iInf_rng.mp h n)
  · intro h
    exact continuous_iInf_rng.mpr (fun n => continuous_induced_rng.mpr (h n))

/-- Each full derivative of synthesis has a uniform bound, linear in a single
Sobolev norm. The derivative here is the ordinary real Fréchet derivative. -/
theorem synthesis_derivative_uniform_bound (n : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : TorusSobolev (n + 4)) (x : Vec), x ∈ unitCube →
      ‖iteratedFDeriv ℝ n (smoothFourierSynthesis c.val) x‖ ≤ (C : ℝ) * ‖c‖ := by
  have h := (sobolevPhysicalEvaluation_contDiff n).continuous_iteratedFDeriv'
  obtain ⟨B, hB⟩ := isCompact_unitCube.exists_bound_of_continuousOn h.continuousOn
  refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
  intro c x hx
  have heval : (fun y : Vec => sobolevPhysicalEvaluation n y c) =
      smoothFourierSynthesis c.val := funext (fun y => sobolevPhysicalEvaluation_apply n y c)
  rw [← heval]
  calc
    _ ≤ ‖c‖ * ‖iteratedFDeriv ℝ n (sobolevPhysicalEvaluation n) x‖ :=
      norm_iteratedFDeriv_clm_apply_const (sobolevPhysicalEvaluation_contDiff n).contDiffAt le_rfl
    _ ≤ ‖c‖ * max B 0 :=
      mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem sobolevSynthesis_contDiff (n : ℕ) (c : TorusSobolev (n + 4)) :
    ContDiff ℝ n (smoothFourierSynthesis c.val) := by
  have h : ContDiff ℝ n (fun y : Vec => sobolevPhysicalEvaluation n y c) :=
    (sobolevPhysicalEvaluation_contDiff n).clm_apply contDiff_const
  simpa only [sobolevPhysicalEvaluation_apply] using h

def sobolevCubeJet (n : ℕ) (c : TorusSobolev (n + 4)) : CubeJet n :=
  cubeJet n (smoothFourierSynthesis c.val) (sobolevSynthesis_contDiff n c)

set_option backward.isDefEq.respectTransparency false in
theorem sobolevCubeJet_lipschitz (n : ℕ) :
    ∃ C : ℝ≥0, LipschitzWith C (sobolevCubeJet n) := by
  obtain ⟨C, hC⟩ := synthesis_derivative_uniform_bound n
  refine ⟨C, LipschitzWith.of_dist_le_mul ?_⟩
  intro c d
  apply (ContinuousMap.dist_le (mul_nonneg C.property dist_nonneg)).2
  intro x
  have hsub : smoothFourierSynthesis (c - d).val =
      smoothFourierSynthesis c.val - smoothFourierSynthesis d.val := by
    funext z
    change smoothFourierSynthesis (c - d).val z =
      smoothFourierSynthesis c.val z - smoothFourierSynthesis d.val z
    rw [← sobolevPhysicalEvaluation_apply n z (c - d), ← sobolevPhysicalEvaluation_apply n z c,
      ← sobolevPhysicalEvaluation_apply n z d, map_sub]
  have h := hC (c - d) x.val x.property
  rw [hsub, iteratedFDeriv_sub_apply (sobolevSynthesis_contDiff n c).contDiffAt
    (sobolevSynthesis_contDiff n d).contDiffAt] at h
  let J (u : TorusSobolev (n + 4)) :=
    iteratedFDeriv ℝ n (smoothFourierSynthesis u.val) x.val
  change dist (J c) (J d) ≤ (C : ℝ) * dist c d
  calc
    dist (J c) (J d) = ‖J c - J d‖ := dist_eq_norm (J c) (J d)
    _ ≤ (C : ℝ) * ‖c - d‖ := by
      first | exact h | with_unfolding_all exact h
    _ = (C : ℝ) * dist c d :=
      congrArg (fun t : ℝ => (C : ℝ) * t) (dist_eq_norm c d).symm

theorem sobolevCubeJet_continuous (n : ℕ) : Continuous (sobolevCubeJet n) :=
  (sobolevCubeJet_lipschitz n).choose_spec.continuous

/-- The order-s Sobolev norm is bounded by the sum of the three absolute
order-s Fourier moments. The constant is one. -/
theorem sobolevNorm_le_weightedMoments (s : ℕ) (c : TorusSobolev s)
    (hc : ∀ i : Fin 3, Summable (fun k : Frequency => torusSobolevWeight k ^ s * ‖c.val k i‖)) :
    ‖c‖ ≤ ∑ i : Fin 3, ∑' k : Frequency, torusSobolevWeight k ^ s * ‖c.val k i‖ := by
  let w (p : Fin 3 × Frequency) := torusSobolevWeight p.2 ^ s * ‖c.val p.2 p.1‖
  have hw : Summable w :=
    (summable_prod_of_nonneg (f := w) (fun p =>
      mul_nonneg (pow_nonneg (torusSobolevWeight_pos p.2).le s) (norm_nonneg _))).2
        ⟨hc, Summable.of_finite⟩
  have hsum : HasSum (w ∘ (Equiv.prodComm Frequency (Fin 3)))
      (∑ i : Fin 3, ∑' k : Frequency, torusSobolevWeight k ^ s * ‖c.val k i‖) := by
    apply (Equiv.prodComm Frequency (Fin 3)).hasSum_iff.2
    have h := hw.hasSum
    rw [hw.tsum_prod, tsum_fintype] at h
    exact h
  calc
    ‖c‖ = ‖torusSobolevRepr s c‖ := ((torusSobolevRepr s).norm_map c).symm
    _ ≤ _ := (lp.hasSum_single (by norm_num) (torusSobolevRepr s c)).norm_le_of_bounded hsum
      (fun ki => by
        rw [lp.norm_single (by norm_num)]
        exact (sobolevWeightedCoeff_norm_eq s c.val ki).le)

/-- Continuity in each Sobolev norm implies continuity in the physical smooth
topology. The coefficient maps may have any topological parameter space. -/
theorem continuous_to_cubeJetTopology_of_sobolev {S X : Type*} [tX : TopologicalSpace X]
    (a : S → Field) (ha : ∀ s, ContDiff ℝ ∞ (a s)) (g : X → S)
    (c : ∀ n : ℕ, X → TorusSobolev (n + 4)) (hc : ∀ n, Continuous (c n))
    (heval : ∀ n x, smoothFourierSynthesis (c n x).val = a (g x)) :
    Continuous[tX, cubeJetTopology a ha] g := by
  apply (continuous_cubeJetTopology_iff a ha g).2
  intro n
  have heq : (sobolevCubeJet n) ∘ c n =
      fun x => cubeJet n (a (g x)) (contDiff_infty.mp (ha (g x)) n) := by
    funext x
    apply ContinuousMap.ext
    intro z
    change iteratedFDeriv ℝ n (smoothFourierSynthesis (c n x).val) z.val =
      iteratedFDeriv ℝ n (a (g x)) z.val
    rw [heval n x]
  rw [← heq]
  exact (sobolevCubeJet_continuous n).comp (hc n)

end

end Emperor
