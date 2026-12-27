import MMSMPhysical.CXCore.main
import EmporerAllDimensions.Spine.DomainReduction
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Separating real observations on the two native data spaces

Periodic observations read the real Emporer sequence. On whole space,
the scalar Schwartz components are evaluated at arbitrary spatial points.
Only continuity in the datum is used here.
-/

noncomputable section
open BTierLeanTreeMirror EmporerAllDimensions
open AttackOnStokes.Bridges.DomainFrechetIsomorphism
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.EmporerLink

def ProbeIndex : MMSM.Case → Type
  | (_, .torus) => ℕ
  | (d, .wholeSpace) => Fin d.val × V d.val

/-- At level zero the weighted ℓ¹ coordinates are the original slots. -/
private def periodicCoordinate (d : {n : ℕ // 2 ≤ n}) (k : ℕ) :
    Data (d, .torus) →L[ℝ] ℝ := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  let T : Data (d, .torus) ≃L[ℝ] rapidSpace :=
    DomainReduction.torusRapid d.val d.property
  have hi : Topology.IsInducing rapidLevel := ⟨rfl⟩
  have h0 : Continuous (fun a : Data (d, .torus) => rapidLevel (T a) 0) :=
    (continuous_apply 0).comp (hi.continuous.comp T.continuous)
  have hk : Continuous (fun a : Data (d, .torus) => rapidWeight 0 k • (T a).val k) :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).continuous.comp h0
  have hc : Continuous (fun a : Data (d, .torus) => (T a).val k) := by
    simpa only [rapidWeight, pow_zero, one_smul] using hk
  exact { toLinearMap := (LinearMap.proj k).comp (rapidSpace.subtype.comp T.toLinearMap)
          cont := hc }

/-- Point evaluation is continuous through the bounded continuous
function realization of each scalar Schwartz component. -/
private def wholeCoordinate (d : {n : ℕ // 2 ≤ n}) (j : Fin d.val × V d.val) :
    Data (d, .wholeSpace) →L[ℝ] ℝ :=
  ((BoundedContinuousFunction.evalCLM ℝ j.2).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (V d.val) ℝ)).comp
      (SchwartzCurl.component j.1)

def emporerProbe : ∀ i : MMSM.Case, ProbeIndex i → Data i →L[ℝ] ℝ
  | (d, .torus) => periodicCoordinate d
  | (d, .wholeSpace) => wholeCoordinate d

theorem emporer_separates (i : MMSM.Case) (a b : Data i) (h : a ≠ b) :
    ∃ j, emporerProbe i j a ≠ emporerProbe i j b := by
  by_contra hn
  apply h
  have he (j : ProbeIndex i) : emporerProbe i j a = emporerProbe i j b :=
    Classical.byContradiction fun hj => hn ⟨j, hj⟩
  rcases i with ⟨d, o⟩
  cases o with
  | torus =>
    letI : TopologicalSpace rapidSpace := rapidTopology
    let T : Data (d, .torus) ≃L[ℝ] rapidSpace :=
      DomainReduction.torusRapid d.val d.property
    apply T.injective
    apply Subtype.ext
    funext k
    exact he k
  | wholeSpace =>
    change (show WholeCore d.val from a) = (show WholeCore d.val from b)
    apply SchwartzSplit.field_ext
    intro k
    apply DFunLike.ext
    intro x
    exact he (k, x)

end MMSMPhysical.EmporerLink
end
