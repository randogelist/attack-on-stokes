import MMSMPhysical.LocalNative.main
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
A continuous solution branch of a quadratic equation is smooth wherever
the linearization is invertible. Continuity keeps the branch inside the
local inverse chart. No global injectivity or uniqueness is required.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace MMSMPhysical.LocalNative.Deterministic

theorem smooth_moving {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (Q : Y →L[ℝ] Y →L[ℝ] Y) (R g : (Fin d → ℝ) → Y)
    (hc : Continuous R) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ a, R a = g a + Q (R a) (R a))
    (hi : ∀ a, ∃ e : Y ≃L[ℝ] Y, ∀ y, e y = y - (Q (R a) y + Q y (R a))) :
    ContDiff ℝ ∞ R := by
  let F : Y → Y := fun y => y - Q y y
  have hs : ContDiff ℝ ∞ F := contDiff_id.sub (Q.contDiff.clm_apply contDiff_id)
  have heq (a : Fin d → ℝ) : F (R a) = g a := by
    exact sub_eq_iff_eq_add.mpr (hr a)
  rw [contDiff_iff_contDiffAt]
  intro a
  obtain ⟨e, he⟩ := hi a
  have hd : HasFDerivAt F (e : Y →L[ℝ] Y) (R a) := by
    have ee : (e : Y →L[ℝ] Y) = ContinuousLinearMap.id ℝ Y -
        ((Q (R a)).comp (ContinuousLinearMap.id ℝ Y) + Q.flip (R a)) := by
      apply ContinuousLinearMap.ext
      intro y
      exact he y
    rw [ee]
    exact (hasFDerivAt_id (R a)).sub
      (Q.hasFDerivAt.clm_apply (hasFDerivAt_id (R a)))
  have ha : ContDiffAt ℝ ∞ F (R a) := hs.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let inverse := ha.localInverse hd hn
  have hi' : ContDiffAt ℝ ∞ inverse (g a) := by
    rw [← heq a]
    exact ha.to_localInverse hd hn
  have left : ∀ᶠ y in 𝓝 (R a), inverse (F y) = y :=
    (ha.hasStrictFDerivAt' hd hn).eventually_left_inverse
  apply (hi'.comp a hg.contDiffAt).congr_of_eventuallyEq
  filter_upwards [(hc.continuousAt (x := a)).tendsto.eventually left] with b hb
  change R b = inverse (g b)
  rw [← heq b]
  exact hb.symm

end MMSMPhysical.LocalNative.Deterministic
end
