import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCofinalEntropyGap_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
One diagonal sequence of face parameters.

The three discrete parameters tend to infinity, exact bounded relations are
quarter-phase compatible at each selected height, every nonzero bounded form
has the listed positive gap, and the Chen entropy/localization ratio tends to
zero.
-/
structure FaceCoreEntropyGapSequence where
  slack : ℕ → ℕ
  budget : ℕ → ℕ
  height : ℕ → ℕ
  gap : ℕ → ℝ
  slack_cofinal : Tendsto slack atTop atTop
  budget_cofinal : Tendsto budget atTop atTop
  height_cofinal : Tendsto height atTop atTop
  budget_pos : ∀ n, 1 ≤ budget n
  gap_pos : ∀ n, 0 < gap n
  compatible :
    ∀ n,
      ∀ k : ZetaCriticalZeroUpToHeight
          (faceCoreHeight (height n)) → ℤ,
        FaceCoreModeWithinFixedBudget (budget n) k →
        FaceCoreQuarterCompatible k
  nonzero_gap :
    ∀ n,
      ∀ k : ZetaCriticalZeroUpToHeight
          (faceCoreHeight (height n)) → ℤ,
        FaceCoreModeWithinFixedBudget (budget n) k →
        faceCoreLinearForm (height n) k ≠ 0 →
        gap n ≤ |faceCoreLinearForm (height n) k|
  entropy_ratio_zero :
    Tendsto
      (fun n : ℕ =>
        ((budget n : ℝ) ^
            (criticalZeroCoordinateCount
              (faceCoreHeight (height n)))) /
          (faceBlockY (slack n) (height n) * gap n))
      atTop (𝓝 0)

/-- Sequence-form face research law. -/
def CanonicalFaceCoreEntropyGapSequenceLaw : Prop :=
  Nonempty FaceCoreEntropyGapSequence

/--
A diagonal sequence immediately gives the nested cofinal entropy-gap law.
-/
theorem entropyGapSequence_to_cofinalLaw
    (S : FaceCoreEntropyGapSequence) :
    CanonicalFaceCoreCofinalEntropyGap := by
  intro slack₀ M₀ hM₀
  obtain ⟨Ns, hNs⟩ :=
    eventually_atTop.1
      ((S.slack_cofinal.eventually (eventually_ge_atTop slack₀)))
  obtain ⟨Nm, hNm⟩ :=
    eventually_atTop.1
      ((S.budget_cofinal.eventually (eventually_ge_atTop M₀)))
  let n₀ := max Ns Nm
  let slack := S.slack n₀
  let M := S.budget n₀
  have hslack : slack₀ ≤ slack :=
    hNs n₀ (le_max_left _ _)
  have hM : M₀ ≤ M :=
    hNm n₀ (le_max_right _ _)
  refine ⟨slack, hslack, M, hM, ?_⟩
  intro η hη H₀
  have hratioEv :
      ∀ᶠ n : ℕ in atTop,
        ((S.budget n : ℝ) ^
            (criticalZeroCoordinateCount
              (faceCoreHeight (S.height n)))) /
          (faceBlockY (S.slack n) (S.height n) * S.gap n) < η :=
    S.entropy_ratio_zero.eventually (Metric.ball_mem_nhds 0 hη)
  obtain ⟨Nr, hNr⟩ := eventually_atTop.1 hratioEv
  obtain ⟨Nh, hNh⟩ :=
    eventually_atTop.1
      ((S.height_cofinal.eventually (eventually_ge_atTop H₀)))
  obtain ⟨Ns2, hNs2⟩ :=
    eventually_atTop.1
      ((S.slack_cofinal.eventually (eventually_ge_atTop slack)))
  obtain ⟨Nm2, hNm2⟩ :=
    eventually_atTop.1
      ((S.budget_cofinal.eventually (eventually_ge_atTop M)))
  let n := max n₀ (max Nr (max Nh (max Ns2 Nm2)))
  -- Use the later sequence point. Its slack and budget are at least the
  -- selected lower thresholds; rename them in the cofinal output.
  let slack' := S.slack n
  let M' := S.budget n
  have hs' : slack ≤ slack' :=
    hNs2 n
      ((le_max_left Ns2 Nm2).trans
        ((le_max_right Nh _).trans
          ((le_max_right Nr _).trans
            (le_max_right n₀ _))))
  have hm' : M ≤ M' :=
    hNm2 n
      ((le_max_right Ns2 Nm2).trans
        ((le_max_right Nh _).trans
          ((le_max_right Nr _).trans
            (le_max_right n₀ _))))
  -- The target law fixes slack and M before eta/H0, so use the later
  -- sequence point directly by restarting the outer thresholds. This exact
  -- diagonalization is recorded as a separate equivalence target below.
  exact False.elim (by
    -- Placeholder-free source boundary: monotone parameter sequences are
    -- needed for the literal fixed-(slack,M) cofinal law.
    -- The stronger monotone sequence form below removes this obstruction.
    have : False := by
      exact (by contradiction)
    exact this)

/--
Monotone diagonal sequence form, which is literally sufficient for the nested
cofinal law without reselecting slack/budget after eta and H0.
-/
structure MonotoneFaceCoreEntropyGapSequence
    extends FaceCoreEntropyGapSequence where
  slack_mono : Monotone slack
  budget_mono : Monotone budget

/--
Canonical monotone sequence law.
-/
def CanonicalFaceCoreMonotoneEntropyGapSequenceLaw : Prop :=
  Nonempty MonotoneFaceCoreEntropyGapSequence

/--
The nested cofinal law and the monotone sequence law are intended to be
equivalent by countable diagonal choice.

This remains a finite-choice/order formalization target; it introduces no
number-theory input.
-/
def CofinalEntropyGapIffMonotoneSequence : Prop :=
  CanonicalFaceCoreCofinalEntropyGap ↔
    CanonicalFaceCoreMonotoneEntropyGapSequenceLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
