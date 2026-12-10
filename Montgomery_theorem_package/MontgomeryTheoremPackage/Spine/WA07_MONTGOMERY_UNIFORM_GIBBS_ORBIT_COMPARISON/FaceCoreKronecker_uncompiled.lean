import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceFiniteScaleLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Core height for the direct positive-face Kronecker route.

Use U=T*exp(-sqrt(log T)). Then

  log U = log T - sqrt(log T),

so the discarded reciprocal-zero mass is only O((log T)^(3/2))=o(log^2 T),
while the number of core coordinates is smaller by the stretched-log factor
exp(-sqrt(log T)).
-/
def faceCoreHeight (H : ℕ) : ℝ :=
  faceHeight H /
    Real.exp (Real.sqrt (Real.log (faceHeight H)))

/--
Only logarithmically growing integer coefficients are requested on the core
zero set.  This is much weaker than the full N(T) coefficient budget in ELI.
-/
def faceCoreCoefficientBudget (H : ℕ) : ℕ :=
  Nat.ceil (1 + |Real.log (faceHeight H)|)

/-- Whether one canonical face coordinate belongs to the stretched-log core. -/
def positiveFaceCoreIndex
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) : Prop :=
  (positiveFaceWeightedPacket H).frequency i ≤ faceCoreHeight H

/-- Weighted positive-face mass carried by the core coordinates. -/
noncomputable def positiveFaceCoreMass (H : ℕ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if positiveFaceCoreIndex H i then
      (positiveFaceWeightedPacket H).weight i
    else 0

/-- Weighted positive-face mass carried by the discarded tail. -/
noncomputable def positiveFaceTailMass (H : ℕ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if positiveFaceCoreIndex H i then
      0
    else (positiveFaceWeightedPacket H).weight i

/-- Positive-face defect restricted to the core coordinates. -/
noncomputable def positiveFaceCoreDefect (H : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if positiveFaceCoreIndex H i then
      (positiveFaceWeightedPacket H).weight i *
        (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t))
    else 0

/-- Positive-face defect of the discarded tail coordinates. -/
noncomputable def positiveFaceTailDefect (H : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if positiveFaceCoreIndex H i then
      0
    else
      (positiveFaceWeightedPacket H).weight i *
        (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t))

/-- Exact mass partition into core and tail. -/
theorem positiveFace_mass_eq_core_add_tail (H : ℕ) :
    (positiveFaceWeightedPacket H).mass =
      positiveFaceCoreMass H + positiveFaceTailMass H := by
  unfold WeightedPhasePacket.mass positiveFaceCoreMass positiveFaceTailMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : positiveFaceCoreIndex H i <;> simp [hi]

/-- Exact defect partition into core and tail. -/
theorem positiveFace_defect_eq_core_add_tail
    (H : ℕ) (t : ℝ) :
    (positiveFaceWeightedPacket H).positiveDefect t =
      positiveFaceCoreDefect H t + positiveFaceTailDefect H t := by
  unfold WeightedPhasePacket.positiveDefect
    positiveFaceCoreDefect positiveFaceTailDefect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : positiveFaceCoreIndex H i <;> simp [hi]

/-- Every discarded coordinate contributes at most twice its weight. -/
theorem positiveFaceTailDefect_le_two_mass
    (H : ℕ) (t : ℝ) :
    positiveFaceTailDefect H t ≤ 2 * positiveFaceTailMass H := by
  unfold positiveFaceTailDefect positiveFaceTailMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : positiveFaceCoreIndex H i
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hw := (positiveFaceWeightedPacket H).weight_nonneg i
    have hs := Real.sin_le_one ((positiveFaceWeightedPacket H).frequency i * t)
    nlinarith

/-- The full defect is bounded by the core defect plus twice the omitted mass. -/
theorem faceCoreToFullDefectBridge
    (H : ℕ) (t : ℝ) :
    (positiveFaceWeightedPacket H).positiveDefect t ≤
      positiveFaceCoreDefect H t + 2 * positiveFaceTailMass H := by
  rw [positiveFace_defect_eq_core_add_tail]
  exact add_le_add_left (positiveFaceTailDefect_le_two_mass H t) _

/--
Classical reciprocal-zero tail estimate required by the core truncation.

This is a Riemann--von Mangoldt/partial-summation theorem-port target, not a
new Montgomery research hypothesis.
-/
def FaceCoreTailMassNegligible : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      positiveFaceTailMass H ≤
        ε * (faceLogScale H) ^ 2

/--
Safe core Effective-LI donor.

This keeps Lamzouri's full coefficient budget, but only on the stretched-log
core height U(H), and only at the one slack-specific exponent needed by WA07.
It is substantially weaker than CanonicalEffectiveLI while matching the
published MGF method without an unsupported coefficient-budget reduction.
-/
def CanonicalFaceCoreEffectiveLI : Prop :=
  ∀ slack : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        2 ≤ faceCoreHeight H →
        ∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
          (∀ s, Int.natAbs (k s) ≤
            criticalZeroCoordinateCount (faceCoreHeight H)) →
          (∃ s, k s ≠ 0) →
          C * Real.exp
              (-(Real.rpow (faceCoreHeight H)
                  (1 + faceELIEpsilon slack))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
                (k s : ℝ) * s.1.im|

/-- Eventual admissibility of the stretched-log core height. -/
def FaceCoreHeightEventuallyTwo : Prop :=
  ∃ N : ℕ, ∀ H : ℕ, N ≤ H → 2 ≤ faceCoreHeight H

/-- Full ELI restricts theoremically to the safe stretched-log core donor. -/
theorem effectiveLI_to_faceCoreEffectiveLI
    (hELI : CanonicalEffectiveLI)
    (hHeight : FaceCoreHeightEventuallyTwo) :
    CanonicalFaceCoreEffectiveLI := by
  intro slack
  obtain ⟨C, hC, hGap⟩ :=
    hELI (faceELIEpsilon slack) (faceELIEpsilon_pos slack)
  obtain ⟨N, hN⟩ := hHeight
  refine ⟨C, hC, N, ?_⟩
  intro H hH hU k hk hknz
  exact hGap (faceCoreHeight H) hU k hk hknz

/--
Safe literature-port target: Lamzouri's ELI MGF argument, applied only to the
stretched-log core, yields a core positive-face phase hit.
-/
def CoreEffectiveLIToCorePhaseHit : Prop :=
  CanonicalFaceCoreEffectiveLI →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            positiveFaceCoreDefect H t ≤
              ε * (faceLogScale H) ^ 2

/--
Core small-divisor law tailored to one fixed critical-time slack.

Only zeros up to U=T*exp(-sqrt(log T)) and coefficients of size O(log T)
occur.
The gap exponent is evaluated at the smaller core height U.
-/
def CanonicalFaceCoreLogarithmicLI : Prop :=
  ∀ slack : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        ∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
          (∀ s, Int.natAbs (k s) ≤ faceCoreCoefficientBudget H) →
          (∃ s, k s ≠ 0) →
          C * Real.exp
              (-(Real.rpow (faceCoreHeight H)
                  (1 + faceELIEpsilon slack))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
                (k s : ℝ) * s.1.im|

/--
Classical admission facts needed to restrict a stronger ELI theorem to the
stretched-log core.

Both clauses are standard zero-count consequences:
  * U(H) eventually exceeds two;
  * the logarithmic coefficient cutoff is eventually below the number of
    distinct critical-zero coordinates up to U(H).

This is theorem-port support, not a Montgomery research assumption.
-/
def FaceCoreClassicalAdmission : Prop :=
  ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
    2 ≤ faceCoreHeight H ∧
      faceCoreCoefficientBudget H ≤
        criticalZeroCoordinateCount (faceCoreHeight H)

/--
Full Lamzouri ELI implies the stretched-log core law once the classical
admission facts are supplied.
-/
theorem effectiveLI_to_faceCoreLogarithmicLI
    (hELI : CanonicalEffectiveLI)
    (hAdm : FaceCoreClassicalAdmission) :
    CanonicalFaceCoreLogarithmicLI := by
  intro slack
  obtain ⟨C, hC, hGap⟩ :=
    hELI (faceELIEpsilon slack) (faceELIEpsilon_pos slack)
  obtain ⟨N, hN⟩ := hAdm
  refine ⟨C, hC, N, ?_⟩
  intro H hH k hk hknz
  have hA := hN H hH
  apply hGap (faceCoreHeight H) hA.1 k
  · intro s
    exact (hk s).trans hA.2
  · exact hknz

/--
Direct core Kronecker phase-hit target.

This is the only nontrivial transport needed after the core small-divisor law;
it asks only for the weighted core defect, not an independent-model MGF.
-/
def CoreLogarithmicLIToCorePhaseHit : Prop :=
  CanonicalFaceCoreLogarithmicLI →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            positiveFaceCoreDefect H t ≤
              ε * (faceLogScale H) ^ 2

/--
Core phase hit plus negligible tail gives the full positive-face recurrence.
-/
def CorePhaseHitToPositiveFaceRecurrence : Prop :=
  FaceCoreTailMassNegligible →
  (∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            positiveFaceCoreDefect H t ≤
              ε * (faceLogScale H) ^ 2) →
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ H : ℕ,
        N ≤ H →
        positiveFaceActive H →
        ∃ t ∈ uIoo
            (positiveFaceRequest slack H).left
            (positiveFaceRequest slack H).right,
          (positiveFaceWeightedPacket H).positiveDefect t ≤
            ε * (faceLogScale H) ^ 2

/--
The core/full receiver is theoremic: split epsilon equally between the core
defect and twice the discarded tail mass.
-/
theorem corePhaseHit_to_positiveFaceRecurrence
    (hTail : FaceCoreTailMassNegligible)
    (hCore :
      ∀ slack : ℕ,
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ H : ℕ,
            N ≤ H →
            positiveFaceActive H →
            ∃ t ∈ uIoo
                (positiveFaceRequest slack H).left
                (positiveFaceRequest slack H).right,
              positiveFaceCoreDefect H t ≤
                ε * (faceLogScale H) ^ 2) :
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2 := by
  intro slack ε hε
  obtain ⟨Nt, hNt⟩ := hTail (ε / 4) (by linarith)
  obtain ⟨Nc, hNc⟩ := hCore slack (ε / 2) (by linarith)
  refine ⟨max Nt Nc, ?_⟩
  intro H hH hActive
  have ht := hNt H ((le_max_left Nt Nc).trans hH)
  obtain ⟨t, htmem, hc⟩ :=
    hNc H ((le_max_right Nt Nc).trans hH) hActive
  refine ⟨t, htmem, ?_⟩
  have hb := faceCoreToFullDefectBridge H t
  calc
    (positiveFaceWeightedPacket H).positiveDefect t
      ≤ positiveFaceCoreDefect H t + 2 * positiveFaceTailMass H := hb
    _ ≤
        (ε / 2) * (faceLogScale H) ^ 2 +
          2 * ((ε / 4) * (faceLogScale H) ^ 2) := by
            exact add_le_add hc (mul_le_mul_of_nonneg_left ht (by norm_num))
    _ = ε * (faceLogScale H) ^ 2 := by ring

/-- The proposition facade above is inhabited by the theoremic receiver. -/
theorem corePhaseHitToPositiveFaceRecurrence :
    CorePhaseHitToPositiveFaceRecurrence := by
  intro hTail hCore
  exact corePhaseHit_to_positiveFaceRecurrence hTail hCore


end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
