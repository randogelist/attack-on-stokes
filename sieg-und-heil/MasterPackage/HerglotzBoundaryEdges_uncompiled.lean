import MasterPackage.InterpolatingSeriesBKQRHerglotzRib
import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.HerglotzBoundaryEdges_uncompiled

open SectorIdentity FiveFormulations GenuineHerglotz
open BKQRHerglotzSamplingRib InterpolatingSeriesBKQRHerglotzRib

/-! SOURCE ONLY — UNCOMPILED.
The marked BKQR values are on the real axis. Pointwise convergence in the
open upper half-plane alone does not recover them. The added condition is
a boundary approximation bound uniform over a tail of cutoff profiles.
The theorem supplies the reverse BKQR implication from genuine interior
convergence, without requiring arbitrary values on the lower half-plane.
No existence of this boundary compatibility is asserted. -/

def InteriorHerglotzAt (D : GenuineHerglotzData) (s : MasterSector) : Prop :=
  ∀ z : ℂ, z ∈ upperHalfPlane →
    Tendsto (fun r : ℕ => D.profile s r z) atTop (𝓝 (D.targetProfile s z))

/-- It is enough to approximate a marked point using one common interior point
for the target and all sufficiently late profiles, at every tolerance. -/
structure MarkedBoundaryCompatibility (D : GenuineHerglotzData) : Prop where
  approximate : ∀ (s : MasterSector) (b : ℂ), b.im = 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ (z : ℂ) (N : ℕ), z ∈ upperHalfPlane ∧
        dist z b < ε ∧
        dist (D.targetProfile s z) (D.targetProfile s b) < ε ∧
        ∀ r : ℕ, N ≤ r →
          dist (D.profile s r b) (D.profile s r z) < ε

theorem INTERIOR_LIMIT_TO_BOUNDARY_LIMIT
    (D : GenuineHerglotzData) (C : MarkedBoundaryCompatibility D)
    (s : MasterSector) (b : ℂ) (hb : b.im = 0)
    (h : InteriorHerglotzAt D s) :
    Tendsto (fun r : ℕ => D.profile s r b) atTop (𝓝 (D.targetProfile s b)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨z, N, hz, _hnear, ht, hp⟩ := C.approximate s b hb (ε / 3) (by linarith)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (h z hz)) (ε / 3) (by linarith)
  refine ⟨max N M, ?_⟩
  intro r hr
  have ha := hp r (le_trans (le_max_left N M) hr)
  have hm := hM r (le_trans (le_max_right N M) hr)
  calc
    dist (D.profile s r b) (D.targetProfile s b) ≤
        dist (D.profile s r b) (D.profile s r z) +
          dist (D.profile s r z) (D.targetProfile s b) :=
      dist_triangle _ _ _
    _ ≤ dist (D.profile s r b) (D.profile s r z) +
        (dist (D.profile s r z) (D.targetProfile s z) +
          dist (D.targetProfile s z) (D.targetProfile s b)) := by
      have htri :
          dist (D.profile s r z) (D.targetProfile s b) ≤
            dist (D.profile s r z) (D.targetProfile s z) +
              dist (D.targetProfile s z) (D.targetProfile s b) :=
        dist_triangle _ _ _
      linarith
    _ < ε := by linarith

theorem INTERIOR_HERGLOTZ_TO_BKQR_OF_BOUNDARY
    (B : BKQRData) (D : GenuineHerglotzData)
    (C : MarkedBoundaryCompatibility D)
    (I : BKQRHerglotzSamplingIdentification B D.toHerglotzData)
    (s : MasterSector) (h : InteriorHerglotzAt D s) : BKQRAt B s := by
  intro m
  constructor
  · have hb : (plusSample m).im = 0 := by simp [plusSample]
    have hre := (Complex.continuous_re.tendsto
      (D.targetProfile s (plusSample m))).comp
        (INTERIOR_LIMIT_TO_BOUNDARY_LIMIT D C s (plusSample m) hb h)
    simpa only [Function.comp_def, ← I.plusProfileRe, ← I.plusTargetRe,
      GenuineHerglotzData.toHerglotzData] using hre
  · have hb : (minusSample m).im = 0 := by simp [minusSample]
    have hre := (Complex.continuous_re.tendsto
      (D.targetProfile s (minusSample m))).comp
        (INTERIOR_LIMIT_TO_BOUNDARY_LIMIT D C s (minusSample m) hb h)
    simpa only [Function.comp_def, ← I.minusProfileRe, ← I.minusTargetRe,
      GenuineHerglotzData.toHerglotzData] using hre

/-- In the repaired reverse direction only interior convergence and boundary
compatibility are used. The existing series supplies the forward direction. -/
theorem BKQR_IFF_INTERIOR_HERGLOTZ_OF_BOUNDARY_AND_SERIES
    (B : BKQRData) (D : GenuineHerglotzData)
    (C : MarkedBoundaryCompatibility D)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B D.toHerglotzData)
    (s : MasterSector) :
    BKQRAt B s ↔ InteriorHerglotzAt D s := by
  constructor
  · intro h z hz
    exact (BKQR_AT_IFF_HERGLOTZ_AT_OF_INTERPOLATING_SERIES
      B D.toHerglotzData S s).mp h z
  · exact INTERIOR_HERGLOTZ_TO_BKQR_OF_BOUNDARY
      B D C S.toSamplingIdentification s

end MasterPackage.HerglotzBoundaryEdges_uncompiled
