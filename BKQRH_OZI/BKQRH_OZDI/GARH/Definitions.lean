import BKQRH_OZDI.Spine.FourierCertificate
import BKQRH_OZI.RHRamanujan.Literature.Spine.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.GARH

open BKQRH_OZDI.FourierCertificate
open BKQ
open BKQ.RHRamanujan
open BKQ.RHRamanujan.Literature

universe u v w

/-- Local component: native all-place generalized Ramanujan together
with the native BKQRH arithmetic hypothesis. -/
noncomputable def localDefect (A : AutomorphicGRCInterface.{u,v,w}) : ℝ := by
  classical
  exact if CX_GRC A ∧ CX_BKQRH then 0 else 1

/-- Global component: the existing finite Fourier energy criterion. -/
noncomputable def globalDefect (S : Finset Probe) (K N : ℕ) : ℝ := by
  classical
  exact if energy S (fun P => mean (value P / (K : ℂ)) N) < 1
    then 0 else 1

/-- Unified nonnegative local-global defect. -/
def unifiedDefect (A : AutomorphicGRCInterface.{u,v,w})
    (S : Finset Probe) (K N : ℕ) : ℝ :=
  localDefect A + globalDefect S K N

/-- GARH: one conjectural assertion with local automorphic and
global finite-Fourier projections. -/
def CX_GARH (A : AutomorphicGRCInterface.{u,v,w}) : Prop :=
  ∀ S : Finset Probe,
    S.Nonempty →
    (∀ P ∈ S, P ≠ 0) →
    ∃ K N : ℕ, K ≠ 0 ∧ N ≠ 0 ∧
      unifiedDefect A S K N = 0

end BKQRH_OZDI.GARH
