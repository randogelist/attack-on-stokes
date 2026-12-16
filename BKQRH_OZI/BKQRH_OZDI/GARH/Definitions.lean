import BKQRH_OZDI.AutomorphicRH.Admission
import BKQ.RHRamanujan.Literature.Spine.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.GARH

open BKQRH_OZDI.AutomorphicRH
open BKQ
open BKQ
open BKQ.RHRamanujan.Literature

universe u v w

/-- Local defect: failure of the native generalized Ramanujan input. -/
noncomputable def localDefect
    (A : AutomorphicGRCInterface.{u,v,w}) : ℝ := by
  classical
  exact if CX_GRC A then 0 else 1

/-- Global defect: failure of the working BKQR automorphic RH input. -/
noncomputable def globalDefect : ℝ := by
  classical
  exact if RH_BKQR_AUTO then 0 else 1

/-- One local-global defect whose zero set is exactly GR and RH_BKQR_AUTO. -/
def unifiedDefect (A : AutomorphicGRCInterface.{u,v,w}) : ℝ :=
  localDefect A + globalDefect

/-- Unified generalized automorphic Ramanujan-Riemann hypothesis. -/
def CX_GARH (A : AutomorphicGRCInterface.{u,v,w}) : Prop :=
  unifiedDefect A = 0

end BKQRH_OZDI.GARH
