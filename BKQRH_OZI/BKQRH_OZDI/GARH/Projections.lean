import BKQRH_OZDI.GARH.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.GARH

open BKQRH_OZDI.AutomorphicRH
open BKQ
open BKQ
open BKQ.RHRamanujan.Literature

universe u v w

theorem unifiedDefect_zero_iff
    (A : AutomorphicGRCInterface.{u,v,w}) :
    unifiedDefect A = 0 ↔
      CX_GRC A ∧ RH_BKQR_AUTO := by
  unfold unifiedDefect localDefect globalDefect
  by_cases hGR : CX_GRC A <;>
    by_cases hRH : RH_BKQR_AUTO <;>
    simp [hGR, hRH]

theorem GARH_implies_GR
    (A : AutomorphicGRCInterface.{u,v,w})
    (h : CX_GARH A) : CX_GRC A :=
  (unifiedDefect_zero_iff A).mp h |>.1

theorem GARH_implies_RH_BKQR_AUTO
    (A : AutomorphicGRCInterface.{u,v,w})
    (h : CX_GARH A) : RH_BKQR_AUTO :=
  (unifiedDefect_zero_iff A).mp h |>.2

theorem GR_and_RH_BKQR_AUTO_implies_GARH
    (A : AutomorphicGRCInterface.{u,v,w})
    (hGR : CX_GRC A) (hRH : RH_BKQR_AUTO) :
    CX_GARH A :=
  (unifiedDefect_zero_iff A).mpr ⟨hGR, hRH⟩

theorem GARH_iff_GR_and_RH_BKQR_AUTO
    (A : AutomorphicGRCInterface.{u,v,w}) :
    CX_GARH A ↔ CX_GRC A ∧ RH_BKQR_AUTO := by
  constructor
  · intro h
    exact ⟨GARH_implies_GR A h, GARH_implies_RH_BKQR_AUTO A h⟩
  · rintro ⟨hGR, hRH⟩
    exact GR_and_RH_BKQR_AUTO_implies_GARH A hGR hRH

end BKQRH_OZDI.GARH
