import BKQRH_OZDI.GARH.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.GARH

open BKQRH_OZDI.FourierCertificate
open BKQ
open BKQ.RHRamanujan
open BKQ.RHRamanujan.Literature

universe u v w

theorem unifiedDefect_zero_iff
    (A : AutomorphicGRCInterface.{u,v,w})
    (S : Finset Probe) (K N : ℕ) :
    unifiedDefect A S K N = 0 ↔
      (CX_GRC A ∧ CX_BKQRH) ∧
      energy S (fun P => mean (value P / (K : ℂ)) N) < 1 := by
  unfold unifiedDefect localDefect globalDefect
  by_cases hL : CX_GRC A ∧ CX_BKQRH <;>
    by_cases hF : energy S (fun P => mean (value P / (K : ℂ)) N) < 1 <;>
    simp [hL, hF]

theorem GARH_implies_local_components
    (A : AutomorphicGRCInterface.{u,v,w})
    (hGARH : CX_GARH A) :
    CX_GRC A ∧ CX_BKQRH := by
  have hOne : (1 : Probe) ≠ 0 := one_ne_zero
  obtain ⟨K,N,hK,hN,hD⟩ :=
    hGARH {1} Finset.singleton_nonempty (by
      intro P hP
      have hEq : P = 1 := Finset.mem_singleton.mp hP
      simpa [hEq] using hOne)
  exact (unifiedDefect_zero_iff A {1} K N).mp hD |>.1

theorem GARH_implies_Fourier_energy
    (A : AutomorphicGRCInterface.{u,v,w})
    (hGARH : CX_GARH A)
    (S : Finset Probe)
    (hS : S.Nonempty)
    (hP : ∀ P ∈ S, P ≠ 0) :
    ∃ K N : ℕ, K ≠ 0 ∧ N ≠ 0 ∧
      energy S (fun P => mean (value P / (K : ℂ)) N) < 1 := by
  obtain ⟨K,N,hK,hN,hD⟩ := hGARH S hS hP
  exact ⟨K,N,hK,hN,
    ((unifiedDefect_zero_iff A S K N).mp hD).2.2⟩

theorem GARH_implies_FiniteFourier
    (A : AutomorphicGRCInterface.{u,v,w})
    (hGARH : CX_GARH A) :
    CX_FINITE_FOURIER := by
  obtain ⟨_,hBK⟩ := GARH_implies_local_components A hGARH
  intro _hBK' S hP
  by_cases hS : S.Nonempty
  · exact GARH_implies_Fourier_energy A hGARH S hS hP
  · have hEmpty : S = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    simp [energy]

end BKQRH_OZDI.GARH
