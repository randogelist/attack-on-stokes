import BKQRH_OZDI.Spine.FourierCertificate
import BKQRH_OZI.RHRamanujan.Literature.Spine.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.ArithmeticRH

open BKQRH_OZDI.FourierCertificate
open BKQ.RHRamanujan.Literature

universe u v w

/-- Arithmetic spectral pencil built from the numerical OZDI evaluation
and the native finite Fourier mean. -/
def spectral (P : Probe) (N K : ℕ) (s : ℂ) : ℂ :=
  (s - 1 / 2)^2 +
    ((1 - 2 * ‖mean (value P / (K : ℂ)) N‖^2 : ℝ) : ℂ)

/-- The constructed RH-type input. It is intentionally an explicit CX;
its arithmetic indexing is by nonzero polynomial probes. -/
def CX_RH_BKQR_ARITH : Prop :=
  ∀ P : Probe, P ≠ 0 →
    ∃ N K : ℕ, N ≠ 0 ∧ K ≠ 0 ∧
      ∀ s : ℂ, spectral P N K s = 0 →
        s.re = 1 / 2

def offCriticalWitness : ℂ := (3 / 2 : ℝ)

/-- A zero arithmetic frequency forces an off-critical zero at 3/2. -/
theorem resonance_witness (P : Probe) (N K : ℕ)
    (hN : N ≠ 0) (hz : value P = 0) :
    spectral P N K offCriticalWitness = 0 := by
  unfold spectral offCriticalWitness
  rw [hz, zero_div, mean_zero N hN]
  norm_num

theorem witness_offCritical :
    offCriticalWitness.re ≠ 1 / 2 := by
  norm_num [offCriticalWitness]

theorem probe_nonvanishing
    (hRH : CX_RH_BKQR_ARITH)
    (P : Probe) (hP : P ≠ 0) :
    value P ≠ 0 := by
  intro hz
  obtain ⟨N, K, hN, hK, hLoc⟩ := hRH P hP
  exact witness_offCritical
    (hLoc offCriticalWitness (resonance_witness P N K hN hz))

theorem conditional_OZDI
    (hRH : CX_RH_BKQR_ARITH) :
    OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q h
  by_contra hn
  have hz : value (P - Q) = 0 := by
    unfold value
    rw [map_sub, h, sub_self]
  exact probe_nonvanishing hRH (P - Q) (sub_ne_zero.mpr hn) hz

/-- Exactly the requested two-input interface. GR is retained as the
hard-frozen first CX; this constructed RH input alone carries the receiver. -/
theorem twoCX_OZDI
    (A : AutomorphicGRCInterface.{u, v, w})
    (_hGR : CX_GRC A)
    (hRH : CX_RH_BKQR_ARITH) :
    OZDI.Statement :=
  conditional_OZDI hRH

end BKQRH_OZDI.ArithmeticRH

#print axioms BKQRH_OZDI.ArithmeticRH.twoCX_OZDI
