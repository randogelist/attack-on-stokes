import OddZetaConditional
import OddZetaConditional.Donors.HistoricalNativeAxioms
import OddZetaConditional.Donors.SharpAHVRPNT
import OddZetaConditional.Donors.PrimitiveGRH
import OddZetaConditional.Donors.HVRPacketContract
import OddZetaConditional.Donors.ATierableDirichletGRHIdentities
import OddZetaConditional.Donors.ATierHXY
import OddZetaConditional.Donors.ATierCayley

/-! SOFTCLOSED means deliberately assumed for this conditional investigation,
not a native proof pass, final certification, or unconditional supply.
This opt-in layer leaves the previously checked receiver unchanged.
No axiom asserts irrationality or the mixed-packet growth conclusion. -/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.SoftAxioms

open LanglandsAssembly
open LanglandsAssembly.ATierableAxiomEndpoints
open LanglandsAssembly.GrandRHHVRPacketCellReadout

/-- SOFTCLOSED: RH follows from the historical assumed QQRH package.
That package includes allSlope, so this is not unconditional RH. -/
theorem assumedRH : _root_.RiemannHypothesis :=
  qqrhEndpoint.rh_iff_allSlope.mpr qqrhEndpoint.allSlope

/-- SOFTCLOSED_STANDING: literal primitive Dirichlet GRH, admitted separately.
The copied identity atlas alone does not inhabit primitive GRH. -/
axiom assumedPrimitiveGRH : PoissonLelong.PrimitiveDirichletGRH

/-- O1 SOFTCLOSED_NEW_ADMISSION: paper-level determinant/rounding provider.
A-Tierable construction candidate, not an already recovered donor theorem. -/
axiom phaseData (k : ℕ) (hk : 1 ≤ k) : PhaseData k

/-- O2 SOFTCLOSED_NEW_ADMISSION: actual additive-twist circle realization.
Principal HVR and characterwise reconstruction do not by themselves prove
this adapter; it remains a visible custom axiom. -/
axiom circleFromGroundwork (k : ℕ) (P : PhaseData k)
    (_ : AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL)
    (_ : PoissonLelong.PrimitiveDirichletGRH)
    (_ : _root_.RiemannHypothesis) : CircleRealization P

def circle (k : ℕ) (hk : 1 ≤ k) : CircleRealization (phaseData k hk) :=
  circleFromGroundwork k (phaseData k hk)
    AHVRPNTSharpCutoff.ahvrpntUnconditional assumedPrimitiveGRH assumedRH

/-- O3 SOFTCLOSED_NEW_ADMISSION: quantitative Jensen estimate with the
same determinant phase and analytic circle. -/
axiom jensenFor (k : ℕ) (hk : 1 ≤ k) :
    JensenInput (phaseData k hk) (circle k hk)

/-- O4 remains the research input; no mixed HVR inhabitant is axiomatized. -/
theorem ODD_ZETA_FROM_MIXED_HVR (k : ℕ) (hk : 1 ≤ k)
    (H : HVRMixedPacket (circle k hk)) : Irrational (oddZeta k) :=
  HVR_GP_AHVRPNT_ODD_ZETA_IRRATIONALITY hk
    (phaseData k hk) (circle k hk) (jensenFor k hk) H

/-- Type-correct transfer target for the original complex scalar HVR packet.
Identify the norm of the zeroth cell with the actual circle L2 norm,
rather than equating a complex scalar with a circle function. -/
structure HistoricalScalarHVRReadout (k : ℕ) (hk : 1 ≤ k) where
  packet : HVRPacket
  packetSubexp : HVRPacketSubexponential packet
  normReadout : ∀ m : ℕ, ‖packet m 0‖ =
    Real.sqrt (mixedEnergy (circle k hk) m)

theorem energyNorm_le_historicalVariation {k : ℕ} {hk : 1 ≤ k}
    (H : HistoricalScalarHVRReadout k hk) (m : ℕ) :
    Real.sqrt (mixedEnergy (circle k hk) m) ≤
      hvrPacketVariation H.packet m := by
  rw [← H.normReadout m]
  unfold hvrPacketVariation
  exact Finset.single_le_sum (fun j _ => norm_nonneg (H.packet m j))
    (Finset.mem_range.mpr (Nat.zero_lt_succ m))

/-- The original epsilon-exponential HVR row bound suffices directly.
Prepared scalar adapter; it has not yet been native-checked. -/
theorem ODD_ZETA_FROM_HISTORICAL_SCALAR_HVR (k : ℕ) (hk : 1 ≤ k)
    (H : HistoricalScalarHVRReadout k hk) : Irrational (oddZeta k) := by
  classical
  by_contra hn
  let c : ℝ := jensenRate k / 2
  have hc : 0 < c := half_pos (jensenRate_pos hk)
  have hcr : c < jensenRate k := half_lt_self (jensenRate_pos hk)
  obtain ⟨M, hM⟩ := (jensenFor k hk)
    (nearPrincipal_of_not_irrational (phaseData k hk) hn) c hc hcr
  obtain ⟨B, hB, hbound⟩ := H.packetSubexp (c / 2) (half_pos hc)
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.log (1 + B) / (c / 2))
  let m := max M j
  have hmM : M ≤ m := le_max_left M j
  have hmj : j ≤ m := le_max_right M j
  have hmjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmj
  have ht : Real.log (1 + B) < (c / 2) * (m : ℝ) := by
    have hh := (div_lt_iff₀ (half_pos hc)).mp (lt_of_lt_of_le hj hmjR)
    simpa only [mul_comm] using hh
  have he : 1 ≤ Real.exp ((c / 2) * (m : ℝ)) :=
    Real.one_le_exp_iff.mpr
      (mul_nonneg (le_of_lt (half_pos hc)) (Nat.cast_nonneg m))
  have hs : Real.sqrt (mixedEnergy (circle k hk) m) ≤
      B * Real.exp ((c / 2) * (m : ℝ)) :=
    (energyNorm_le_historicalVariation H m).trans (hbound m)
  have hu : 1 + Real.sqrt (mixedEnergy (circle k hk) m) ≤
      (1 + B) * Real.exp ((c / 2) * (m : ℝ)) := by
    rw [add_mul, one_mul]
    exact add_le_add he hs
  have hlog := Real.log_le_log
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)) hu
  rw [Real.log_mul (ne_of_gt (add_pos zero_lt_one hB))
    (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hbig := hM m hmM
  linarith only [hbig, hlog, ht]

theorem ZETA7_FROM_HISTORICAL_SCALAR_HVR
    (H : HistoricalScalarHVRReadout 3 (by decide)) :
    Irrational (oddZeta 3) :=
  ODD_ZETA_FROM_HISTORICAL_SCALAR_HVR 3 (by decide) H

theorem ALL_ODD_ZETA_FROM_MIXED_HVR
    (H : ∀ (k : ℕ) (hk : 1 ≤ k), HVRMixedPacket (circle k hk)) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  fun k hk => ODD_ZETA_FROM_MIXED_HVR k hk (H k hk)

end AttackOnZeta.SoftAxioms
