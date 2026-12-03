import MethbokeAddon.QuasiFeffermanA.ZeroDatum
import QFASafeH1Restart.Endpoint
import XRegular.QFBEquivalence3

/-! The QFB and A/B route to the strict whole-space physical QFA target in dimension three. -/
namespace AttackOnStokes.QFAEquivalence3

open MethbokeAddon
open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.PhysicalRoot
open AttackOnStokes.XRegular
open scoped ENNReal

/-- QFA at one viscosity, on all full-volume solenoidal L² data. -/
def QFAAt (ν : ℝ) : Prop := ∀ a : EnergyDatum, DatumConclusion ν a.val

/-- For nonzero data it suffices to construct weak paths and, after the sharp
cutoff, to prove smooth representation, energy equality, and agreement of all
competing futures from the exact trace. Translated PDE membership follows. -/
def NonzeroTails (ν : ℝ) : Prop :=
  ∀ a : EnergyDatum, a.val ≠ 0 →
    (∃ u G, LerayHopf ν a.val u G) ∧
    ∀ u G, LerayHopf ν a.val u G → ∀ δ, cutoff ν a.val < δ →
      HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧
      ∀ v H, LerayHopf ν (u δ) v H → SameVelocity (fun t => u (δ + t)) v

theorem qfaAt_iff_nonzero_tails (ν : ℝ) (hν : 0 < ν) : QFAAt ν ↔ NonzeroTails ν := by
  constructor
  · intro h a _
    refine ⟨(h a).1, ?_⟩
    intro u G hu δ hδ
    obtain ⟨hs, he, hf⟩ := (h a).2 u G hu δ hδ
    exact ⟨hs, he, hf.2⟩
  · intro h a
    by_cases hz : a.val = 0
    · rw [hz]
      exact ZeroDatum.datumConclusion_zero ν hν
    obtain ⟨hw, ht⟩ := h a hz
    refine ⟨hw, ?_⟩
    intro u G hu δ hδ
    obtain ⟨hs, he, hf⟩ := ht u G hu δ hδ
    have hδ₀ : 0 ≤ δ := le_trans (by unfold cutoff; positivity) hδ.le
    have hstart : EnergyStart ν u G δ := fun t h => (he t h).le
    have hshift := hu.timeTranslate hδ₀ hstart
    refine ⟨hs, he, ?_, hf⟩
    change LerayHopf ν (u δ) (fun t => u (t + δ)) (fun t => G (t + δ)) at hshift
    convert hshift using 1 <;> funext t <;> rw [add_comm δ t]

theorem physicalQFA_iff_nonzero_tails :
    PhysicalRoot.QuasiFeffermanA ↔ ∀ ν : ℝ, 0 < ν → NonzeroTails ν :=
  forall_congr' fun ν => forall_congr' fun hν => qfaAt_iff_nonzero_tails ν hν

/-- The proposed implication, with the original periodic PO07 root as input
and the native physical QFA conclusion on ℝ³ at the same viscosity. -/
def QFAFromQFBAndAB (ν : ℝ) : Prop :=
  QuasiFeffermanB.QuasiFeffermanBStatement →
    (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) → QFAAt ν

/-- With QFB proved, any failure of the nonzero Euclidean path conclusions
must separate the two smooth-data solvability statements for the proposed
implication to hold. The periodic side is the original-time QFB budget. -/
theorem qfaFromQFBAndAB_iff (ν : ℝ) (hν : 0 < ν) :
    QFAFromQFBAndAB ν ↔
      (¬ NonzeroTails ν →
        (NSEABReduction.WholeSpaceObstruction ν ∧
          ∀ a : EhrenfestObstruction.SmoothDatum, qfbBudget3 ν hν a < ⊤) ∨
        (R3Ehrenfest.NSE_A ν ∧
          ∃ a : EhrenfestObstruction.SmoothDatum, qfbBudget3 ν hν a = ⊤)) := by
  classical
  have ha := NSEABReduction.not_NSE_A_iff_obstruction ν
  have hb := nseB_iff_all_qfb_budgets_finite ν hν
  have hbad := (NSEABReduction.not_NSE_B_iff_obstruction ν hν).trans
    (periodic_obstruction_iff_qfb_budget_top ν hν)
  constructor
  · intro route hn
    have hne : ¬ (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) :=
      fun hab => hn ((qfaAt_iff_nonzero_tails ν hν).mp
        (route QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED hab))
    by_cases hA : R3Ehrenfest.NSE_A ν
    · exact Or.inr ⟨hA, hbad.mp (fun hB => hne ⟨fun _ => hB, fun _ => hA⟩)⟩
    · refine Or.inl ⟨ha.mp hA, hb.mp ?_⟩
      by_contra hB
      exact hne ⟨fun a => (hA a).elim, fun b => (hB b).elim⟩
  · intro separate _ hab
    apply (qfaAt_iff_nonzero_tails ν hν).mpr
    by_contra hn
    rcases separate hn with ⟨ob, hfin⟩ | ⟨hA, hinf⟩
    · exact (ha.mpr ob) (hab.mpr (hb.mpr hfin))
    · exact (hbad.mpr hinf) (hab.mp hA)

/-- The PO07 conclusion for one original finite-energy torus datum. -/
def PeriodicDatumConclusion (ν : ℝ) (b : SingularClosure.CriticalPhysicalL2) : Prop :=
  let LH := SingularClosure.CriticalLerayHopf ν b
  (∃ u G, LH u G) ∧ ∀ u G, LH u G →
    QuasiFeffermanB.HasSmoothTail ν u (QuasiFeffermanB.safeCutoff b ν) ∧
    ∀ δ, QuasiFeffermanB.cutoff b ν < δ →
      QuasiFeffermanB.HasSmoothTail ν u δ ∧ QuasiFeffermanB.TailEnergyEquality ν u G δ ∧
      QuasiFeffermanB.UniqueFuture ν u G δ

/-- The averaging parameter for which the safe-restart bound is exactly the
physical root's cutoff. This choice only calibrates the time bound. -/
noncomputable def restartParameter : ℝ := (16 / (27 * Real.pi ^ 4) : ℝ) ^ (6 : ℝ)⁻¹

theorem restart_before_physical_cutoff {ν : ℝ} (hν : 0 < ν)
    {a : SpatialL2} (ha : a ≠ 0) {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) :
    ∃ r : SafeH1Restart restartParameter ν a u G, r.time < cutoff ν a := by
  have hS : 0 < restartParameter := by unfold restartParameter; positivity
  obtain ⟨r⟩ := hu.exists_safe_h1_restart hS hν ha
  have hpow : restartParameter ^ 6 = 16 / (27 * Real.pi ^ 4) := by
    unfold restartParameter
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have heq : safeCutoff restartParameter ‖a‖ ν = cutoff ν a := by
    unfold safeCutoff cutoff
    rw [hpow]
    ring
  exact ⟨r, heq ▸ r.time_lt_cutoff⟩

/-- Two concrete ways in which the Euclidean path theorem could fail. A
supplied path with a bad tail has an actual H¹ restart strictly before the
sharp cutoff; the offending tail starts strictly after it. -/
def WholeSpaceTailFailure (ν : ℝ) (a : EnergyDatum) : Prop :=
  (¬ ∃ u G, LerayHopf ν a.val u G) ∨
    ∃ (u : Velocity) (G : WeakGradient), LerayHopf ν a.val u G ∧
      ∃ (r : SafeH1Restart restartParameter ν a.val u G) (δ : ℝ),
        r.time < cutoff ν a.val ∧ cutoff ν a.val < δ ∧
        ¬ (HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ)

theorem fails_iff_missing_path_or_bad_restart (ν : ℝ) (hν : 0 < ν)
    (a : EnergyDatum) (ha : a.val ≠ 0) :
    ¬ DatumConclusion ν a.val ↔ WholeSpaceTailFailure ν a := by
  classical
  constructor
  · intro hn
    by_cases hw : ∃ u G, LerayHopf ν a.val u G
    · right
      by_contra hnone
      apply hn
      refine ⟨hw, ?_⟩
      intro u G hu δ hδ
      by_contra htail
      obtain ⟨r, hr⟩ := restart_before_physical_cutoff hν ha hu
      exact hnone ⟨u, G, hu, r, δ, hr, hδ, htail⟩
    · exact Or.inl hw
  · rintro (hw | ⟨u, G, hu, r, δ, _, hδ, htail⟩) h
    · exact hw h.1
    · exact htail (h.2 u G hu δ hδ)

/-- The path-level counterexample transfer needed in addition to the logical
equivalence of the two smooth-data existence statements. Both sides use their
own sharp cutoff and quantify over every physical Leray–Hopf path. -/
def TailTransfer (ν : ℝ) : Prop :=
  (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) →
  ∀ a : EnergyDatum, a.val ≠ 0 → WholeSpaceTailFailure ν a →
    ∃ b, QuasiFeffermanB.EnergySigmaZero b ∧ ¬ PeriodicDatumConclusion ν b

/-- If the transfer is constructed, PO07 rules out its periodic witness and
yields the exact physical QFA target. The zero-datum case is already proved. -/
theorem physicalQFA_of_qfb_and_nseAB
    (qfb : QuasiFeffermanB.QuasiFeffermanBStatement)
    (domains : ∀ ν : ℝ, 0 < ν → (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν))
    (transfer : ∀ ν : ℝ, 0 < ν → TailTransfer ν) : PhysicalRoot.QuasiFeffermanA := by
  intro ν hν a
  by_cases hz : a.val = 0
  · rw [hz]
    exact ZeroDatum.datumConclusion_zero ν hν
  by_contra hn
  obtain ⟨b, hb, hfail⟩ := transfer ν hν (domains ν hν) a hz
    ((fails_iff_missing_path_or_bad_restart ν hν a hz).mp hn)
  exact hfail (qfb ν hν b hb)

/-- With the smooth-data A/B equivalence supplied at each viscosity, the
verified PO07 theorem makes path-level transfer necessary and sufficient for
the original whole-space QFA statement. -/
theorem physicalQFA_iff_tailTransfer
    (domains : ∀ ν : ℝ, 0 < ν → (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν)) :
    PhysicalRoot.QuasiFeffermanA ↔ ∀ ν : ℝ, 0 < ν → TailTransfer ν := by
  constructor
  · intro qfa ν hν _ a ha bad
    exact ((fails_iff_missing_path_or_bad_restart ν hν a ha).mpr bad (qfa ν hν a)).elim
  · exact physicalQFA_of_qfb_and_nseAB QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED domains

end AttackOnStokes.QFAEquivalence3
