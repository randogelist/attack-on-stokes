import Ramanujanse.T3Liouville.Converse.Spine.Prefix
import Ramanujanse.T3Liouville.Converse.Spine.Barrier
import Ramanujanse.T3Liouville.Converse.Spine.Front
import Ramanujanse.T3Liouville.Converse.Spine.Band

/-!
# CX_LIOUVILLE to SCB

WX01 is the open proposition. The clock reduction has no other
hypothesis than positive viscosity. Unit-viscosity statements use
the existing calibrated physical front. The last two theorems list
the extra analytical directions needed for the static formulations.
-/

noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open MethbokeAddon.WeakFouriermanB
open scoped ENNReal

namespace T3Liouville.Converse

def WX01 (ν : ℝ) : Prop := ¬ CX_LIOUVILLE ν → StoppedCommutatorBound ν

variable {ν : ℝ}

theorem WX01_IFF_EQUIVALENCE (hν : 0 < ν) :
    WX01 ν ↔ (StoppedCommutatorBound ν ↔ ¬ CX_LIOUVILLE ν) :=
  ⟨fun h => ⟨SCB_NOT_CX_LIOUVILLE_NATIVE hν, h⟩, fun h => h.mpr⟩

theorem WX01_IFF_CLOCK_TRANSFER (hν : 0 < ν) :
    WX01 ν ↔ (FixedDrop ν hν → LossDrop ν hν) := by
  unfold WX01
  rw [not_cx_iff_fixed ν hν, scb_iff_loss ν hν]

/-- At unit viscosity the witness may be a different finite maximal front. -/
theorem UNIT_WX01_IFF_RECORD_OMISSION :
    WX01 1 ↔ (FiniteFront 1 → Omission) := by
  unfold WX01
  rw [not_cx_iff_finite (ν := 1) zero_lt_one, scb_iff_omission]

def BandedFront : Prop :=
  ∃ (a : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ), 0 < T ∧
    MaximalClassicalFront 1 a.val u p (ENNReal.ofReal T) ∧
    BandSlope T (physicalG u) (physicalF u)

theorem UNIT_SCB_IFF_BAND : StoppedCommutatorBound 1 ↔ BandedFront := by
  rw [scb_iff_omission]
  constructor
  · rintro ⟨a, u, p, T, hT, H, ho⟩
    have P := record_core a u p T hT H
    exact ⟨a, u, p, T, hT, H, (positiveTail_iff_bandSlope P).mp
      ((positiveTail_iff_missing P).mpr ho)⟩
  · rintro ⟨a, u, p, T, hT, H, hb⟩
    have P := record_core a u p T hT H
    exact ⟨a, u, p, T, hT, H, (positiveTail_iff_missing P).mp
      ((positiveTail_iff_bandSlope P).mpr hb)⟩

theorem UNIT_WX01_IFF_BAND : WX01 1 ↔ (FiniteFront 1 → BandedFront) := by
  unfold WX01
  rw [not_cx_iff_finite (ν := 1) zero_lt_one, UNIT_SCB_IFF_BAND]

/-- Failure forces complete descents on every positive band, above
every height and after every earlier time, on every finite front. -/
theorem UNIT_FAILURE_IFF_DESCENTS :
    ¬ WX01 1 ↔ FiniteFront 1 ∧
      ∀ (z : SmoothDatum) (u : Velocity) (p : Pressure) (T : ℝ), 0 < T →
        MaximalClassicalFront 1 z.val u p (ENNReal.ofReal T) →
        ∀ a b : ℝ, 0 < a → a < b → ∀ H : ℝ, ∀ v ∈ Ico (0 : ℝ) T,
          ∃ s t : ℝ, v < s ∧ t < T ∧ Descent (physicalG u) (physicalF u) a b H s t := by
  rw [UNIT_WX01_IFF_RECORD_OMISSION, Classical.not_imp]
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨hf, ?_⟩
    intro z u p T hT h a b ha hab H v hv
    have P := record_core z u p T hT h
    have hbad : ¬ PositiveTail T (physicalF u) :=
      fun hp => hn ⟨z, u, p, T, hT, h, (positiveTail_iff_missing P).mp hp⟩
    exact late_descent P hbad ha hab H hv
  · rintro ⟨hf, hd⟩
    refine ⟨hf, ?_⟩
    rintro ⟨z, u, p, T, hT, h, δ, hδ, H, homit⟩
    obtain ⟨s, t, hs, ht, hst, _, hval, hband⟩ :=
      hd z u p T hT h δ (δ + 1) hδ (lt_add_one _) H 0 ⟨le_rfl, hT⟩
    obtain ⟨hr, hh, _⟩ := hband t (right_mem_Icc.mpr hst.le)
    exact homit t ⟨hs.trans hst, ht⟩ hr hh hval

theorem STATIC_TEST_NOT_CX (hν : 0 < ν) {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (ht : StaticTest ν c p) : ¬ CX_LIOUVILLE ν :=
  fun hx => static_excludes_nse ν hν hc hp ht (NSE_B_OF_CX_LIOUVILLE_ALONE hν hx)

theorem B_ZERO_NOT_CX (hν : 0 < ν) (h : B ν 0) : ¬ CX_LIOUVILLE ν :=
  STATIC_TEST_NOT_CX hν le_rfl zero_le_one h

theorem A_HIGH_TO_LOW (h : A ν (5 / 2)) : A ν 1 :=
  A_mono (by norm_num) h

/-- Auxiliary equivalence used only with explicit matching inputs. -/
private theorem compare_tests (hν : 0 < ν) {lo hi : Prop}
    (readLo : lo → ¬ CX_LIOUVILLE ν) (makeLo : FixedDrop ν hν → lo)
    (readHi : hi → LossDrop ν hν) (makeHi : LossDrop ν hν → hi) :
    WX01 ν ↔ (lo → hi) := by
  rw [WX01_IFF_CLOCK_TRANSFER hν]
  exact ⟨fun h hl => makeHi (h ((not_cx_iff_fixed ν hν).mp (readLo hl))),
    fun h hf => readHi (h (makeLo hf))⟩

theorem WX01_IFF_LIFT_OF_ATTACHMENTS (hν : 0 < ν)
    (makeLo : FixedDrop ν hν → B ν 0)
    (readHi : B ν (3 / 2) → LossDrop ν hν)
    (makeHi : LossDrop ν hν → B ν (3 / 2)) :
    WX01 ν ↔ Lift ν :=
  compare_tests hν (B_ZERO_NOT_CX hν) makeLo readHi makeHi

theorem WX01_IFF_WEIGHT_OF_ATTACHMENTS (hν : 0 < ν)
    (makeLo : FixedDrop ν hν → A ν 1)
    (readHi : A ν (5 / 2) → LossDrop ν hν)
    (makeHi : LossDrop ν hν → A ν (5 / 2)) :
    WX01 ν ↔ (A ν 1 → A ν (5 / 2)) :=
  compare_tests hν (B_ZERO_NOT_CX hν) makeLo readHi makeHi

end T3Liouville.Converse
end
