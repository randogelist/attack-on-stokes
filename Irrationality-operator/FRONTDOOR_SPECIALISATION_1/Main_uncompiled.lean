import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_HAUSDORFF_TRANSFER.Input_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.«main-endpoints».Endpoint_uncompiled
import Frontdoor.ProjectAssembly

/-!
FRONTDOOR_SPECIALISATION_1: the top-level conditional T3 theorem.

Each WX input is an explicit hypothesis, not a global axiom declaration.
The prime family, arithmetic matrices, spectral scaling, limiting measures,
and actual digit law are the same objects throughout the spine.

This file derives the countable exceptional-set assembly and the final
Hausdorff conclusion. It does not assert an inhabitant of WXInputs.
Prepared source; no native compilation or certification has been performed.
-/
noncomputable section
open MeasureTheory
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

structure WXInputs where
  primes : PrimeFamily
  WX01 : WX_PADIC_RESIDUE_MAP primes
  WX02 : WX_KREIN_PADIC_INTERSECTION primes WX01
  WX04 : WX_PRIME_LOCAL_SPECTRAL_LIMIT primes WX01 WX02
    (wxFixedPrimeScaling_of_kreinRank primes WX01 WX02)
  WX05 : WX_PRIME_COVARIANCE_MOMENT_RANK primes WX04.measure
  WX06 : WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE primes WX04.measure
  WX07 : WX_FUNCTION_SPECIALISATION
  WX08 : WX_FRONTDOOR_HAUSDORFF_TRANSFER

/-- The selected spectral measures are probabilities supported on [0,1]. -/
def PrimeMeasureFamily (P : PrimeFamily)
    (ν : PrimeIndex P → Measure ℝ) : Prop :=
  ∀ p, IsProbabilityMeasure (ν p) ∧ ν p (Set.Icc (0 : ℝ) 1) = 1

/-- The precise T3 target for one fixed prime-local measure family.
Every code representing a good real parameter has the asserted property.
This avoids assuming injectivity of the infinite code map in the receiver. -/
def T3Target (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ) : Prop :=
  PrimeMeasureFamily P ν ∧
  ∀ (b : ℕ) (s : ℝ), 2 ≤ b → 0 < s → s < 1 →
    NumberTheory.Frontdoor.Statement b ∧
      ∃ G : Set ℝ, G ⊆ H b s ∧
        Measure.hausdorffMeasure s (H b s \ G) = 0 ∧
        ∀ x ∈ G,
          (∃ c : DigitCode b s, codeValue b s c = x) ∧
          ∀ c : DigitCode b s, codeValue b s c = x →
            FunctionIndependent P (responseFamily P ν b s c) ∧
            ∀ p : PrimeIndex P,
              DifferentiableOn ℂ (responseFamily P ν b s c p) {z | OffInterval z}

/-- The actual code space covers the parent FRONTDOOR family. -/
theorem code_exists_of_mem_H (b : ℕ) (s : ℝ) {x : ℝ}
    (hx : x ∈ H b s) : ∃ c : DigitCode b s, codeValue b s c = x := by
  change x ∈ value b '' {d : ℕ → ℕ | Admissible b s d} at hx
  obtain ⟨d, hd, he⟩ := hx
  change Admissible b s d at hd
  let c : DigitCode b s := fun j => ⟨d j - 1, by
    have h1 := (hd j).1
    have h2 := (hd j).2
    omega⟩
  have hdigits : codeDigits b s c = d := by
    funext j
    have hj := (hd j).1
    change d j - 1 + 1 = d j
    omega
  refine ⟨c, ?_⟩
  unfold codeValue
  rw [hdigits]
  exact he

/-- The actual top-layer implication: the seven independent WX input records
(WX01, WX02, WX04–WX08), on one common carrier, yield full-critical-
Hausdorff-measure prime-local functional algebraic independence over Q(z).
WX03 is derived internally from the WX02 quantitative rank bound. -/
theorem FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE
    (W : WXInputs) : T3Target W.primes W.WX04.measure := by
  classical
  refine ⟨fun p => ⟨W.WX04.probability p, W.WX04.support_unit p⟩, ?_⟩
  intro b s hb hs ht
  let Bad : Set (DigitCode b s) :=
    ⋃ T : ScalarTest W.primes, scalarBad W.primes W.WX04.measure b s T
  have hBad : codeLaw b hb s Bad = 0 := by
    dsimp only [Bad]
    exact measure_iUnion_null (fun T =>
      scalar_bad_null W.primes W.WX04.measure W.WX05 W.WX06 b hb s hs ht T)
  have hBadImage :
      Measure.hausdorffMeasure s (codeValue b s '' Bad) = 0 :=
    W.WX08 b hb s hs ht Bad hBad
  let G : Set ℝ := H b s \ (codeValue b s '' Bad)
  have hsub : H b s \ G ⊆ codeValue b s '' Bad := by
    intro x hx
    by_contra hnot
    exact hx.2 (show x ∈ G from ⟨hx.1, hnot⟩)
  have hnull : Measure.hausdorffMeasure s (H b s \ G) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq hBadImage) (zero_le _)
  refine ⟨frontdoor_native b hb, G, Set.diff_subset, hnull, ?_⟩
  intro x hx
  have hxH : x ∈ H b s := hx.1
  refine ⟨code_exists_of_mem_H b s hxH, ?_⟩
  intro c hc
  have hnotbad : c ∉ Bad := by
    intro hmem
    exact hx.2 ⟨c, hmem, hc⟩
  have hgood : ∀ T : ScalarTest W.primes,
      scalarEval W.primes W.WX04.measure b s c T ≠ 0 := by
    intro T hzero
    exact hnotbad (show c ∈ Bad from Set.mem_iUnion.mpr ⟨T, hzero⟩)
  exact ⟨function_independent_of_scalar_good W.primes W.WX04.measure
      b s c W.WX07 hgood,
    fun p => W.WX04.holomorphic_response b s hb hs ht c p⟩

/-- Existential publication-facing form, still conditional on the same WX
packet. The prime set is fixed before b, s or the digit code is chosen. -/
theorem FRONTDOOR_T3_OF_WX (W : WXInputs) :
    ∃ (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ), T3Target P ν :=
  ⟨W.primes, W.WX04.measure,
    FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE W⟩

end NumberTheory.FrontdoorSpecialisation1
