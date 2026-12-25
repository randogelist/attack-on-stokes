import NOWHERE_DENSE_SPECTRAL_SET.ConstructiveReceiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R7 one-step extension reduction. The infinite schedule is constructed
by dependent recursion from a local threshold-preserving Gram extension.
The local extension is explicit and not proved by the receiver. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set Filter MeasureTheory
open scoped ENNReal

structure FusionNode (d : ℕ) where
  A : Set (Fin d → ℝ)
  freq : Finset (Fin d → ℝ)
  measurable : MeasurableSet A
  finiteMass : volume A ≠ ⊤
  gram : ∀ ξ ∈ freq, ∀ η ∈ freq, ξ ≠ η → gramMoment A ξ η = 0

def NodeExtends {d : ℕ} (S T : FusionNode d) : Prop :=
  T.A ⊆ S.A ∧ S.freq ⊆ T.freq ∧ S.freq.card < T.freq.card

/-- Single substantive local R7 obligation: extend a finite Gram system
while keeping at least any strictly smaller requested mass. -/
def ThresholdExtension (d : ℕ) : Prop :=
  ∀ (S : FusionNode d) (b : ℝ≥0∞), b < volume S.A →
    ∃ T : FusionNode d, b ≤ volume T.A ∧ NodeExtends S T

/-- Dependent recursion supplies all successive stages from the local
one-step extension, rather than assuming an entire infinite schedule. -/
theorem NDS_schedule_of_thresholds {d : ℕ}
    (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K) (hnd : IsNowhereDense K)
    (seed : FusionNode d) (hsub : seed.A ⊆ K)
    (c : ℝ≥0∞) (hc : 0 < c) (b : ℕ → ℝ≥0∞)
    (hb : ∀ n, c ≤ b n) (hstrict : ∀ n, b (n+1) < b n)
    (hs : b 0 ≤ volume seed.A) (E : ThresholdExtension d) :
    Nonempty (FusionSchedule d) := by
  classical
  let Stage (n : ℕ) := {S : FusionNode d // b n ≤ volume S.A}
  let choice (n : ℕ) (S : Stage n) : ∃ T : FusionNode d,
      b (n+1) ≤ volume T.A ∧ NodeExtends S.1 T :=
    E S.1 (b (n+1)) ((hstrict n).trans_le S.2)
  let next (n : ℕ) (S : Stage n) : Stage (n+1) :=
    ⟨(choice n S).choose, (choice n S).choose_spec.1⟩
  let X : ∀ n, Stage n := Nat.rec ⟨seed,hs⟩ next
  have hn (n : ℕ) : NodeExtends (X n).1 (X (n+1)).1 :=
    (choice n (X n)).choose_spec.2
  have hA : Antitone (fun n => (X n).1.A) := by
    apply antitone_nat_of_succ_le
    exact fun n => (hn n).1
  have hF : Monotone (fun n => (X n).1.freq) := by
    apply monotone_nat_of_le_succ
    exact fun n => (hn n).2.1
  have hcard (n : ℕ) : n ≤ (X n).1.freq.card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (hn n).2.2)
  exact ⟨{
    container := K
    bounded := hK
    nowhereDense := hnd
    A := fun n => (X n).1.A
    freq := fun n => (X n).1.freq
    initialSub := hsub
    decreasing := hA
    measurable := fun n => (X n).1.measurable
    finiteMass := seed.finiteMass
    lowerMass := c
    lowerPositive := hc
    massBound := fun n => (hb n).trans (X n).2
    growing := fun _ _ h => hF h
    cardinal := hcard
    gram := fun n => (X n).1.gram }⟩

/-- Explicit decreasing thresholds, with a strictly positive common
lower bound, for any finite positive initial Lebesgue mass. -/
theorem NDS_schedule_of_localExtension {d : ℕ}
    (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K) (hnd : IsNowhereDense K)
    (seed : FusionNode d) (hsub : seed.A ⊆ K)
    (hp : 0 < volume seed.A) (E : ThresholdExtension d) :
    Nonempty (FusionSchedule d) := by
  let m : ℝ := (volume seed.A).toReal
  have hm : 0 < m := ENNReal.toReal_pos hp.ne' seed.finiteMass
  let c : ℝ≥0∞ := ENNReal.ofReal (m/2)
  let b (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (m/2 + m/((n:ℝ)+2))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (half_pos hm)
  have hb (n : ℕ) : c ≤ b n := by
    apply ENNReal.ofReal_le_ofReal
    have hh : 0 ≤ m / ((n:ℝ)+2) := by positivity
    linarith
  have hstrict (n : ℕ) : b (n+1) < b n := by
    change ENNReal.ofReal (m/2 + m/(((n+1:ℕ):ℝ)+2)) <
      ENNReal.ofReal (m/2 + m/((n:ℝ)+2))
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hd : m/(((n+1:ℕ):ℝ)+2) < m/((n:ℝ)+2) := by
      apply div_lt_div_of_pos_left hm (by positivity)
      push_cast
      linarith
    linarith
  have hs : b 0 ≤ volume seed.A := by
    change ENNReal.ofReal (m/2 + m/((0:ℝ)+2)) ≤ volume seed.A
    rw [show m/2 + m/((0:ℝ)+2) = m by ring]
    exact (ENNReal.ofReal_toReal seed.finiteMass).le
  exact NDS_schedule_of_thresholds K hK hnd seed hsub c hc b hb hstrict hs E

/-- The nontrivial local extension plus one admissible positive-mass
carrier gives the native R7 statement. No infinite-sequence hypothesis. -/
theorem NDS_infinite_of_localExtension {d : ℕ} (hd : 2 ≤ d)
    (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K)
    (hm : MeasurableSet K) (hnd : IsNowhereDense K)
    (hf : volume K ≠ ⊤) (hp : 0 < volume K) (E : ThresholdExtension d) :
    InfiniteOrthogonalityEndpoint := by
  classical
  let seed : FusionNode d := {
    A := K
    freq := {0}
    measurable := hm
    finiteMass := hf
    gram := by
      intro ξ hξ η hη hne
      exact False.elim (hne ((Finset.mem_singleton.mp hξ).trans
        (Finset.mem_singleton.mp hη).symm)) }
  obtain ⟨S⟩ := NDS_schedule_of_localExtension K hK hnd seed Subset.rfl hp E
  exact NDS_infiniteOrthogonality_of_schedule hd S

#print axioms NDS_schedule_of_thresholds
#print axioms NDS_schedule_of_localExtension
#print axioms NDS_infinite_of_localExtension

end NowhereDenseSpectralNative
