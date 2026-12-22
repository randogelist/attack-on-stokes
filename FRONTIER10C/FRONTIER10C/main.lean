import FRONTIER10C.Spine.Decoding
import FRONTIER10C.Spine.Laurent
import FRONTIER10C.Spine.LogBound
import FRONTIER10C.Spine.Descent
import FRONTIER10C.Spine.Window
import FRONTIER10C.Spine.Recognition
import FRONTIER10C.Spine.Seven

/-! FRONTIER10C PreFix 2. E01 through E10 are the frozen propositions.
Proof.E01 through Proof.E10 are candidate proofs. No local Lean check has run. -/
set_option autoImplicit false

namespace FRONTIER10C

def Targets : Prop :=
  E01 ∧ E02 ∧ E03 ∧ E04 ∧ E05 ∧ E06 ∧ E07 ∧ E08 ∧ E09 ∧ E10

theorem prefix_identity : E01 :=
  ⟨marker_band_iff, cutoff_factor, fun _ _ h => before_eventually h⟩

/-- The arithmetic half of E10 is discharged for every rational series.
The value theorem for the path algebra is an explicit input to this bridge. -/
theorem e10_of_value_iff
    (hv : ∀ (P : Poly) (t : Point),
      Nonconstant (expand P) ↔ Transcendental ℚ (atPoint P t)) : E10 :=
  fun P t => ⟨gate_iff_nonconstant (expand P), hv P t⟩

theorem fixed_prime_sound (h : E10) (P : Poly) (t : Point) (p : ℕ)
    (hp : Gate (expand P) p) : Transcendental ℚ (atPoint P t) :=
  (h P t).2.mp ((h P t).1.mp ⟨p, hp⟩)

theorem single_prime_iff (h : E10) (P : Poly) (t : Point) :
    (∃ p : ℕ, Gate (expand P) p) ↔ Transcendental ℚ (atPoint P t) :=
  (h P t).1.trans (h P t).2

namespace Proof

theorem E01 : FRONTIER10C.E01 := prefix_identity
theorem E02 : FRONTIER10C.E02 := tails_E02
theorem E03 : FRONTIER10C.E03 := tails_E03
theorem E04 : FRONTIER10C.E04 := decoding_E04
theorem E05 : FRONTIER10C.E05 := laurent_e05 E03
theorem E06 : FRONTIER10C.E06 := laurent_e06 E05
theorem E07 : FRONTIER10C.E07 := e07_iff_lower_bound.mpr LogBound.lower
theorem E08 : FRONTIER10C.E08 := e08_of_lower_bound (e07_iff_lower_bound.mp E07)
theorem E09 : FRONTIER10C.E09 := e09
theorem E10 : FRONTIER10C.E10 := e10_of_e08_e09 E08 E09

end Proof

/-- All ten original propositions in their original order. -/
theorem main : Targets :=
  ⟨Proof.E01, Proof.E02, Proof.E03, Proof.E04, Proof.E05,
    Proof.E06, Proof.E07, Proof.E08, Proof.E09, Proof.E10⟩

/-- The gate depends on the series alone. One accepting prime covers every Point. -/
theorem accepted_prime (P : Poly) {p : ℕ} (hg : Gate (expand P) p) :
    ∀ t : Point, Transcendental ℚ (atPoint P t) :=
  gate_sound_of_e08 Proof.E08 P hg

theorem single_prime (P : Poly) (t : Point) :
    (∃ p : ℕ, Gate (expand P) p) ↔ Transcendental ℚ (atPoint P t) :=
  single_prime_iff Proof.E10 P t

/-- Coefficient equality is needed only inside the finite window read by the test. -/
theorem accepted_prefix (P : Poly) (a : ℕ → ℚ) (p : ℕ)
    (ha : ∀ m : ℕ, 0 < m → m < p → a m = PowerSeries.coeff m (expand P))
    (hr : runTest a p = true) :
    ∀ t : Point, Transcendental ℚ (atPoint P t) :=
  accepted_prime P ((runTest_iff_on_prefix ha).mp hr)

/-- The order and all later path bits are irrelevant to acceptance of a single jet. -/
theorem accepted_first_bit (w : Path) (p : ℕ) (h : runFirst (w 0) p = true) :
    ∀ j : ℕ, ∀ t : Point, Transcendental ℚ (value t.val (w,j)) := by
  intro j t
  let P : Poly := MvPolynomial.X (w,j)
  have hg : Gate (expand P) p := by
    unfold expand P
    rw [MvPolynomial.aeval_X]
    exact (runFirst_iff w j p).mp h
  simpa only [atPoint, P, MvPolynomial.aeval_X] using accepted_prime P hg t

/-- Uniform positive control with the same prime at every derivative order. -/
theorem all_euler_values (w : Path) (j : ℕ) (t : Point) :
    Transcendental ℚ (value t.val (w,j)) :=
  accepted_first_bit w 7 ((runFirst_iff w j 7).mpr (gate_seven_jet w j)) j t

theorem all_path_values (w : Path) (t : Point) :
    Transcendental ℚ (value t.val (w,0)) :=
  all_euler_values w 0 t

end FRONTIER10C
