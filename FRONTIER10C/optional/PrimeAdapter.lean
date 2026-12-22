import FRONTIER10C.main
import PrimeHarness.TRANSCENDENCE_THEOREM

/-!
Optional adapter for a workspace that supplies both libraries.
The main FRONTIER10C target does not import this module.
The original generic wrappers keep their E10 argument. The PreFix entry point
uses the package proofs and checks coefficient agreement below a single prime.
-/
set_option autoImplicit false
namespace FRONTIER10C.PrimeAdapter
open PrimeHarness PrimeHarness.SeriesHarness

def asPoint (r : ℚ)
    (hr : 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ IsAlgebraic ℚ (r : ℝ)) : Point :=
  ⟨(r : ℝ), hr⟩

variable (h : E10) (P : Poly) (r : ℚ)
  (hr : 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ IsAlgebraic ℚ (r : ℝ))
  (cut : ℕ → ℕ) (a : ℕ → ℚ)
  (ha : ∀ m : ℕ, a m = PowerSeries.coeff m (expand P))
  (hx : (Input.ofPowerSeries (expand P) r cut).EvaluatesTo (atPoint P (asPoint r hr)))

/-- The runtime prime remains fixed throughout all levels. -/
include h ha hx in
theorem same_prime {p : ℕ} (hp : runTest a p = true) :
    Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧
      (Input.ofPowerSeries (expand P) r cut).check d (p ^ k) = true := by
  have g : Gate (expand P) p := (runTest_iff ha p).mp hp
  have ht := fixed_prime_sound h P (asPoint r hr) p g
  exact ⟨g.1, ((Input.ofPowerSeries (expand P) r cut).fixed_iff hx g.1.two_le).mpr ht⟩

/-- Wrap the concrete finite test in the frozen verifier interface. -/
def certified (h10 : E10) (P0 : Poly) (r0 : ℚ)
    (hr0 : 0 < (r0 : ℝ) ∧ (r0 : ℝ) < 1 ∧ IsAlgebraic ℚ (r0 : ℝ))
    (cut0 : ℕ → ℕ) (a0 : ℕ → ℚ)
    (ha0 : ∀ m : ℕ, a0 m = PowerSeries.coeff m (expand P0))
    (hx0 : (Input.ofPowerSeries (expand P0) r0 cut0).EvaluatesTo
      (atPoint P0 (asPoint r0 hr0))) : Certified (expand P0) r0 where
  cutoff := cut0
  accuracy := by
    rw [valueAt_eq hx0]
    exact hx0
  run := runTest a0
  sound := by
    intro p hp
    have hg := same_prime h10 P0 r0 hr0 cut0 a0 ha0 hx0
      ((SinglePrimeGeneric.halts_iff_true (runTest a0) p).mp hp)
    exact ⟨hg.1, fun d => (PrimeHarness.halts_iff _ p d).mpr (hg.2 d)⟩

include h ha hx in
theorem via_frozen (hw : ∃ p : ℕ, runTest a p = true) :
    Transcendental ℚ (valueAt (expand P) r) := by
  obtain ⟨p, hp⟩ := hw
  let V := certified h P r hr cut a ha hx
  apply TRANSCENDENCE_THEOREM (expand P) r V
  exact ⟨p, ((runTest_iff ha p).mp hp).1, (V.haltsTrue_iff p).mpr hp⟩

/-- No implementation of an infinite coefficient oracle is required. The stream
must agree with the given presentation on the positions read for this p. -/
include hx in
theorem same_prime_of_prefix (p : ℕ)
    (hmatch : ∀ m : ℕ, 0 < m → m < p → a m = PowerSeries.coeff m (expand P))
    (hp : runTest a p = true) :
    Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧
      (Input.ofPowerSeries (expand P) r cut).check d (p ^ k) = true := by
  have hg := (runTest_iff_on_prefix hmatch).mp hp
  have ht := accepted_prime P hg (asPoint r hr)
  exact ⟨hg.1, ((Input.ofPowerSeries (expand P) r cut).fixed_iff hx hg.1.two_le).mpr ht⟩

/-- For a single jet the finite test uses only the first bit and the prime.
The same input prime is used at every level. -/
theorem same_prime_jet (w : Path) (j p : ℕ) (r0 : ℚ)
    (hr0 : 0 < (r0 : ℝ) ∧ (r0 : ℝ) < 1 ∧ IsAlgebraic ℚ (r0 : ℝ))
    (cut0 : ℕ → ℕ)
    (hacc : (Input.ofPowerSeries (jet (w,j)) r0 cut0).EvaluatesTo
      (value (r0 : ℝ) (w,j)))
    (hfirst : runFirst (w 0) p = true) :
    Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧
      (Input.ofPowerSeries (jet (w,j)) r0 cut0).check d (p ^ k) = true := by
  have hp := ((runFirst_iff w j p).mp hfirst).1
  have ht := accepted_first_bit w p hfirst j (asPoint r0 hr0)
  exact ⟨hp, ((Input.ofPowerSeries (jet (w,j)) r0 cut0).fixed_iff hacc hp.two_le).mpr ht⟩

end FRONTIER10C.PrimeAdapter
