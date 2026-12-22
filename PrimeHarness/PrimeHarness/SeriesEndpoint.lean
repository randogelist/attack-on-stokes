import PrimeHarness.SeriesCertificate

/-!
One accepting prime for a power series at a fixed point.

The input series, its point and the verifier are fixed before the prime.
The limit is the ordinary limit of partial sums, so conditional convergence
is allowed. Every use of the limit below has a certified convergence rate.
-/

set_option autoImplicit false

namespace PrimeHarness.SeriesHarness

open Filter SinglePrimeGeneric

/-- F(t) as a real limit. An accuracy proof is required by Certified. -/
noncomputable def valueAt (F : PowerSeries ℚ) (t : ℚ) : ℝ :=
  limUnder atTop (fun N : ℕ =>
    ((∑ i ∈ Finset.range N, PowerSeries.coeff i F * t ^ i : ℚ) : ℝ))

theorem valueAt_eq {F : PowerSeries ℚ} {t : ℚ} {cut : ℕ → ℕ} {x : ℝ}
    (hx : (Input.ofPowerSeries F t cut).EvaluatesTo x) :
    valueAt F t = x :=
  ((Input.ofPowerSeries F t cut).tendsTo hx).limUnder_eq

/-- The two proof obligations are explicit. Sound says that an accepting run
gives every harness level with that same prime. It does not assert acceptance. -/
structure Certified (F : PowerSeries ℚ) (t : ℚ) where
  cutoff : ℕ → ℕ
  accuracy : (Input.ofPowerSeries F t cutoff).EvaluatesTo (valueAt F t)
  run : ℕ → Bool
  sound : SinglePrimeGeneric.Sound (Input.ofPowerSeries F t cutoff).check run

namespace Certified

variable {F : PowerSeries ℚ} {t : ℚ} (V : Certified F t)

/-- Only p is supplied to the installed program. No level is an input. -/
def HaltsTrue (p : ℕ) : Prop := SinglePrimeGeneric.Halts V.run p

theorem haltsTrue_iff (p : ℕ) : V.HaltsTrue p ↔ V.run p = true :=
  SinglePrimeGeneric.halts_iff_true V.run p

/-- Retain the accepting prime itself for every d. -/
theorem same_prime {p : ℕ} (h : V.HaltsTrue p) :
    Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧
      (Input.ofPowerSeries F t V.cutoff).check d (p ^ k) = true := by
  obtain ⟨hp, hall⟩ := V.sound p h
  exact ⟨hp, fun d => (PrimeHarness.halts_iff _ p d).mp (hall d)⟩

end Certified

/-- The existential quantifier is confined to the premise of the implication. -/
theorem single_prime (F : PowerSeries ℚ) (t : ℚ) (V : Certified F t) :
    (∃ p : ℕ, Nat.Prime p ∧ V.HaltsTrue p) →
      Transcendental ℚ (valueAt F t) := by
  rintro ⟨p, hp, h⟩
  exact ((Input.ofPowerSeries F t V.cutoff).fixed_iff V.accuracy hp.two_le).mp
    (V.same_prime h).2

/-- Direct Boolean interface for a verified accepting computation. -/
theorem single_prime_bool (F : PowerSeries ℚ) (t : ℚ) (V : Certified F t) :
    (∃ p : ℕ, Nat.Prime p ∧ V.run p = true) →
      Transcendental ℚ (valueAt F t) := by
  rintro ⟨p, hp, h⟩
  exact single_prime F t V ⟨p, hp, (V.haltsTrue_iff p).mpr h⟩

namespace LinearSeries

variable {b : ℕ} (G : LinearSeries b)

/-- Instantiate both obligations from the coefficient recurrence and its
proved tail bound. There is no verifier hypothesis for this family. -/
def certified (hb : 1 < b) :
    Certified (PowerSeries.mk G.coeff) (b : ℚ)⁻¹ where
  cutoff := G.input.cutoff
  accuracy := by
    have hx : (Input.ofPowerSeries (PowerSeries.mk G.coeff) (b : ℚ)⁻¹
        G.input.cutoff).EvaluatesTo G.value := by
      rw [Input.of_mk]
      exact G.evaluates hb
    rw [valueAt_eq hx]
    exact hx
  run := G.run
  sound := by
    rw [Input.of_mk]
    exact G.verifier.sound

/-- For the explicit family, a single accepting prime is the whole premise. -/
theorem single_prime :
    (∃ p : ℕ, Nat.Prime p ∧ SinglePrimeGeneric.Halts G.run p) →
      Transcendental ℚ (valueAt (PowerSeries.mk G.coeff) (b : ℚ)⁻¹) := by
  rintro ⟨p, hp, h⟩
  have hb : 1 < b := PrimeDigits.Program.base_gt_one ((G.halts_iff p).mp h).1
  exact PrimeHarness.SeriesHarness.single_prime _ _ (G.certified hb) ⟨p, hp, h⟩

end LinearSeries

/-- A concrete witness for the series (1+2Z) times the ternary word series. -/
theorem example_at_one_third :
    Transcendental ℚ (valueAt (PowerSeries.mk exampleSeries.coeff) (1 / 3)) := by
  have ht : (1 / 3 : ℚ) = ((3 : ℕ) : ℚ)⁻¹ := by norm_num
  rw [ht]
  apply LinearSeries.single_prime exampleSeries
  exact ⟨7, by decide,
    (SinglePrimeGeneric.halts_iff_true exampleSeries.run 7).mpr (by decide)⟩

end PrimeHarness.SeriesHarness
