import PrimeRootDecomposition
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative density of the canonical prime roots

This module counts the actual roots and nonroots of `primeStep` among odd
primes. The counting partition, logarithmic limit, and the denominator's
Chebyshev lower bound are proved using mathlib.

The analytic numerator estimate remains an explicit theorem argument:
`NonrootSieveCountingBound`. It is the quantitative estimate
`N(X) <= C X log(log X) / (log X)^2`, not an axiom declaration and not a
proof of that estimate. Closing its uniform two-prime sieve derivation is
an outstanding upstream obligation. Accordingly, the final density-one
endpoint is conditional on this explicitly displayed counting bound.

No proof in this module uses `RECORD_SEED_IS_PRIME`.
Prepared source is not a native work-pass or final certification claim.
-/

open Filter
open scoped Topology

namespace PrimeSeedAdmissibility

/-- Odd primes at most `X`. -/
def oddPrimesUpTo (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun q => Nat.Prime q ∧ 3 ≤ q)

noncomputable def primeRootsUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (oddPrimesUpTo X).filter IsPrimeRoot

noncomputable def primeNonrootsUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (oddPrimesUpTo X).filter (fun q => ¬ IsPrimeRoot q)

def oddPrimeCount (X : ℕ) : ℕ := (oddPrimesUpTo X).card

noncomputable def rootCount (X : ℕ) : ℕ := (primeRootsUpTo X).card

noncomputable def nonrootCount (X : ℕ) : ℕ := (primeNonrootsUpTo X).card

theorem mem_oddPrimesUpTo {q X : ℕ} :
    q ∈ oddPrimesUpTo X ↔ q ≤ X ∧ Nat.Prime q ∧ 3 ≤ q := by
  simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
  omega

theorem mem_primeRootsUpTo {q X : ℕ} :
    q ∈ primeRootsUpTo X ↔ q ≤ X ∧ IsPrimeRoot q := by
  classical
  simp only [primeRootsUpTo, Finset.mem_filter, mem_oddPrimesUpTo]
  constructor
  · rintro ⟨⟨hX, _, _⟩, hroot⟩
    exact ⟨hX, hroot⟩
  · rintro ⟨hX, hroot⟩
    exact ⟨⟨hX, hroot.1, hroot.2.1⟩, hroot⟩

theorem mem_primeNonrootsUpTo {q X : ℕ} :
    q ∈ primeNonrootsUpTo X ↔ q ≤ X ∧ IsPrimeNonroot q := by
  classical
  simp only [primeNonrootsUpTo, Finset.mem_filter, mem_oddPrimesUpTo]
  constructor
  · rintro ⟨⟨hX, hq, h3⟩, hnot⟩
    rcases oddPrime_root_or_nonroot hq h3 with hroot | hnonroot
    · exact (hnot hroot).elim
    · exact ⟨hX, hnonroot⟩
  · rintro ⟨hX, hnonroot⟩
    exact ⟨⟨hX, hnonroot.1, hnonroot.2.1⟩,
      fun hroot => hroot.2.2 hnonroot.2.2⟩

/-- Exact partition: every odd prime is either a root or a nonroot. -/
theorem rootCount_add_nonrootCount (X : ℕ) :
    rootCount X + nonrootCount X = oddPrimeCount X := by
  classical
  exact Finset.card_filter_add_card_filter_not
    (s := oddPrimesUpTo X) IsPrimeRoot

theorem oddPrimesUpTo_eq_primesLE_erase (X : ℕ) :
    oddPrimesUpTo X = (Nat.primesLE X).erase 2 := by
  ext q
  simp only [mem_oddPrimesUpTo, Finset.mem_erase, Nat.mem_primesLE]
  constructor
  · rintro ⟨hX, hq, h3⟩
    exact ⟨by omega, hX, hq⟩
  · rintro ⟨hne, hX, hq⟩
    have h2 := hq.two_le
    exact ⟨hX, hq, by omega⟩

theorem oddPrimeCount_add_one_eq_primeCounting {X : ℕ} (hX : 2 ≤ X) :
    oddPrimeCount X + 1 = Nat.primeCounting X := by
  have hmem : 2 ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨hX, Nat.prime_two⟩
  simpa only [oddPrimeCount, oddPrimesUpTo_eq_primesLE_erase,
    Nat.primesLE_card_eq_primeCounting] using Finset.card_erase_add_one hmem

theorem oddPrimeCount_pos {X : ℕ} (hX : 3 ≤ X) : 0 < oddPrimeCount X := by
  apply Finset.card_pos.mpr
  exact ⟨3, mem_oddPrimesUpTo.mpr ⟨hX, Nat.prime_three, le_rfl⟩⟩

theorem root_fraction_eq_one_sub_nonroot_fraction {X : ℕ} (hX : 3 ≤ X) :
    (rootCount X : ℝ) / oddPrimeCount X =
      1 - (nonrootCount X : ℝ) / oddPrimeCount X := by
  have hpos : (0 : ℝ) < oddPrimeCount X := by
    exact_mod_cast oddPrimeCount_pos hX
  have hcount : (rootCount X : ℝ) + (nonrootCount X : ℝ) = oddPrimeCount X := by
    exact_mod_cast rootCount_add_nonrootCount X
  have hsum : (rootCount X : ℝ) / oddPrimeCount X +
      (nonrootCount X : ℝ) / oddPrimeCount X = 1 := by
    rw [← add_div, hcount, div_self (ne_of_gt hpos)]
  linarith

theorem tendsto_root_fraction_of_nonroot_fraction
    (h : Tendsto (fun X : ℕ => (nonrootCount X : ℝ) / oddPrimeCount X)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (rootCount X : ℝ) / oddPrimeCount X) atTop (𝓝 1) := by
  have hlim : Tendsto
      (fun X : ℕ => 1 - (nonrootCount X : ℝ) / oddPrimeCount X)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hX
  exact (root_fraction_eq_one_sub_nonroot_fraction hX).symm

/-- The logarithmic error rate tends to zero; no arithmetic input is used. -/
theorem tendsto_loglog_div_log_nat :
    Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog

/-- An eventual Chebyshev lower bound for the actual odd-prime counting
function. This discharges the denominator estimate without a new hypothesis. -/
theorem eventually_oddPrimeCount_lower :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) * (X : ℝ) / Real.log (X : ℝ) ≤ oddPrimeCount X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst : Tendsto (fun X : ℕ => Real.log 2 / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto
      (fun X : ℕ => Real.log 2 / (X : ℝ) +
        2 * (Real.log (X : ℝ) / (X : ℝ))) atTop (𝓝 0) := by
    simpa using hconst.add (tendsto_const_nhds.mul hlog)
  have hsmall : ∀ᶠ X : ℕ in atTop,
      Real.log 2 / (X : ℝ) + 2 * (Real.log (X : ℝ) / (X : ℝ)) < Real.log 2 / 2 :=
    hlim.eventually (Iio_mem_nhds (half_pos hlog2))
  filter_upwards [hsmall, eventually_ge_atTop (3 : ℕ)] with X hs hX
  have hx3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hxpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hsmall_mul : Real.log 2 + 2 * Real.log (X : ℝ) <
      (Real.log 2 / 2) * (X : ℝ) := by
    apply (div_lt_iff₀ hxpos).mp
    simpa only [add_div, mul_div_assoc] using hs
  have hshift : Real.log ((X : ℝ) + 1) ≤ Real.log 2 + Real.log (X : ℝ) := by
    calc
      Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) (ne_of_gt hxpos)
  have hcheb : (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) ≤
      (Nat.primeCounting X : ℝ) * Real.log (X : ℝ) :=
    (div_le_iff₀ hL).mp (Chebyshev.pi_ge X)
  have hcount : (Nat.primeCounting X : ℝ) = (oddPrimeCount X : ℝ) + 1 := by
    exact_mod_cast (oddPrimeCount_add_one_eq_primeCounting (by omega : 2 ≤ X)).symm
  rw [hcount] at hcheb
  apply (div_le_iff₀ hL).mpr
  nlinarith

/-- The explicit analytic counting estimate still required upstream.
This definition declares a proposition, not an axiom or a supplied proof. -/
def NonrootSieveCountingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (nonrootCount X : ℝ) ≤
      C * (X : ℝ) * Real.log (Real.log (X : ℝ)) / (Real.log (X : ℝ)) ^ 2

private theorem ratio_bound_of_counting_estimates
    {n a C c x L E : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hx : 0 < x) (hL : 0 < L) (hE : 0 ≤ E)
    (hupper : n ≤ C * x * E / L ^ 2) (hlower : c * x / L ≤ a) :
    n / a ≤ (C / c) * (E / L) := by
  have ha : 0 < a := lt_of_lt_of_le (div_pos (mul_pos hc hx) hL) hlower
  have hscale : 0 ≤ (C / c) * (E / L) :=
    mul_nonneg (div_nonneg hC hc.le) (div_nonneg hE hL.le)
  have hscaled := mul_le_mul_of_nonneg_left hlower hscale
  have heq : ((C / c) * (E / L)) * (c * x / L) = C * x * E / L ^ 2 := by
    field_simp [ne_of_gt hc, ne_of_gt hL]
    <;> ring
  rw [heq] at hscaled
  exact (div_le_iff₀ ha).mpr (hupper.trans hscaled)

theorem eventually_nonroot_fraction_le_of_sieve_bound
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ X : ℕ in atTop, (nonrootCount X : ℝ) ≤
      C * (X : ℝ) * Real.log (Real.log (X : ℝ)) / (Real.log (X : ℝ)) ^ 2) :
    ∀ᶠ X : ℕ in atTop,
      (nonrootCount X : ℝ) / oddPrimeCount X ≤
        (C / (Real.log 2 / 2)) *
          (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, eventually_oddPrimeCount_lower,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop (3 : ℕ)] with X hb hp hlogX hX
  have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  exact ratio_bound_of_counting_estimates hC.le
    (half_pos (Real.log_pos (by norm_num))) hx
    (lt_of_lt_of_le zero_lt_one hlogX) (Real.log_nonneg hlogX) hb hp

theorem tendsto_nonroot_fraction_of_sieve_bound (hbound : NonrootSieveCountingBound) :
    Tendsto (fun X : ℕ => (nonrootCount X : ℝ) / oddPrimeCount X)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hbound
  have hupper := eventually_nonroot_fraction_le_of_sieve_bound hC hb
  have hlim : Tendsto
      (fun X : ℕ => (C / (Real.log 2 / 2)) *
        (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_loglog_div_log_nat
  exact squeeze_zero' (Filter.Eventually.of_forall (fun X => by positivity)) hupper hlim

/-- Density one among the odd primes, conditional precisely on the
quantitative nonroot counting estimate. No new axiom is introduced. -/
theorem PRIME_ROOT_DENSITY_ONE_OF_SIEVE_BOUND (hbound : NonrootSieveCountingBound) :
    Tendsto (fun X : ℕ => (rootCount X : ℝ) / oddPrimeCount X) atTop (𝓝 1) :=
  tendsto_root_fraction_of_nonroot_fraction
    (tendsto_nonroot_fraction_of_sieve_bound hbound)

/-- The quantitative defect bound corresponding to density one. -/
theorem PRIME_ROOT_DENSITY_ERROR_OF_SIEVE_BOUND (hbound : NonrootSieveCountingBound) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      0 ≤ 1 - (rootCount X : ℝ) / oddPrimeCount X ∧
      1 - (rootCount X : ℝ) / oddPrimeCount X ≤
        D * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hbound
  refine ⟨C / (Real.log 2 / 2),
    div_pos hC (half_pos (Real.log_pos (by norm_num))), ?_⟩
  filter_upwards [eventually_nonroot_fraction_le_of_sieve_bound hC hb,
    eventually_ge_atTop (3 : ℕ)] with X hupper hX
  rw [root_fraction_eq_one_sub_nonroot_fraction hX]
  have hnonneg : 0 ≤ (nonrootCount X : ℝ) / oddPrimeCount X := by positivity
  constructor <;> linarith

end PrimeSeedAdmissibility
