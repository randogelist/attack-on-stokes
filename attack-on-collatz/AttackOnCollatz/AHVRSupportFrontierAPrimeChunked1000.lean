import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Proposition-level assembly of a cutoff-1000 certificate

The ten Boolean checks are independent kernel obligations. The capstone below
uses their proposition-level soundness and never asks Lean to normalize one
monolithic cutoff-1000 Boolean expression.
-/

/-- Uniform fuel used by the 100-wide chunks. -/
def frontierAPrimeChunkFuel1000 : ℕ := 200

/-- Ten independently checked interval certificates covering `[0,1000]`. -/
structure FrontierAPrimeChunked1000Witness27 where
  block000_100 :
    frontierAGeneratedPrimeIntervalCheck27 0 100
      frontierAPrimeChunkFuel1000 = true
  block101_200 :
    frontierAGeneratedPrimeIntervalCheck27 101 200
      frontierAPrimeChunkFuel1000 = true
  block201_300 :
    frontierAGeneratedPrimeIntervalCheck27 201 300
      frontierAPrimeChunkFuel1000 = true
  block301_400 :
    frontierAGeneratedPrimeIntervalCheck27 301 400
      frontierAPrimeChunkFuel1000 = true
  block401_500 :
    frontierAGeneratedPrimeIntervalCheck27 401 500
      frontierAPrimeChunkFuel1000 = true
  block501_600 :
    frontierAGeneratedPrimeIntervalCheck27 501 600
      frontierAPrimeChunkFuel1000 = true
  block601_700 :
    frontierAGeneratedPrimeIntervalCheck27 601 700
      frontierAPrimeChunkFuel1000 = true
  block701_800 :
    frontierAGeneratedPrimeIntervalCheck27 701 800
      frontierAPrimeChunkFuel1000 = true
  block801_900 :
    frontierAGeneratedPrimeIntervalCheck27 801 900
      frontierAPrimeChunkFuel1000 = true
  block901_1000 :
    frontierAGeneratedPrimeIntervalCheck27 901 1000
      frontierAPrimeChunkFuel1000 = true

namespace FrontierAPrimeChunked1000Witness27

/-- Every prime through 1000 reaches one from the ten independent blocks. -/
theorem reachesOne
    (W : FrontierAPrimeChunked1000Witness27)
    {p : ℕ} (hp : Nat.Prime p) (hpLe : p ≤ 1000) : ReachesOne p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    by_cases h100 : p ≤ 100
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block000_100 hp hpgt (Nat.zero_le p) h100
    by_cases h200 : p ≤ 200
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block101_200 hp hpgt (by omega) h200
    by_cases h300 : p ≤ 300
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block201_300 hp hpgt (by omega) h300
    by_cases h400 : p ≤ 400
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block301_400 hp hpgt (by omega) h400
    by_cases h500 : p ≤ 500
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block401_500 hp hpgt (by omega) h500
    by_cases h600 : p ≤ 600
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block501_600 hp hpgt (by omega) h600
    by_cases h700 : p ≤ 700
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block601_700 hp hpgt (by omega) h700
    by_cases h800 : p ≤ 800
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block701_800 hp hpgt (by omega) h800
    by_cases h900 : p ≤ 900
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block801_900 hp hpgt (by omega) h900
    · exact frontierAPrime_reaches_one_of_intervalCheck
        W.block901_1000 hp hpgt (by omega) hpLe

end FrontierAPrimeChunked1000Witness27

/-- Public formal closure from ten independently checked chunks. -/
theorem FRONTIER_A_PRIME_CUTOFF_1000_OF_CHUNKED_WITNESS
    (W : FrontierAPrimeChunked1000Witness27) :
    ∀ p : ℕ, Nat.Prime p → p ≤ 1000 → ReachesOne p := by
  intro p hp hpLe
  exact W.reachesOne hp hpLe

end AttackOnCollatz
