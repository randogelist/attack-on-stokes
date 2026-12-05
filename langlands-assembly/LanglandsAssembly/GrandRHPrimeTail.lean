import LanglandsAssembly.GrandRHAxiomTransport

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace GrandRHPrimeTail

open GrandRHArithmeticSkeleton GrandRHAxiomTransport

/-!
# Prime–Laguerre truncation via a summable termwise majorant

This source candidate depends only on the already-built arithmetic skeleton
and historical axiom transport. The exact Euler-product identity,
absolute prime moment, and explicit termwise Laguerre envelope are
separated. No new custom axiom or RH-level hypothesis is hidden here.
-/

/-- A generic quantitative tail estimate for an actual convergent complex
series. The finite head is removed by subtracting a finitely supported
sequence, so no additional sum-rearrangement provider is needed. -/
theorem norm_sub_finsetSum_le_majorant
    (f : ℕ → ℂ) (s : ℂ) (S : Finset ℕ) (w : ℕ → ℝ) (R : ℝ)
    (hf : HasSum f s) (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n)
    (hR : 0 ≤ R) (hbound : ∀ n : ℕ, n ∉ S → ‖f n‖ ≤ R * w n) :
    ‖s - ∑ n ∈ S, f n‖ ≤ R * ∑' n : ℕ, w n := by
  classical
  let head : ℕ → ℂ := fun n => if n ∈ S then f n else 0
  have hh : HasSum head (∑ n ∈ S, head n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by simp [head, hn])
  have he : (∑ n ∈ S, head n) = ∑ n ∈ S, f n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [head, hn]
  rw [he] at hh
  have hdiff : HasSum (fun n => f n - head n) (s - ∑ n ∈ S, f n) :=
    hf.sub hh
  have hd : ∀ n : ℕ, ‖f n - head n‖ ≤ R * w n := by
    intro n
    by_cases hn : n ∈ S
    · simpa [head, hn] using mul_nonneg hR (hw0 n)
    · simpa [head, hn] using hbound n hn
  exact hdiff.norm_le_of_bounded (hw.hasSum.mul_left R) hd

def fullPrimeTerm (A : AutomorphicData) (D : A.Datum) (k n : ℕ) : ℂ :=
  if 2 ≤ n then primeLaguerreTerm A D k n else 0

/-- Absolute logarithmic-derivative moment at sigma=5/4. The n<2 terms
are explicitly zero, matching the registered prime-power cutoff. -/
def absolutePrimeWeight (A : AutomorphicData) (D : A.Datum) (n : ℕ) : ℝ :=
  if 2 ≤ n then ‖A.vonMangoldt D n‖ / Real.rpow (n : ℝ) (5 / 4 : ℝ)
  else 0

def AbsolutePrimeMomentSummability (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, Summable (absolutePrimeWeight A D)

theorem absolutePrimeWeight_nonneg (A : AutomorphicData) (D : A.Datum) (n : ℕ) :
    0 ≤ absolutePrimeWeight A D n := by
  by_cases hn : 2 ≤ n
  · rw [absolutePrimeWeight, if_pos hn]
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · simp [absolutePrimeWeight, hn]

/-- Explicit termwise envelope. The on-paper derivation from the Laguerre
generating series and exp(4k) cutoff is in GRAND_RH_PRIME_TAIL.md.
Its scalar formalization is still external to this receiving lemma. -/
def LaguerreTailEnvelope (A : AutomorphicData) : Prop :=
  ∀ (D : A.Datum) (k n : ℕ), n ∉ Finset.Icc 2 (primeCutoff k) →
    ‖fullPrimeTerm A D k n‖ ≤
      (677 / 1000 : ℝ) ^ k * ((25 / 16 : ℝ) * absolutePrimeWeight A D n)

/-- Derive the precise frozen exponential-tail interface from the actual
Euler coefficient identity and the summable per-term majorant. -/
theorem exponentialTail_of_primeMoment (A : AutomorphicData)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A) : ExponentialTail A := by
  intro D
  let w : ℕ → ℝ := fun n => (25 / 16 : ℝ) * absolutePrimeWeight A D n
  have hw : Summable w := (P D).mul_left _
  have hn : ∀ n, 0 ≤ w n :=
    fun n => mul_nonneg (by norm_num) (absolutePrimeWeight_nonneg A D n)
  refine ⟨5 * (∑' n : ℕ, w n), mul_nonneg (by norm_num) (tsum_nonneg hn), ?_⟩
  intro k
  let S : Finset ℕ := Finset.Icc 2 (primeCutoff k)
  have hf : HasSum (fullPrimeTerm A D k)
      ((poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5) := by
    simpa only [fullPrimeTerm] using I D k
  have htail :
      ‖(poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5 -
        ∑ n ∈ S, fullPrimeTerm A D k n‖ ≤
        (677 / 1000 : ℝ) ^ k * ∑' n : ℕ, w n :=
    norm_sub_finsetSum_le_majorant _ _ S w _
      hf hw hn (pow_nonneg (by norm_num) k) (fun n h => E D k n h)
  have hhead : (∑ n ∈ S, fullPrimeTerm A D k n) =
      ∑ n ∈ Finset.Icc 2 (primeCutoff k), primeLaguerreTerm A D k n := by
    apply Finset.sum_congr rfl
    intro n h
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp (show n ∈ Finset.Icc 2 (primeCutoff k) from h)).1
    simp [fullPrimeTerm, h2]
  have hid :
      taylorCoefficient A D k - finitePrimeLaguerre A D k =
        (-5 : ℂ) * ((poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5 -
          ∑ n ∈ S, fullPrimeTerm A D k n) := by
    rw [hhead]
    unfold finitePrimeLaguerre
    ring
  rw [hid, norm_mul]
  have h5 : ‖(-5 : ℂ)‖ = 5 := by simp
  rw [h5]
  calc
    _ ≤ 5 * ((677 / 1000 : ℝ) ^ k * ∑' n : ℕ, w n) :=
      mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = _ := by ring

/-- The arithmetic receiving root no longer assumes ExponentialTail as a
standalone field. The remaining analytic inputs are named explicitly. -/
theorem GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_PRIME_MOMENT
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A) (obs : TaylorObstruction A)
    (h : AutomorphicHVRTransfer A registeredHVR) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_REGISTERED_HVR A C U coverage
    (exponentialTail_of_primeMoment A I P E) obs h

end GrandRHPrimeTail
end LanglandsAssembly
