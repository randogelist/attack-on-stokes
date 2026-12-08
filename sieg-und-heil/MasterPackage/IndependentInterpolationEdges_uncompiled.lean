import MasterPackage.InterpolatingSeriesBKQRHerglotzRib
import MasterPackage.AffineCorrelationSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentInterpolationEdges

open SectorIdentity
open FiveFormulations
open MomentBKQRRib
open ChallengerDefinitions
open AffineCorrelationSectorGPRib
open BKQRHerglotzSamplingRib
open SeriesExpansionBKQRHerglotzRib
open InterpolatingSeriesBKQRHerglotzRib
open CoefficientExpansionBKQRHerglotzRib
open TruncatedBKQRHerglotzRib
open FiniteBKQRHerglotzRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The old exact Kronecker interpolation plus a global reciprocal tail bound
forces a global bound on every raw BKQR coordinate. This is incompatible
with literal affine correlation data already at cutoff 1.
The replacement retains exact sampling and uses only sector/sample-local
tail majorants, which are sufficient for the existing truncation theorem.
-/

theorem UNIFORM_INTERPOLATION_BOUNDS_PLUS_MOMENTS
    (B : BKQRData) (H : HerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion B H)
    (sector : MasterSector) (r m : ℕ) :
    |B.plusMoment sector r m| ≤ S.series.constant := by
  have hb := S.series.profile_series_dist_le 0 sector r (plusSample m)
  rw [← S.series.profile_eq_series sector r (plusSample m),
    S.profile_plusSample sector r m] at hb
  simpa [coefficientProfileApprox, dist_eq_norm, Real.norm_eq_abs] using hb

/-- An eligible singleton can take any given prime value at n=1. -/
def singletonPrimeSystem (p : ℕ) : FiniteAffineSystem where
  forms := {⟨p - 1, 1⟩}

theorem singletonPrimeSystem_eligible (p : ℕ) (hp : p.Prime) :
    (singletonPrimeSystem p).Eligible := by
  refine ⟨?_, ?_, ?_⟩
  · simp [FiniteAffineSystem.Nonempty, singletonPrimeSystem]
  · intro L hL
    have hL' : L = (⟨p - 1, 1⟩ : AffineForm) := by
      simpa [singletonPrimeSystem] using hL
    subst L
    change 0 < p - 1
    have := hp.two_le
    omega
  · intro q hq
    refine ⟨0, hq.pos, ?_⟩
    intro L hL
    have hL' : L = (⟨p - 1, 1⟩ : AffineForm) := by
      simpa [singletonPrimeSystem] using hL
    subst L
    simp [AffineForm.eval, Nat.mod_eq_of_lt hq.one_lt]

theorem singletonPrimeSystem_correlation_one (p : ℕ) (hp : p.Prime) :
    (singletonPrimeSystem p).weightedCorrelation 1 = Real.log (p : ℝ) := by
  have hI : Finset.Icc (1 : ℕ) 1 = ({1} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [FiniteAffineSystem.weightedCorrelation, hI, Finset.sum_singleton]
  simp only [FiniteAffineSystem.mangoldtProduct, singletonPrimeSystem,
    Finset.prod_singleton, AffineForm.eval, mul_one]
  rw [show p - 1 + 1 = p by have := hp.two_le; omega,
    ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem singletonPrimeSystem_trace_one (p : ℕ) (hp : p.Prime) :
    affineCorrelationTraceValue
      (affineCorrelationTaskCode (singletonPrimeSystem p)) 1 =
        Real.log (p : ℝ) := by
  classical
  simp [affineCorrelationTraceValue, singletonPrimeSystem_eligible p hp,
    singletonPrimeSystem_correlation_one p hp]

theorem AFFINE_CORRELATION_TRACE_UNBOUNDED_AT_ONE (C : ℝ) :
    ∃ m : ℕ, C < affineCorrelationTraceValue m 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp C)
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  have hpc : Real.exp C < (p : ℝ) :=
    hn.trans_le (by exact_mod_cast hnp)
  have hl := Real.log_lt_log (Real.exp_pos C) hpc
  rw [Real.log_exp] at hl
  exact ⟨affineCorrelationTaskCode (singletonPrimeSystem p),
    by rw [singletonPrimeSystem_trace_one p hp]; exact hl⟩

/-- Strong negative edge: no inhabitant of the old interpolation provider
can exist for a tower identified with the literal affine-correlation data. -/
theorem NO_GLOBAL_UNIFORM_INTERPOLATION_OF_AFFINE_TOWER
    (M : HausdorffMomentData)
    (I : AffineCorrelationHausdorffIdentification M)
    (H : HerglotzData) :
    ¬ Nonempty (BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData M) H) := by
  rintro ⟨S⟩
  obtain ⟨m, hm⟩ :=
    AFFINE_CORRELATION_TRACE_UNBOUNDED_AT_ONE S.series.constant
  have hb := UNIFORM_INTERPOLATION_BOUNDS_PLUS_MOMENTS
    (derivedBKQRData M) H S .affineCorrelation 1 m
  change |M.moment .affineCorrelation 1 m| ≤ S.series.constant at hb
  rw [I.moment_eq 1 m] at hb
  exact (not_lt_of_ge ((le_abs_self _).trans hb)) hm

/-- Local majorants repair the specific global-boundedness obstruction.
Their existence and the genuine analytic realization remain separate. -/
structure LocalTailExpansion (B : BKQRData) (H : HerglotzData) where
  plusCoeff : ℂ → ℕ → ℂ
  minusCoeff : ℂ → ℕ → ℂ
  bound : MasterSector → ℂ → ℕ → ℝ
  small : ∀ sector z ε, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → bound sector z n < ε
  profile_le : ∀ N sector r z,
    dist (H.profile sector r z)
      (coefficientProfileApprox B plusCoeff minusCoeff N sector r z) ≤
        bound sector z N
  target_le : ∀ N sector z,
    dist (coefficientTargetApprox B plusCoeff minusCoeff N sector z)
      (H.targetProfile sector z) ≤ bound sector z N

def LocalTailExpansion.toTruncation
    {B : BKQRData} {H : HerglotzData} (L : LocalTailExpansion B H) :
    HerglotzTruncationData H where
  profileApprox := coefficientProfileApprox B L.plusCoeff L.minusCoeff
  targetApprox := coefficientTargetApprox B L.plusCoeff L.minusCoeff
  profile_uniform := by
    intro sector z ε hε
    obtain ⟨N, hN⟩ := L.small sector z ε hε
    exact ⟨N, fun n hn r => (L.profile_le n sector r z).trans_lt (hN n hn)⟩
  target_tendsto := by
    intro sector z
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := L.small sector z ε hε
    exact ⟨N, fun n hn => (L.target_le n sector z).trans_lt (hN n hn)⟩

def LocalTailExpansion.toRepresentation
    {B : BKQRData} {H : HerglotzData} (L : LocalTailExpansion B H) :
    BKQRHerglotzTruncationRepresentation B H where
  truncation := L.toTruncation
  finiteRepresentation := fun N => {
    support := fun _ => Finset.range N
    plusCoeff := L.plusCoeff
    minusCoeff := L.minusCoeff
    profile_eq := by intros; rfl
    target_eq := by intros; rfl
  }

/-- Full equivalence without a globally uniform bound on the raw samples. -/
theorem BKQR_IFF_HERGLOTZ_OF_LOCAL_TAILS
    (B : BKQRData) (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (L : LocalTailExpansion B H) (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_TRUNCATION_REPRESENTATION
    B H I L.toRepresentation sector

#print axioms NO_GLOBAL_UNIFORM_INTERPOLATION_OF_AFFINE_TOWER
#print axioms BKQR_IFF_HERGLOTZ_OF_LOCAL_TAILS

end MasterPackage.IndependentInterpolationEdges
