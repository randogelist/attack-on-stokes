import LanglandsAssembly.GrandRHArithmeticSkeleton
import LanglandsAssembly.ATierableAxiomEndpoints
import LanglandsAssembly.PoissonLelongCore

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LanglandsAssembly
namespace GrandRHAxiomTransport

open GrandRHArithmeticSkeleton

/-!
# Historical HVR and AHVRPNT inputs for GRAND_RH

The only selected historical axioms used here are projections of the existing
ATierableAxiomEndpoints registry. New automorphic transfer conditions remain
ordinary explicit arguments, never new axioms asserting the target.
-/

/-- Use the reciprocal disk radius b=1/r>1. -/
def weightedCoefficient (c : ℕ → ℂ) (b : ℝ) (k : ℕ) : ℂ :=
  c k / (b : ℂ) ^ k

theorem norm_weightedCoefficient (c : ℕ → ℂ) (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ‖weightedCoefficient c b k‖ = ‖c k‖ / b ^ k := by
  rw [weightedCoefficient, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hb]

/-- Genuine Hermitian two-coordinate quadratic form, evaluated in ℝ. -/
def pairQuadratic (M : ℝ) (a x y : ℂ) : ℝ :=
  M * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * (star x * a * y).re

def PairPositive (M : ℝ) (a : ℂ) : Prop :=
  ∀ x y : ℂ, 0 ≤ pairQuadratic M a x y

/-- Two-point positivity bounds the absolute value of the moment. -/
theorem norm_le_of_pairPositive {M : ℝ} {a : ℂ}
    (hM : 0 ≤ M) (h : PairPositive M a) : ‖a‖ ≤ M := by
  by_cases ha : a = 0
  · simpa [ha] using hM
  · have hnorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hprod : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.star_def, Complex.sq_norm] using
        (Complex.normSq_eq_conj_mul_self (z := a)).symm
    have hynorm : ‖((-‖a‖ : ℝ) : ℂ)‖ = ‖a‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (norm_nonneg a)]
    have hreal :
        (star a * a * ((-‖a‖ : ℝ) : ℂ)).re = -(‖a‖ ^ 2 * ‖a‖) := by
      rw [hprod, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have ht := h a ((-‖a‖ : ℝ) : ℂ)
    unfold pairQuadratic at ht
    rw [hynorm, hreal] at ht
    have hp : 0 ≤ 2 * ‖a‖ ^ 2 * (M - ‖a‖) := by
      nlinarith only [ht]
    by_contra hbad
    have hneg : M - ‖a‖ < 0 := sub_neg.mpr (lt_of_not_ge hbad)
    have hfactor : 0 < 2 * ‖a‖ ^ 2 := by positivity
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hfactor hneg)

/-- The converse uses the norm bound and the square of the norm difference. -/
theorem pairPositive_of_norm_le {M : ℝ} {a : ℂ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) : PairPositive M a := by
  intro x y
  have hn : ‖star x * a * y‖ = ‖x‖ * ‖a‖ * ‖y‖ := by
    simp
  have hbound : ‖star x * a * y‖ ≤ ‖x‖ * M * ‖y‖ := by
    rw [hn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (norm_nonneg x)) (norm_nonneg y)
  have hc : -(‖x‖ * M * ‖y‖) ≤ (star x * a * y).re := calc
    _ ≤ -‖star x * a * y‖ := neg_le_neg hbound
    _ ≤ -|(star x * a * y).re| := neg_le_neg (Complex.abs_re_le_norm _)
    _ ≤ _ := neg_abs_le _
  have hs : 0 ≤ M * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg hM (sq_nonneg _)
  unfold pairQuadratic
  nlinarith only [hc, hs]

def PositivePairs (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ M : ℝ, 0 ≤ M ∧
    ∀ k : ℕ, 0 < k → PairPositive M (weightedCoefficient c b k)

theorem subexponential_of_positivePairs (c : ℕ → ℂ)
    (h : PositivePairs c) : Subexponential c := by
  intro b hb
  obtain ⟨M, hM, hp⟩ := h b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  refine ⟨M + ‖c 0‖, add_nonneg hM (norm_nonneg _), ?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, mul_one]
    linarith
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hnorm := norm_le_of_pairPositive hM (hp k hkpos)
    rw [norm_weightedCoefficient c b hb0 k] at hnorm
    have hstep : ‖c k‖ ≤ M * b ^ k :=
      (div_le_iff₀ (pow_pos hb0 k)).mp hnorm
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg (c 0)]) (pow_nonneg (le_of_lt hb0) k))

theorem positivePairs_of_subexponential (c : ℕ → ℂ)
    (h : Subexponential c) : PositivePairs c := by
  intro b hb
  obtain ⟨M, hM, hbound⟩ := h b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  refine ⟨M, hM, ?_⟩
  intro k _
  apply pairPositive_of_norm_le hM
  rw [norm_weightedCoefficient c b hb0 k]
  exact (div_le_iff₀ (pow_pos hb0 k)).mpr (hbound k)

theorem positivePairs_iff_subexponential (c : ℕ → ℂ) :
    PositivePairs c ↔ Subexponential c :=
  ⟨subexponential_of_positivePairs c, positivePairs_of_subexponential c⟩

/-- Finite Toeplitz quadratic form: diagonal energy and upper-triangle part. -/
def vectorEnergy (S : Finset ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ i ∈ S, ‖x i‖ ^ 2

def offDiagonalForm (c : ℕ → ℂ) (b : ℝ) (S : Finset ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S,
    if i < j then 2 * (star (x i) * weightedCoefficient c b (j - i) * x j).re
    else 0

def ToeplitzPositiveAt (c : ℕ → ℂ) (b M : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (x : ℕ → ℂ),
    0 ≤ M * vectorEnergy S x + offDiagonalForm c b S x

def PositiveToeplitz (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ M : ℝ, 0 ≤ M ∧ ToeplitzPositiveAt c b M

/-- The new automorphic HVR input: uniform lower bound by the exact historical
variation at the finite support size. No zero-line proposition is a field. -/
def HVRTransfer (V : HVRBernsteinGrowth) (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (S : Finset ℕ) (x : ℕ → ℂ),
      -(M * V.actualVariation S.card) * vectorEnergy S x ≤ offDiagonalForm c b S x

theorem positiveToeplitz_of_hvrTransfer (V : HVRBernsteinGrowth) (c : ℕ → ℂ)
    (h : HVRTransfer V c) : PositiveToeplitz c := by
  intro b hb
  obtain ⟨M, hM, ht⟩ := h b hb
  refine ⟨M, hM, ?_⟩
  intro S x
  have hh := ht S x
  rw [V.variation_one, mul_one] at hh
  linarith

/-- Restrict the full Toeplitz form to support {0,k}. -/
theorem pairPositive_of_toeplitzPositiveAt (c : ℕ → ℂ) (b M : ℝ)
    (h : ToeplitzPositiveAt c b M) (k : ℕ) (hk : 0 < k) :
    PairPositive M (weightedCoefficient c b k) := by
  classical
  intro x y
  have h0k : 0 ≠ k := ne_of_lt hk
  let S : Finset ℕ := {0, k}
  let v : ℕ → ℂ := fun i => if i = 0 then x else y
  have hv := h S v
  have he : vectorEnergy S v = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp [vectorEnergy, S, v, Finset.sum_insert, h0k, Ne.symm h0k]
  have hoff : offDiagonalForm c b S v =
      2 * (star x * weightedCoefficient c b k * y).re := by
    simp [offDiagonalForm, S, v, Finset.sum_insert, h0k, Ne.symm h0k, hk]
  rw [he, hoff] at hv
  exact hv

theorem positivePairs_of_positiveToeplitz (c : ℕ → ℂ)
    (h : PositiveToeplitz c) : PositivePairs c := by
  intro b hb
  obtain ⟨M, hM, ht⟩ := h b hb
  exact ⟨M, hM, fun k hk => pairPositive_of_toeplitzPositiveAt c b M ht k hk⟩

theorem subexponential_of_hvrTransfer (V : HVRBernsteinGrowth) (c : ℕ → ℂ)
    (h : HVRTransfer V c) : Subexponential c :=
  subexponential_of_positivePairs c
    (positivePairs_of_positiveToeplitz c (positiveToeplitz_of_hvrTransfer V c h))

/-- The measure-level AAUR interface, with actual positive measures supported
on the unit circle. Herglotz construction is explicitly external. -/
structure CircleMomentWitness (c : ℕ → ℂ) (b : ℝ) where
  measure : Measure ℂ
  finite : IsFiniteMeasure measure
  onCircle : ∀ᵐ z ∂measure, ‖z‖ = 1
  moments : ∀ k : ℕ, 0 < k →
    weightedCoefficient c b k = ∫ z : ℂ, z ^ k ∂measure

def CircleMoments (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → Nonempty (CircleMomentWitness c b)

def HerglotzProvider (c : ℕ → ℂ) : Prop :=
  ∀ b M : ℝ, 1 < b → 0 ≤ M → ToeplitzPositiveAt c b M →
    Nonempty (CircleMomentWitness c b)

theorem circleMoments_of_toeplitz (c : ℕ → ℂ)
    (H : HerglotzProvider c) (h : PositiveToeplitz c) : CircleMoments c := by
  intro b hb
  obtain ⟨M, hM, ht⟩ := h b hb
  exact H b M hb hM ht

theorem positivePairs_of_circleMoments (c : ℕ → ℂ)
    (h : CircleMoments c) : PositivePairs c := by
  intro b hb
  obtain ⟨P⟩ := h b hb
  let M : ℝ := ∫ z : ℂ, (1 : ℝ) ∂P.measure
  have hM : 0 ≤ M := by
    exact integral_nonneg (fun _ => zero_le_one)
  refine ⟨M, hM, ?_⟩
  intro k hk
  apply pairPositive_of_norm_le hM
  rw [P.moments k hk]
  calc
    ‖∫ z : ℂ, z ^ k ∂P.measure‖ ≤ ∫ z : ℂ, ‖z ^ k‖ ∂P.measure :=
      norm_integral_le_integral_norm _
    _ = M := by
      apply integral_congr_ae
      filter_upwards [P.onCircle] with z hz
      rw [norm_pow, hz, one_pow]

/-- Genuine Hilbert-space unitary-orbit representation gives the same moment
bound by Cauchy–Schwarz. This is the operator-level receiving lemma; the
specific L²(circle,measure) multiplication-operator construction is external. -/
theorem positivePairs_at_of_unitaryOrbit
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℕ → ℂ) (b : ℝ) (U : H ≃ₗᵢ[ℂ] H) (v : H) (orbit : ℕ → H)
    (hzero : orbit 0 = v) (hsucc : ∀ k : ℕ, orbit (k + 1) = U (orbit k))
    (hmoment : ∀ k : ℕ, 0 < k →
      weightedCoefficient c b k = inner ℂ v (orbit k)) :
    ∀ k : ℕ, 0 < k → PairPositive (‖v‖ ^ 2) (weightedCoefficient c b k) := by
  have hn : ∀ k : ℕ, ‖orbit k‖ = ‖v‖ := by
    intro k
    induction k with
    | zero => rw [hzero]
    | succ k ih => rw [hsucc, U.norm_map, ih]
  intro k hk
  apply pairPositive_of_norm_le (sq_nonneg _)
  rw [hmoment k hk]
  calc
    ‖inner ℂ v (orbit k)‖ ≤ ‖v‖ * ‖orbit k‖ :=
      norm_inner_le_norm v (orbit k)
    _ = ‖v‖ ^ 2 := by rw [hn k, pow_two]

/-- Direct reuse of the exact existing HVR axiom, not a duplicate declaration. -/
abbrev registeredHVR : HVRBernsteinGrowth :=
  ATierableAxiomEndpoints.hvrBernsteinEndpoint

def AutomorphicHVRTransfer (A : AutomorphicData) (V : HVRBernsteinGrowth) : Prop :=
  ∀ D : A.Datum, HVRTransfer V (finitePrimeLaguerre A D)

theorem finiteArithmeticBound_of_hvr (A : AutomorphicData) (V : HVRBernsteinGrowth)
    (h : AutomorphicHVRTransfer A V) : FiniteArithmeticBound A :=
  fun D => subexponential_of_hvrTransfer V (finitePrimeLaguerre A D) (h D)

theorem GRAND_RH_FROM_REGISTERED_HVR (A : AutomorphicData)
    (E : ForwardConditions A) (h : AutomorphicHVRTransfer A registeredHVR) :
    GRAND_RH A :=
  GRAND_RH_CONDITIONAL_FORMAL_CLOSURE A E
    (finiteArithmeticBound_of_hvr A registeredHVR h)

/-! Literal completed-zero target: avoid silently identifying all uncompleted
strip zeros with nontrivial completed zeros (archimedean cancellations). -/
structure CompletedData (A : AutomorphicData) where
  completion : A.Datum → ℂ → ℂ
  strip : ∀ (D : A.Datum) (ρ : ℂ), completion D ρ = 0 →
    0 < ρ.re ∧ ρ.re < 1
  rightReadout : ∀ (D : A.Datum) (ρ : ℂ), completion D ρ = 0 →
    (1 : ℝ) / 2 < ρ.re → A.standardL D ρ = 0
  reflectedZero : ∀ (D : A.Datum) (ρ : ℂ), completion D ρ = 0 →
    completion (A.dual D) (1 - ρ) = 0

def GRAND_RH_COMPLETED {A : AutomorphicData} (C : CompletedData A) : Prop :=
  ∀ (D : A.Datum) (ρ : ℂ), C.completion D ρ = 0 → ρ.re = (1 : ℝ) / 2

theorem rightZeroFree_of_finiteArithmeticBound (A : AutomorphicData)
    (tail : ExponentialTail A) (obstruction : TaylorObstruction A)
    (h : FiniteArithmeticBound A) : RightZeroFree A := by
  intro D
  exact rightZeroFreeAt_of_taylorBound A D obstruction
    (subexponential_transfer (boundedDifference_of_exponentialTail A tail D) (h D))

theorem completedRH_of_rightZeroFree (A : AutomorphicData) (C : CompletedData A)
    (h : RightZeroFree A) : GRAND_RH_COMPLETED C := by
  have hr : ∀ (D : A.Datum) (ρ : ℂ), C.completion D ρ = 0 →
      ¬ ((1 : ℝ) / 2 < ρ.re) := by
    intro D ρ hz hpos
    obtain ⟨hlo, hhi⟩ := C.strip D ρ hz
    exact h D ρ ⟨hlo, hhi, C.rightReadout D ρ hz hpos⟩ hpos
  intro D ρ hz
  have hright := hr D ρ hz
  have hleft := hr (A.dual D) (1 - ρ) (C.reflectedZero D ρ hz)
  have hre : (1 - ρ).re = 1 - ρ.re := by simp
  rw [hre] at hleft
  exact le_antisymm (le_of_not_gt hright) (by linarith [le_of_not_gt hleft])

structure CompletedAutomorphicUniverse where
  base : AutomorphicUniverse
  completion : ∀ (K : base.NumberField) (n : ℕ), base.Cuspidal K n → ℂ → ℂ

def GRAND_RH_COMPLETED_ON (U : CompletedAutomorphicUniverse) : Prop :=
  ∀ (K : U.base.NumberField) (n : ℕ), 0 < n →
    ∀ (π : U.base.Cuspidal K n) (ρ : ℂ),
      U.completion K n π ρ = 0 → ρ.re = (1 : ℝ) / 2

structure ExactCompletedCoverage {A : AutomorphicData} (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) where
  encode : ∀ (K : U.base.NumberField) (n : ℕ), 0 < n → U.base.Cuspidal K n → A.Datum
  exactCompletion : ∀ (K : U.base.NumberField) (n : ℕ) (hn : 0 < n)
    (π : U.base.Cuspidal K n) (s : ℂ),
      C.completion (encode K n hn π) s = U.completion K n π s

theorem completedRH_on_of_coverage {A : AutomorphicData} (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (h : GRAND_RH_COMPLETED C) : GRAND_RH_COMPLETED_ON U := by
  intro K n hn π ρ hz
  exact h (E.encode K n hn π) ρ ((E.exactCompletion K n hn π ρ).trans hz)

/-- Primary new capstone. Only the historical HVR endpoint is consumed as
an existing axiom; automorphic data and HVR transfer remain explicit. -/
theorem GRAND_RH_COMPLETED_FROM_REGISTERED_HVR
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obstruction : TaylorObstruction A)
    (h : AutomorphicHVRTransfer A registeredHVR) : GRAND_RH_COMPLETED_ON U :=
  completedRH_on_of_coverage C U E
    (completedRH_of_rightZeroFree A C
      (rightZeroFree_of_finiteArithmeticBound A tail obstruction
        (finiteArithmeticBound_of_hvr A registeredHVR h)))

/-! Independent AHVRPNT–PLSI height-one route. -/

/-- Poisson density at t=0,b=1; harmless cutoff above the centered strip. -/
def heightOneKernel (p : PoissonLelong.Plane) : ℝ :=
  if p.1 < 1 then
    (1 - p.1) / (Real.pi * ((1 - p.1) ^ 2 + p.2 ^ 2))
  else 0

def lineKernel (p : PoissonLelong.Plane) : ℝ :=
  if p.1 = 0 then heightOneKernel p else 0

def offKernel (p : PoissonLelong.Plane) : ℝ :=
  if p.1 = 0 then 0 else heightOneKernel p

theorem heightOneKernel_pos (p : PoissonLelong.Plane) (h : p.1 < 1) :
    0 < heightOneKernel p := by
  have hn : 0 < 1 - p.1 := sub_pos.mpr h
  have hd : 0 < (1 - p.1) ^ 2 + p.2 ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hn _) (sq_nonneg _)
  simp only [heightOneKernel, if_pos h]
  exact div_pos hn (mul_pos Real.pi_pos hd)

theorem heightOneKernel_nonneg (p : PoissonLelong.Plane) :
    0 ≤ heightOneKernel p := by
  by_cases h : p.1 < 1
  · exact le_of_lt (heightOneKernel_pos p h)
  · simp [heightOneKernel, h]

theorem offKernel_nonneg (p : PoissonLelong.Plane) : 0 ≤ offKernel p := by
  by_cases h : p.1 = 0
  · simp [offKernel, h]
  · simpa [offKernel, h] using heightOneKernel_nonneg p

def fullResponse (D : PoissonLelong.Datum) : ℝ :=
  ∫ p : PoissonLelong.Plane, heightOneKernel p ∂D.divisor

def lineResponse (D : PoissonLelong.Datum) : ℝ :=
  ∫ p : PoissonLelong.Plane, lineKernel p ∂D.divisor

def offResponse (D : PoissonLelong.Datum) : ℝ :=
  ∫ p : PoissonLelong.Plane, offKernel p ∂D.divisor

structure HeightOneConditions (D : PoissonLelong.Datum) : Prop where
  lineIntegrable : Integrable lineKernel D.divisor
  offIntegrable : Integrable offKernel D.divisor
  zerosBelowOne : ∀ z : ℂ, D.F z = 0 → z.re < 1

theorem fullResponse_split (D : PoissonLelong.Datum) (H : HeightOneConditions D) :
    fullResponse D = lineResponse D + offResponse D := by
  unfold fullResponse lineResponse offResponse
  rw [← integral_add H.lineIntegrable H.offIntegrable]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p.1 = 0 <;> simp [lineKernel, offKernel, hp]

/-- Strictly positive off-line atom contribution: no cancellation. -/
theorem criticalLine_of_heightOne_match (D : PoissonLelong.Datum)
    (P : PoissonLelong.AnalyticProviders D) (H : HeightOneConditions D)
    (hm : fullResponse D = lineResponse D) : PoissonLelong.CriticalLine D := by
  have hsplit := fullResponse_split D H
  have hoff : offResponse D = 0 := by linarith
  intro z hz
  by_contra hn
  have hpos : 0 < offKernel (z.re, z.im) := by
    simpa [offKernel, hn] using heightOneKernel_pos (z.re, z.im) (H.zerosBelowOne z hz)
  have hs : ({(z.re, z.im)} : Set PoissonLelong.Plane) ⊆ Function.support offKernel := by
    intro p hp
    have he : p = (z.re, z.im) := Set.mem_singleton_iff.mp hp
    subst p
    exact ne_of_gt hpos
  have hmass : 0 < D.divisor (Function.support offKernel) :=
    lt_of_lt_of_le (P.atom_positive z hz) (measure_mono hs)
  have hi : 0 < offResponse D :=
    (integral_pos_iff_support_of_nonneg offKernel_nonneg H.offIntegrable).mpr hmass
  exact (ne_of_gt hi) hoff

/-- Actual shared finite arithmetic statistic, with explicit archimedean/pole
correction (its formula and convergence must be provided). The evaluation
point is s=3/2. -/
def heightOnePrimeStatistic (A : AutomorphicData) (correction : A.Datum → ℝ)
    (D : A.Datum) (X : ℕ) : ℝ :=
  correction D - (1 / Real.pi) *
    (∑ n ∈ Finset.Icc 2 X,
      (A.vonMangoldt D n / (Real.rpow (n : ℝ) (3 / 2 : ℝ) : ℂ)).re)

structure CompletedPLSIData {A : AutomorphicData} (C : CompletedData A) where
  data : A.Datum → PoissonLelong.Datum
  analytic : ∀ D : A.Datum, PoissonLelong.AnalyticProviders (data D)
  height : ∀ D : A.Datum, HeightOneConditions (data D)
  readout : ∀ (D : A.Datum) (ρ : ℂ), C.completion D ρ = 0 →
    (data D).F (PoissonLelong.center ρ) = 0
  noExtraZeros : ∀ (D : A.Datum) (z : ℂ), (data D).F z = 0 →
    ∃ ρ : ℂ, C.completion D ρ = 0 ∧ z = PoissonLelong.center ρ

/-- The existing principal AHVRPNT type is reused per datum through a
genuinely new lift. The exact principal anchor is explicitly retained.
A critical-line statistic alone cannot supply full reconstruction. -/
structure AHVRPNTHeightOneLift {A : AutomorphicData} {C : CompletedData A}
    (P : PrincipalAHVRPNT) (G : CompletedPLSIData C) where
  endpoint : A.Datum → PrincipalAHVRPNT
  principalDatum : A.Datum
  principal_eq : endpoint principalDatum = P
  test : A.Datum → TestFunction
  correction : A.Datum → ℝ
  arithmeticReadout : ∀ (D : A.Datum) (X : ℕ),
    (endpoint D).primeStatistic X (test D) = heightOnePrimeStatistic A correction D X
  lineReadout : ∀ D : A.Datum,
    (endpoint D).zeroStatistic (test D) = lineResponse (G.data D)
  fullReconstruction : ∀ D : A.Datum,
    Tendsto (heightOnePrimeStatistic A correction D) atTop (𝓝 (fullResponse (G.data D)))

theorem heightOne_match_of_ahvrpnt {A : AutomorphicData} {C : CompletedData A}
    {P : PrincipalAHVRPNT} {G : CompletedPLSIData C}
    (L : AHVRPNTHeightOneLift P G) (D : A.Datum) :
    fullResponse (G.data D) = lineResponse (G.data D) := by
  have hline : Tendsto (heightOnePrimeStatistic A L.correction D) atTop
      (𝓝 (lineResponse (G.data D))) := by
    simpa only [L.arithmeticReadout, L.lineReadout] using
      (L.endpoint D).reconstruction (L.test D)
  exact tendsto_nhds_unique (L.fullReconstruction D) hline

theorem completedRH_of_ahvrpnt_plsi {A : AutomorphicData} {C : CompletedData A}
    {P : PrincipalAHVRPNT} {G : CompletedPLSIData C}
    (L : AHVRPNTHeightOneLift P G) : GRAND_RH_COMPLETED C := by
  intro D ρ hz
  have hc := criticalLine_of_heightOne_match (G.data D) (G.analytic D) (G.height D)
    (heightOne_match_of_ahvrpnt L D)
    (PoissonLelong.center ρ) (G.readout D ρ hz)
  change ρ.re - (1 : ℝ) / 2 = 0 at hc
  linarith

theorem plsiConservation_of_ahvrpnt {A : AutomorphicData} {C : CompletedData A}
    {P : PrincipalAHVRPNT} {G : CompletedPLSIData C}
    (L : AHVRPNTHeightOneLift P G) :
    ∀ D : A.Datum, PoissonLelong.SpectralConservation (G.data D) := by
  intro D
  exact (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE
    (G.data D) (G.analytic D)).mpr
    (criticalLine_of_heightOne_match (G.data D) (G.analytic D) (G.height D)
      (heightOne_match_of_ahvrpnt L D))

abbrev registeredAHVRPNT : PrincipalAHVRPNT :=
  ATierableAxiomEndpoints.principalAHVRPNTEndpoint

theorem GRAND_RH_COMPLETED_FROM_REGISTERED_AHVRPNT
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U) (G : CompletedPLSIData C)
    (L : AHVRPNTHeightOneLift registeredAHVRPNT G) : GRAND_RH_COMPLETED_ON U :=
  completedRH_on_of_coverage C U E (completedRH_of_ahvrpnt_plsi L)

/-- Exact principal anchor readout. QQRHIdentification contains allSlope,
so this theorem is conditional on the adopted historical axioms and is
NOT an independent proof of RH. -/
theorem REGISTERED_PRINCIPAL_ANCHOR :
    _root_.RiemannHypothesis ∧ (∀ X Y : ℕ, ATierHXY.HXY X Y) ∧
      ATierHXY.BanachExt ∧ ATierHXY.HilbertRep ∧ ATierHXY.HolExt := by
  let Q := ATierableAxiomEndpoints.qqrhEndpoint
  have hRH : _root_.RiemannHypothesis := Q.rh_iff_allSlope.mpr Q.allSlope
  exact ⟨hRH, fun X Y => (ATierHXY.HXY_iff_nativeRH X Y).mpr hRH,
    ATierHXY.nativeRH_iff_banachExt.mp hRH, ATierHXY.nativeRH_iff_hilbertRep.mp hRH,
    ATierHXY.nativeRH_iff_holExt.mp hRH⟩

end GrandRHAxiomTransport
end LanglandsAssembly
