import MasterPackage.CubicGoldbachReflectionEdges_uncompiled

set_option autoImplicit false

open scoped BigOperators

namespace MasterPackage.CubicGoldbachFactorOverlap

open ExactSieveWindowEdges CubicSieveLateFactorEdges
open CubicGoldbachReflectionEdges

/-!
SOURCE ONLY — UNCOMPILED.

The semiprime-overlap correction in the cubic Goldbach identity is
partitioned by the two least prime factors. Each semiprime has exactly
one least-factor index, including prime squares.

Equal least factors p on both sides force p | N. The corresponding
cell is exactly the ordered Goldbach count of N/p with BOTH primes
at least p. Distinct factors p,r impose congruences modulo p*r, giving
a spacing and a finite cardinality bound.

These are finite arithmetic identities and bounds. No positivity of
the Goldbach margin, and no implication from unrestricted Goldbach
to the restricted lower-factor counts, is asserted.
-/

theorem ordered_semiprime_minFac (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p*q).minFac = p := by
  have h2 : 2 ≤ p*q := by
    have h := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  have hm : (p*q).minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd (p*q)
  have hmp : (p*q).minFac ≤ p :=
    Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp hd with hd | hd
  · exact ((Nat.dvd_prime hp).mp hd).resolve_left hm.ne_one
  · have he : (p*q).minFac = q :=
      ((Nat.dvd_prime hq).mp hd).resolve_left hm.ne_one
    omega

/-- Bounded factor search has an exact ordered factor interpretation. -/
theorem mem_lateFactors_iff (A v p : ℕ) :
    p ∈ lateSemiprimeFactors A v ↔
      A < p ∧ p.Prime ∧ (v/p).Prime ∧ p ≤ v/p ∧ v = p*(v/p) := by
  constructor
  · intro hm
    obtain ⟨hi,hp,hd,hq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    have he : v = p*(v/p) := by
      rw [mul_comm]
      exact (Nat.div_mul_cancel hd).symm
    have hs : p*p ≤ v := Nat.le_sqrt.mp hhi
    have hpq : p ≤ v/p := by
      by_contra hn
      have hh := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp.pos
      rw [← he] at hh
      omega
    exact ⟨by omega,hp,hq,hpq,he⟩
  · rintro ⟨hA,hp,hq,hpq,he⟩
    have hd : p ∣ v := ⟨v/p,he⟩
    have hs : p ≤ v.sqrt := by
      apply Nat.le_sqrt.mpr
      calc
        p*p ≤ p*(v/p) := Nat.mul_le_mul_left p hpq
        _ = v := he.symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,hs⟩,hp,hd,hq⟩

theorem lateFactor_eq_minFac (A v p : ℕ)
    (h : p ∈ lateSemiprimeFactors A v) :
    p = v.minFac := by
  obtain ⟨_,hp,hq,hpq,he⟩ := (mem_lateFactors_iff A v p).mp h
  symm
  calc
    v.minFac = (p*(v/p)).minFac := congrArg Nat.minFac he
    _ = p := ordered_semiprime_minFac p (v/p) hp hq hpq

theorem lateFactors_card_le_one (A v : ℕ) :
    (lateSemiprimeFactors A v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact (lateFactor_eq_minFac A v p hp).trans
    (lateFactor_eq_minFac A v q hq).symm

theorem leastFactor_mem_of_fault (A v : ℕ)
    (h : 0 < (lateSemiprimeFactors A v).card) :
    v.minFac ∈ lateSemiprimeFactors A v := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp h
  rwa [lateFactor_eq_minFac A v p hp] at hp

theorem lateFactors_mul_mem (A p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hAp : A < p) (hpq : p ≤ q) :
    p ∈ lateSemiprimeFactors A (p*q) := by
  have hd : p ∣ p*q := dvd_mul_right p q
  have he : p*((p*q)/p) = p*q := by
    rw [mul_comm p ((p*q)/p)]
    exact Nat.div_mul_cancel hd
  have hquot : (p*q)/p = q := Nat.eq_of_mul_eq_mul_left hp.pos he
  apply (mem_lateFactors_iff A (p*q) p).mpr
  rw [hquot]
  exact ⟨hAp,hp,hq,hpq,rfl⟩

def faultOverlap (A N : ℕ) : Finset ℕ :=
  leftSemiprimeFaults A N ∩ rightSemiprimeFaults A N

def overlapCell (A N p r : ℕ) : Finset ℕ :=
  (faultOverlap A N).filter
    (fun n => n.minFac = p ∧ (N-n).minFac = r)

theorem mem_overlapCell_data (A N p r n : ℕ)
    (h : n ∈ overlapCell A N p r) :
    n ≤ N ∧ p ∈ lateSemiprimeFactors A n ∧
      r ∈ lateSemiprimeFactors A (N-n) := by
  obtain ⟨hi,hp,hr⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hh⟩ := Finset.mem_inter.mp hi
  obtain ⟨he,hL⟩ := Finset.mem_filter.mp hl
  have hR := (Finset.mem_filter.mp hh).2
  have hpm := leastFactor_mem_of_fault A n hL
  have hrm := leastFactor_mem_of_fault A (N-n) hR
  rw [hp] at hpm
  rw [hr] at hrm
  exact ⟨((mem_earlyGoldbachPairs A N n).mp he).1,hpm,hrm⟩

/-- Two least-factor indices must both lie in the late prime range. -/
def overlapIndices (A N : ℕ) : Finset (ℕ × ℕ) :=
  (latePrimes A N.sqrt).product (latePrimes A N.sqrt)

theorem lateFactor_mem_latePrimes_of_le
    (A v N p : ℕ) (hvN : v ≤ N)
    (h : p ∈ lateSemiprimeFactors A v) :
    p ∈ latePrimes A N.sqrt := by
  obtain ⟨hi,hp,_,_⟩ := Finset.mem_filter.mp h
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hlo,hhi.trans (Nat.sqrt_le_sqrt hvN)⟩,hp⟩

theorem OVERLAP_EQ_FACTOR_CELL_UNION (A N : ℕ) :
    faultOverlap A N =
      (overlapIndices A N).biUnion (fun i => overlapCell A N i.1 i.2) := by
  classical
  ext n
  constructor
  · intro hn
    let i : ℕ × ℕ := (n.minFac,(N-n).minFac)
    have hc : n ∈ overlapCell A N i.1 i.2 :=
      Finset.mem_filter.mpr ⟨hn,rfl,rfl⟩
    obtain ⟨hnN,hp,hr⟩ := mem_overlapCell_data A N i.1 i.2 n hc
    exact Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_product.mpr
        ⟨lateFactor_mem_latePrimes_of_le A n N i.1 hnN hp,
          lateFactor_mem_latePrimes_of_le A (N-n) N i.2 (Nat.sub_le N n) hr⟩,hc⟩
  · intro hn
    obtain ⟨i,_,hc⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hc).1

theorem factorCells_pairwiseDisjoint (A N : ℕ) :
    (overlapIndices A N : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun i => overlapCell A N i.1 i.2) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨_,hp,hr⟩ := Finset.mem_filter.mp hn
  obtain ⟨_,hq,hs⟩ := Finset.mem_filter.mp hm
  exact hne (Prod.ext (hp.symm.trans hq) (hr.symm.trans hs))

theorem OVERLAP_COUNT_EQ_FACTOR_CELL_SUM (A N : ℕ) :
    (faultOverlap A N).card =
      ∑ i ∈ overlapIndices A N, (overlapCell A N i.1 i.2).card := by
  rw [OVERLAP_EQ_FACTOR_CELL_UNION]
  exact Finset.card_biUnion (factorCells_pairwiseDisjoint A N)

/-! Equal-factor cells: literal smaller Goldbach problem with a floor. -/

def restrictedGoldbachPairs (p M : ℕ) : Finset ℕ :=
  (Finset.range (M+1)).filter (fun q =>
    p ≤ q ∧ p ≤ M-q ∧ q.Prime ∧ (M-q).Prime)

theorem diagonalCell_forces_divisor (A N p n : ℕ)
    (h : n ∈ overlapCell A N p p) : p ∣ N := by
  obtain ⟨hnN,hp,hr⟩ := mem_overlapCell_data A N p p n h
  have hd1 := (Finset.mem_filter.mp hp).2.2.1
  have hd2 := (Finset.mem_filter.mp hr).2.2.1
  have hd := dvd_add hd1 hd2
  have he : n+(N-n) = N := by omega
  rwa [he] at hd

theorem diagonalCell_empty_of_not_dvd (A N p : ℕ) (h : ¬ p ∣ N) :
    overlapCell A N p p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  exact h (diagonalCell_forces_divisor A N p n hn)

/-- The restriction q,s >= p is essential: it is what makes p the
least factor on both sides. No ordinary Goldbach assumption supplies it. -/
theorem DIAGONAL_CELL_EQ_SMALLER_GOLDBACH_IMAGE
    (A N p : ℕ) (hp : p.Prime) (hAp : A < p) (hdN : p ∣ N) :
    overlapCell A N p p =
      (restrictedGoldbachPairs p (N/p)).image (fun q => p*q) := by
  classical
  have hN : p*(N/p) = N := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hdN
  ext n
  constructor
  · intro hn
    obtain ⟨hnN,hL,hR⟩ := mem_overlapCell_data A N p p n hn
    obtain ⟨_,_,hq,hpq,he⟩ := (mem_lateFactors_iff A n p).mp hL
    obtain ⟨_,_,hs,hps,hre⟩ := (mem_lateFactors_iff A (N-n) p).mp hR
    have hsum : p*(n/p+(N-n)/p) = p*(N/p) := by
      rw [Nat.mul_add,← he,← hre,hN]
      omega
    have hqs : n/p+(N-n)/p = N/p :=
      Nat.eq_of_mul_eq_mul_left hp.pos hsum
    have hsub : N/p-n/p = (N-n)/p := by omega
    apply Finset.mem_image.mpr
    refine ⟨n/p,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hpq,?_,hq,?_⟩,he.symm⟩
    · rwa [hsub]
    · rwa [hsub]
  · intro hn
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hqM,hpq,hps,hqPrime,hsPrime⟩ := Finset.mem_filter.mp hq
    have hqle : q ≤ N/p := by
      have hh := Finset.mem_range.mp hqM
      omega
    have hsum : p*q+p*(N/p-q) = N := by
      rw [← Nat.mul_add,Nat.add_sub_of_le hqle,hN]
    have hnN : p*q ≤ N := by omega
    have hsub : N-p*q = p*(N/p-q) := by omega
    have hLp := lateFactors_mul_mem A p q hp hqPrime hAp hpq
    have hRp := lateFactors_mul_mem A p (N/p-q) hp hsPrime hAp hps
    have hleft := SEMIPRIME_PASSES_EARLY_WHEEL A p q hp hqPrime
      hAp (hAp.trans_le hpq)
    have hright : wheelPrimeCheck A (N-p*q) = true := by
      rw [hsub]
      exact SEMIPRIME_PASSES_EARLY_WHEEL A p (N/p-q) hp hsPrime
        hAp (hAp.trans_le hps)
    have hearly : p*q ∈ earlyGoldbachPairs A N :=
      (mem_earlyGoldbachPairs A N (p*q)).mpr ⟨hnN,hleft,hright⟩
    have hL : p*q ∈ leftSemiprimeFaults A N :=
      Finset.mem_filter.mpr ⟨hearly,Finset.card_pos.mpr ⟨p,hLp⟩⟩
    have hR : p*q ∈ rightSemiprimeFaults A N := by
      refine Finset.mem_filter.mpr ⟨hearly,?_⟩
      rw [hsub]
      exact Finset.card_pos.mpr ⟨p,hRp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_inter.mpr ⟨hL,hR⟩,
      ordered_semiprime_minFac p q hp hqPrime hpq,?_⟩
    rw [hsub]
    exact ordered_semiprime_minFac p (N/p-q) hp hsPrime hps

theorem DIAGONAL_CELL_COUNT
    (A N p : ℕ) (hp : p.Prime) (hAp : A < p) :
    (overlapCell A N p p).card =
      if p ∣ N then (restrictedGoldbachPairs p (N/p)).card else 0 := by
  by_cases hd : p ∣ N
  · rw [if_pos hd,DIAGONAL_CELL_EQ_SMALLER_GOLDBACH_IMAGE A N p hp hAp hd]
    exact Finset.card_image_of_injective _ (fun x y h =>
      Nat.eq_of_mul_eq_mul_left hp.pos h)
  · rw [if_neg hd,diagonalCell_empty_of_not_dvd A N p hd]
    simp

/-! Distinct factors: arithmetic-progression spacing. -/

theorem DISTINCT_FACTOR_CELL_SPACING
    (A N p r n m : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hn : n ∈ overlapCell A N p r) (hm : m ∈ overlapCell A N p r)
    (hnm : n < m) :
    p*r ≤ m-n := by
  obtain ⟨hnN,hnL,hnR⟩ := mem_overlapCell_data A N p r n hn
  obtain ⟨hmN,hmL,hmR⟩ := mem_overlapCell_data A N p r m hm
  have hdnp := (Finset.mem_filter.mp hnL).2.2.1
  have hdmp := (Finset.mem_filter.mp hmL).2.2.1
  have hdnr := (Finset.mem_filter.mp hnR).2.2.1
  have hdmr := (Finset.mem_filter.mp hmR).2.2.1
  have hdP : p ∣ m-n := Nat.dvd_sub hdmp hdnp
  have hEq : (N-n)-(N-m) = m-n := by omega
  have hdR : r ∣ m-n := by
    rw [← hEq]
    exact Nat.dvd_sub hdnr hdmr
  obtain ⟨k,hk⟩ := hdP
  have hc : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hne.symm
  have hkr : r ∣ k := by
    rw [hk] at hdR
    exact hc.dvd_of_dvd_mul_left hdR
  obtain ⟨t,ht⟩ := hkr
  have hd : p*r ∣ m-n := ⟨t,by rw [hk,ht,← mul_assoc]⟩
  exact Nat.le_of_dvd (by omega) hd

theorem DISTINCT_FACTOR_CELL_COUNT_BOUND
    (A N p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (overlapCell A N p r).card ≤ N/(p*r)+1 := by
  let d := p*r
  have hd : 0 < d := Nat.mul_pos hp.pos hr.pos
  have hcard : (overlapCell A N p r).card ≤
      (Finset.range (N/d+1)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n/d)
    · intro n hn
      have hnN := (mem_overlapCell_data A N p r n hn).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
    · intro n hn m hm he
      change n/d = m/d at he
      rcases lt_trichotomy n m with hlt | heq | hgt
      · have hs : d ≤ m-n := DISTINCT_FACTOR_CELL_SPACING A N p r n m
          hp hr hne hn hm hlt
        have hn' := Nat.mod_add_div n d
        have hm' := Nat.mod_add_div m d
        have hmod := Nat.mod_lt m hd
        rw [← he] at hm'
        omega
      · exact heq
      · have hs : d ≤ n-m := DISTINCT_FACTOR_CELL_SPACING A N p r m n
          hp hr hne hm hn hgt
        have hn' := Nat.mod_add_div n d
        have hm' := Nat.mod_add_div m d
        have hmod := Nat.mod_lt n hd
        rw [he] at hn'
        omega
  simpa [d] using hcard

/-! A lower budget from divisor cells alone. Off-diagonal cells are
nonnegative, so they may safely be omitted from a sufficient margin. -/

def divisorReflectionCorrection (A N : ℕ) : ℕ :=
  ∑ p ∈ latePrimes A N.sqrt,
    if p ∣ N then (restrictedGoldbachPairs p (N/p)).card else 0

theorem DIVISOR_CORRECTION_LE_OVERLAP (A N : ℕ) :
    divisorReflectionCorrection A N ≤ (faultOverlap A N).card := by
  classical
  let t := latePrimes A N.sqrt
  let f : ℕ → Finset ℕ := fun p => overlapCell A N p p
  have hdis : (t : Set ℕ).PairwiseDisjoint f := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1 := (Finset.mem_filter.mp hn).2.1
    have h2 := (Finset.mem_filter.mp hm).2.1
    exact hne (h1.symm.trans h2)
  have hsub : t.biUnion f ⊆ faultOverlap A N := by
    intro n hn
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hp).1
  have hsum : divisorReflectionCorrection A N = ∑ p ∈ t, (f p).card := by
    unfold divisorReflectionCorrection
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
    have hlo := (Finset.mem_Icc.mp hi).1
    exact (DIAGONAL_CELL_COUNT A N p hprime (by omega)).symm
  rw [hsum,← Finset.card_biUnion hdis]
  exact Finset.card_le_card hsub

/-- Sufficient signed margin using only the diagonal correction. -/
theorem GOLDBACH_OF_DIVISOR_REFLECTION_MARGIN
    (A N : ℕ) (hCube : N < (A+1)^3)
    (h : 2*(leftSemiprimeFaults A N).card <
      (earlyGoldbachPairs A N).card + divisorReflectionCorrection A N) :
    GoldbachConjecture.FiniteCore.HasPrimePair N := by
  apply (GOLDBACH_PAIR_IFF_CUBIC_REFLECTION_MARGIN A N hCube).mpr
  have hle := DIVISOR_CORRECTION_LE_OVERLAP A N
  unfold faultOverlap at hle
  omega

end MasterPackage.CubicGoldbachFactorOverlap

#print axioms MasterPackage.CubicGoldbachFactorOverlap.lateFactors_card_le_one
#print axioms MasterPackage.CubicGoldbachFactorOverlap.OVERLAP_COUNT_EQ_FACTOR_CELL_SUM
#print axioms MasterPackage.CubicGoldbachFactorOverlap.DIAGONAL_CELL_COUNT
#print axioms MasterPackage.CubicGoldbachFactorOverlap.DISTINCT_FACTOR_CELL_SPACING
#print axioms MasterPackage.CubicGoldbachFactorOverlap.DISTINCT_FACTOR_CELL_COUNT_BOUND
#print axioms MasterPackage.CubicGoldbachFactorOverlap.DIVISOR_CORRECTION_LE_OVERLAP
#print axioms MasterPackage.CubicGoldbachFactorOverlap.GOLDBACH_OF_DIVISOR_REFLECTION_MARGIN
