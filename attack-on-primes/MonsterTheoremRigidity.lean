import MonsterTheorem

/-!
# Rigidity of optimal polynomial seed converters

This is a separate extension. It does not change the original MONSTER_THEOREM
signature or its native work target. Over a field of characteristic different
from two, a minimum-degree converter from a full trace fibre to a positive
trace depth is the ordinary iterate up to sign.

Prepared source only; neither this module nor its dependency is certified here.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem

/-- Leading coefficients of nonconstant trace steps. -/
private theorem traceStep_leadingCoeff {K : Type*} [Field K]
    (A : K[X]) (hA : 0 < A.natDegree) :
    (A ^ 2 - C (2 : K)).leadingCoeff = A.leadingCoeff ^ 2 := by
  have hd : (C (2 : K)).degree < (A ^ 2).degree := by
    apply Polynomial.degree_lt_degree
    rw [Polynomial.natDegree_C, Polynomial.natDegree_pow]
    omega
  rw [Polynomial.leadingCoeff_sub_of_degree_lt hd, Polynomial.leadingCoeff_pow]

/-- A nonzero scalar proportionality of two nonconstant trace steps
has scalar one. The two inputs can differ only by a sign. -/
private theorem traceStep_scalar_rigidity {K : Type*} [Field K]
    (htwo : (2 : K) ≠ 0) {A B : K[X]}
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree)
    {l : K} (h : A ^ 2 - C (2 : K) = C l * (B ^ 2 - C (2 : K))) :
    l = 1 ∧ (A = B ∨ A = -B) := by
  have hB0 : B ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hB
  have hBL : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
  have hLC := congrArg (fun P : K[X] => P.leadingCoeff) h
  rw [traceStep_leadingCoeff A hA, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, traceStep_leadingCoeff B hB] at hLC
  let m : K := A.leadingCoeff / B.leadingCoeff
  have hm : m ^ 2 = l := by
    dsimp [m]
    rw [div_pow]
    apply (div_eq_iff₀ (pow_ne_zero _ hBL)).mpr
    exact hLC
  have hprod : (A - C m * B) * (A + C m * B) = C (2 * (1 - l)) := by
    calc
      (A - C m * B) * (A + C m * B) = A ^ 2 - C (m ^ 2) * B ^ 2 := by
        rw [Polynomial.C_pow]
        ring
      _ = A ^ 2 - C l * B ^ 2 := by rw [hm]
      _ = C (2 * (1 - l)) := by
        rw [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1]
        linear_combination h
  have hl : l = 1 := by
    by_contra hn
    have hc : C (2 * (1 - l)) ≠ (0 : K[X]) :=
      Polynomial.C_ne_zero.mpr (mul_ne_zero htwo (sub_ne_zero.mpr (Ne.symm hn)))
    have hp : (A - C m * B) * (A + C m * B) ≠ 0 := by
      rw [hprod]
      exact hc
    have hne := mul_ne_zero_iff.mp hp
    have hd := congrArg (fun P : K[X] => P.natDegree) hprod
    rw [Polynomial.natDegree_mul hne.1 hne.2, Polynomial.natDegree_C] at hd
    have hs : ((A - C m * B) + (A + C m * B)).natDegree ≤ 0 :=
      (Polynomial.natDegree_add_le _ _).trans (by omega)
    rw [show (A - C m * B) + (A + C m * B) = C (2 : K) * A by
      rw [Polynomial.C_eq_natCast]; ring,
      Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr htwo)] at hs
    omega
  refine ⟨hl, ?_⟩
  have he : A ^ 2 - C (2 : K) = B ^ 2 - C (2 : K) := by
    simpa only [hl, Polynomial.C_1, one_mul] using h
  have hz : (A - B) * (A + B) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hz with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · right
    linear_combination hright

/-- Peel any positive number of trace steps. No nontrivial scalar
proportionality survives; the initial inputs are equal up to sign. -/
private theorem traceIter_scalar_rigidity {K : Type*} [Field K]
    (htwo : (2 : K) ≠ 0) {A B : K[X]}
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree)
    (n : ℕ) {l : K}
    (h : traceIter A (n + 1) = C l * traceIter B (n + 1)) :
    l = 1 ∧ (A = B ∨ A = -B) := by
  induction n generalizing l with
  | zero =>
    apply traceStep_scalar_rigidity htwo hA hB
    simpa only [Nat.zero_add, traceIter, Polynomial.C_eq_natCast] using h
  | succ n ih =>
    have ha : 0 < (traceIter A (n + 1)).natDegree := by
      rw [degree_traceIter]; positivity
    have hb : 0 < (traceIter B (n + 1)).natDegree := by
      rw [degree_traceIter]; positivity
    have hstep := traceStep_scalar_rigidity htwo ha hb
      (show (traceIter A (n + 1)) ^ 2 - C (2 : K) =
        C l * ((traceIter B (n + 1)) ^ 2 - C (2 : K)) by
        simpa only [traceIter, Polynomial.C_eq_natCast] using h)
    refine ⟨hstep.1, ?_⟩
    rcases hstep.2 with he | he
    · exact (ih (l := 1) (by simpa only [Polynomial.C_1, one_mul] using he)).2
    · have hneg : traceIter A (n + 1) = C (-1 : K) * traceIter B (n + 1) := by
        simpa using he
      have hbad := (ih (l := -1) hneg).1
      exact False.elim (htwo (by linear_combination -hbad))

/-- Polynomials of the same degree that vanish on a full set of distinct
roots are scalar multiples of one another. -/
private theorem proportional_of_full_roots {K : Type*} [Field K]
    (P Q : K[X]) (S : Finset K)
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdP : P.natDegree = S.card) (hdQ : Q.natDegree = S.card)
    (hrP : ∀ x ∈ S, P.eval x = 0) (hrQ : ∀ x ∈ S, Q.eval x = 0) :
    ∃ l : K, l ≠ 0 ∧ P = C l * Q := by
  classical
  have hrootP : P.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hrP hdP.le hP
  have hrootQ : Q.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hrQ hdQ.le hQ
  let R : K[X] := (S.val.map fun a => X - C a).prod
  have hfP : C P.leadingCoeff * R = P := by
    have hc : P.roots.card = P.natDegree := by
      rw [hrootP, hdP]; rfl
    simpa only [R, hrootP] using
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc)
  have hfQ : C Q.leadingCoeff * R = Q := by
    have hc : Q.roots.card = Q.natDegree := by
      rw [hrootQ, hdQ]; rfl
    simpa only [R, hrootQ] using
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc)
  have hpl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hql : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  let l := P.leadingCoeff / Q.leadingCoeff
  have hscale : l * Q.leadingCoeff = P.leadingCoeff := div_mul_cancel₀ _ hql
  refine ⟨l, div_ne_zero hpl hql, ?_⟩
  calc
    P = C P.leadingCoeff * R := hfP.symm
    _ = C l * (C Q.leadingCoeff * R) := by
      rw [← mul_assoc, ← Polynomial.C_mul, hscale]
    _ = C l * Q := by rw [hfQ]

/-- Generic rigidity theorem for a source trace fibre of full size. -/
theorem optimal_converter_rigidity {K : Type*} [Field K]
    (htwo : (2 : K) ≠ 0) {k n : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    (hcard : (seedSet K k).card = 2 ^ k) (F : K[X])
    (hd : F.natDegree = 2 ^ (k - n))
    (hmap : ∀ x : K, traceIter x k = 0 → traceIter (F.eval x) n = 0) :
    F = traceIter (X : K[X]) (k - n) ∨
      F = -traceIter (X : K[X]) (k - n) := by
  classical
  let G : K[X] := traceIter (X : K[X]) (k - n)
  let P : K[X] := traceIter F n
  let Q : K[X] := traceIter G n
  let S := seedSet K k
  have hG : G.natDegree = 2 ^ (k - n) := degree_seedPolynomial _
  have hQform : Q = traceIter (X : K[X]) k := by
    dsimp [Q, G]
    rw [← traceIter_add, show k - n + n = k by omega]
  have hPdeg : P.natDegree = S.card := by
    change (traceIter F n).natDegree = (seedSet K k).card
    rw [degree_traceIter, hd, hcard, ← pow_add,
      show n + (k - n) = k by omega]
  have hQdeg : Q.natDegree = S.card := by
    rw [hQform, degree_seedPolynomial]
    exact hcard.symm
  have hSc : 0 < S.card := by
    change 0 < (seedSet K k).card
    rw [hcard]; positivity
  have hPne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hQne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  have hrP : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    change (traceIter F n).eval x = 0
    rw [eval_traceIter]
    exact hmap x (mem_seedSet.mp hx)
  have hrQ : ∀ x ∈ S, Q.eval x = 0 := by
    intro x hx
    rw [hQform, eval_traceIter, Polynomial.eval_X]
    exact mem_seedSet.mp hx
  obtain ⟨l, _hl, he⟩ := proportional_of_full_roots P Q S hPne hQne
    hPdeg hQdeg hrP hrQ
  have hFpos : 0 < F.natDegree := by rw [hd]; positivity
  have hGpos : 0 < G.natDegree := by rw [hG]; positivity
  have he' : traceIter F n = C l * traceIter G n := he
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  rw [hj] at he'
  have hr := (traceIter_scalar_rigidity htwo hFpos hGpos j he').2
  exact hr

/-- Equality classification for MONSTER_THEOREM. At target depth r ≥ 3,
every minimum-degree universal polynomial converter is the classical
iterate or its negative. -/
theorem MONSTER_THEOREM_RIGIDITY {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X])
    (hd : F.natDegree = 2 ^ (p - r))
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    F = traceIter (X : (ZMod (mersenne p))[X]) (p - r) ∨
      F = -traceIter (X : (ZMod (mersenne p))[X]) (p - r) := by
  have hp3 : 3 ≤ p := by omega
  have hq : 2 < mersenne p := by
    have h := mersenne_le_mersenne.mpr hp3
    rw [show mersenne 3 = 7 by decide] at h
    omega
  have htwo : (2 : ZMod (mersenne p)) ≠ 0 := by
    intro he
    have hdiv : mersenne p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 (mersenne p)).mp (by simpa using he)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide : 0 < 2) hdiv)
  have hk : p - 2 - (r - 2) = p - r := by omega
  have h := optimal_converter_rigidity htwo (k := p - 2) (n := r - 2)
    (by omega) (by omega) (mersenne_seedSet_card hp3 (by omega : 2 ≤ p) le_rfl)
    F (by rw [hk]; exact hd) hmap
  simpa only [hk] using h

/-- At optimal circuit depth the same rigidity follows automatically. -/
theorem MONSTER_THEOREM_OPTIMAL_CIRCUIT_RIGIDITY {p r : ℕ}
    [Fact (mersenne p).Prime] (h3 : 3 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (hdepth : c.mulDepth = p - r)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) :
    c.polynomial = traceIter (X : (ZMod (mersenne p))[X]) (p - r) ∨
      c.polynomial = -traceIter (X : (ZMod (mersenne p))[X]) (p - r) := by
  apply MONSTER_THEOREM_RIGIDITY h3 hrp c.polynomial
  · apply le_antisymm
    · simpa only [hdepth] using c.degree_le
    · exact MONSTER_THEOREM (by omega) (by omega) hrp c.polynomial hF hmap
  · exact hmap

end MonsterTheorem
