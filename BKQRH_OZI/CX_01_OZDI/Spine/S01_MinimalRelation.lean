import CX_01_OZDI.Spine.S00_Native
namespace CX01OZDI
-- Proof obligation: choose a nonzero relation of least total degree.
-- A nonzero rational constant cannot be a relation. In characteristic zero,
-- a nonconstant polynomial has a nonzero partial derivative of smaller degree.
def MinimalRelationBridge : Prop :=
  ¬ OZDI.Statement → ∃ p : Poly, p ≠ 0 ∧ Relation p ∧ ∃ i, gradient p i ≠ 0
end CX01OZDI

namespace CX01OZDI
-- R24: generic well-founded descent, independent of polynomial API.
theorem minimal_relation_witness {A I : Type*} [Zero A]
    (r : A → Prop) (degree : A → ℕ) (D : I → A → A)
    (hex : ∃ p, p ≠ 0 ∧ r p)
    (hstep : ∀ p, p ≠ 0 → r p →
      ∃ i, D i p ≠ 0 ∧ degree (D i p) < degree p) :
    ∃ p, p ≠ 0 ∧ r p ∧ ∃ i, ¬ r (D i p) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ p, p ≠ 0 ∧ r p ∧ degree p = n
  have hQ : ∃ n, Q n := by
    obtain ⟨p, hp, hr⟩ := hex
    exact ⟨degree p, p, hp, hr, rfl⟩
  obtain ⟨p, hp, hr, hd⟩ := Nat.find_spec hQ
  obtain ⟨i, hi, hlt⟩ := hstep p hp hr
  refine ⟨p, hp, hr, i, ?_⟩
  intro hir
  have hmin : Nat.find hQ ≤ degree (D i p) :=
    Nat.find_min' hQ ⟨D i p, hi, hir, rfl⟩
  omega

-- Remaining polynomial-specific implementation obligation.
def PolynomialDescentBridge : Prop :=
  ∀ p : Poly, p ≠ 0 → Relation p →
    ∃ i : Index, MvPolynomial.pderiv i p ≠ 0 ∧
      (MvPolynomial.pderiv i p).totalDegree < p.totalDegree

theorem minimal_relation_of_descent
    (hd : PolynomialDescentBridge) : MinimalRelationBridge := by
  classical
  intro h
  have hnot : ¬ Function.Injective evalP := by
    simpa [OZDI.Statement, AlgebraicIndependent, evalP] using h
  have hex : ∃ p : Poly, p ≠ 0 ∧ Relation p := by
    by_contra hn
    apply hnot
    intro p q hpq
    have hz : Relation (p-q) := by
      simp [Relation, map_sub, hpq]
    have he : p-q = 0 := by
      by_contra hne
      exact hn ⟨p-q, hne, hz⟩
    exact sub_eq_zero.mp he
  simpa [Relation, gradient] using
    (minimal_relation_witness Relation (fun p : Poly => p.totalDegree)
      (fun i p => MvPolynomial.pderiv i p) hex hd)
end CX01OZDI

namespace CX01OZDI
-- R25: isolate the two standard polynomial API facts from evaluation.
def ConstantOfZeroPartials : Prop :=
  ∀ p : Poly, (∀ i : Index, MvPolynomial.pderiv i p = 0) →
    p = MvPolynomial.C (MvPolynomial.coeff 0 p)

def StrictPartialDegree : Prop :=
  ∀ (p : Poly) (i : Index), MvPolynomial.pderiv i p ≠ 0 →
    (MvPolynomial.pderiv i p).totalDegree < p.totalDegree

theorem polynomial_descent_of_partial_facts
    (hc : ConstantOfZeroPartials) (hd : StrictPartialDegree) :
    PolynomialDescentBridge := by
  classical
  intro p hp hr
  have hn : ∃ i : Index, MvPolynomial.pderiv i p ≠ 0 := by
    by_contra h
    have hz : ∀ i : Index, MvPolynomial.pderiv i p = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    have he := hc p hz
    have hq : (MvPolynomial.coeff 0 p : ℚ) = 0 := by
      have hv : evalP (MvPolynomial.C (MvPolynomial.coeff 0 p)) = 0 := by
        rw [← he]
        exact hr
      have hv' : ((MvPolynomial.coeff 0 p : ℚ) : ℂ) = 0 := by
        simpa [evalP] using hv
      exact_mod_cast hv'
    apply hp
    rw [he, hq, map_zero]
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, hi, hd p i hi⟩
end CX01OZDI

namespace CX01OZDI
-- R26: coefficient-level derivative identity isolated for static API review.
def PartialCoefficientBridge : Prop :=
  ∀ (p : Poly) (i : Index) (a : Index →₀ ℕ),
    MvPolynomial.coeff a (MvPolynomial.pderiv i p) =
      ((a i + 1 : ℕ) : ℚ) *
        MvPolynomial.coeff (a + Finsupp.single i 1) p

-- A nonzero exponent has a positive coordinate; subtract one there.
theorem constant_of_partial_coefficients
    (hc : PartialCoefficientBridge) : ConstantOfZeroPartials := by
  classical
  intro p hz
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  · have hi : ∃ i : Index, a i ≠ 0 := by
      by_contra hn
      apply ha
      ext i
      by_contra hne
      exact hn ⟨i, by simpa using hne⟩
    obtain ⟨i, hi⟩ := hi
    let b := a - Finsupp.single i 1
    have hb : b + Finsupp.single i 1 = a := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [b, Finsupp.sub_apply, Finsupp.single_apply]
        omega
      · simp [b, Finsupp.sub_apply, Finsupp.single_apply, hj]
    have he := hc p i b
    rw [hz i, hb] at he
    have hpos : (0 : ℚ) < ((b i + 1 : ℕ) : ℚ) := by positivity
    have hzero : MvPolynomial.coeff a p = 0 := by
      have hh : ((b i + 1 : ℕ) : ℚ) * MvPolynomial.coeff a p = 0 := by
        simpa using he.symm
      exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hpos)
    simp [MvPolynomial.coeff_C, ha, Ne.symm ha, hzero]
end CX01OZDI

namespace CX01OZDI
-- R27: source-inspected Mathlib coeff_pderiv, with commuted factors.
theorem partial_coefficient_derived : PartialCoefficientBridge := by
  intro p i a
  rw [MvPolynomial.coeff_pderiv]
  push_cast
  ring
end CX01OZDI

namespace CX01OZDI
-- R28: support transport, using the existing FDSP2 PrimeCriterion pattern.
theorem strict_partial_degree_derived : StrictPartialDegree := by
  classical
  intro p i hn
  have hbound : ∀ a ∈ (MvPolynomial.pderiv i p).support,
      (a.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro a ha
    have hs : a + Finsupp.single i 1 ∈ p.support := by
      apply MvPolynomial.mem_support_iff.mpr
      intro hz
      apply MvPolynomial.mem_support_iff.mp ha
      rw [MvPolynomial.coeff_pderiv, hz, zero_mul]
    have h := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_add_index' (h := fun (_ : Index) (e : ℕ) => e)
          (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (h := fun (_ : Index) (e : ℕ) => e) rfl] at h
    exact h
  have hp : 0 < p.totalDegree := by
    have hne : (MvPolynomial.pderiv i p).support.Nonempty := by
      by_contra h
      apply hn
      apply MvPolynomial.ext
      intro a
      rw [MvPolynomial.coeff_zero]
      by_contra ha
      exact h ⟨a, MvPolynomial.mem_support_iff.mpr ha⟩
    obtain ⟨a, ha⟩ := hne
    have h := hbound a ha
    omega
  have hdeg : (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro a ha
    change (a.sum fun _ e => e) ≤ p.totalDegree - 1
    have h := hbound a ha
    omega
  omega
end CX01OZDI
