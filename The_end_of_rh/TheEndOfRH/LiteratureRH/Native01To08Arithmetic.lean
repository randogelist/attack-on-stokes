import TheEndOfRH.LiteratureRH.Native01To08
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Native01To08 arithmetic reduction, prepared for Lean 4.33.0.
Base module at randogelist/attack-on-stokes@2e68c5fa0c5096ca1130093e889be6875204827b.
This file is a conditional adapter. The arithmetic constructions are in the
B-Tier record. It imports no donor project and introduces no axioms.
-/

set_option autoImplicit false

namespace TheEndOfRH.LiteratureRH.Native01To08

open scoped BigOperators

variable {H : StripLFamily} {A : ArtinOrderFamily}
variable {T Q : ArtinHolomorphyData}

/-- Factor a right-half-plane value into nontrivial irreducible factors over ℚ.
An empty list is allowed for the unit quotient. -/
def RationalProduct (Q : ArtinHolomorphyData) (u : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (d : Fin n → Q.Object),
    (∀ i, Q.irreducibleNontrivial (d i)) ∧
    ∀ s : ℂ, 1 < s.re → u s = ∏ i, Q.eulerValue (d i) s

theorem RationalProduct.extend {u : ℂ → ℂ} (p : RationalProduct Q u)
    (h : CX_RH08 Q) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → f s = u s := by
  classical
  obtain ⟨n, d, hd, he⟩ := p
  choose F hF eF using fun i => h.2 (d i) (hd i)
  refine ⟨fun s => ∏ i, F i s, ?_, ?_⟩
  · exact Differentiable.fun_finsetProd (fun i _ => hF i)
  · intro s hs
    rw [he s hs]
    exact Finset.prod_congr rfl fun i _ => eF i s hs

/-- Rational induction, restriction and the complement of the permutation
representation inside the regular representation. All equations here are
in the half-plane of absolute convergence. -/
structure RationalData (T Q : ArtinHolomorphyData) : Prop where
  witness : ∃ q, Q.irreducibleNontrivial q
  inclusion : ∀ q, Q.irreducibleNontrivial q →
    ∃ a, T.irreducibleNontrivial a ∧
      ∀ s : ℂ, 1 < s.re → T.eulerValue a s = Q.eulerValue q s
  inductionProduct : ∀ a, T.irreducibleNontrivial a → RationalProduct Q (T.eulerValue a)
  continuations : AllDedekindContinuationsExist
  complement : ∀ (K : Type) [Field K] [NumberField K],
    ∃ (E : Type) (e : Field E) (nf : @NumberField E e),
      letI : Field E := e
      letI : NumberField E := nf
      IsGalois ℚ E ∧ ∃ u : ℂ → ℂ, RationalProduct Q u ∧
        ∀ s : ℂ, 1 < s.re →
          NumberField.dedekindZeta E s = NumberField.dedekindZeta K s * u s

theorem RationalData.artin_iff (D : RationalData T Q) :
    CX_RH08 T ↔ CX_RH08 Q := by
  constructor
  · intro h
    refine ⟨D.witness, ?_⟩
    intro q hq
    obtain ⟨a, ha, e⟩ := D.inclusion q hq
    obtain ⟨f, hf, ef⟩ := h.2 a ha
    exact ⟨f, hf, fun s hs => (ef s hs).trans (e s hs)⟩
  · intro h
    obtain ⟨q, hq⟩ := D.witness
    obtain ⟨a, ha, _⟩ := D.inclusion q hq
    exact ⟨⟨a, ha⟩, fun b hb => (D.inductionProduct b hb).extend h⟩

theorem RationalData.all_fields (D : RationalData T Q) (hG : GALOIS_DEDEKIND_RH)
    (hQ : CX_RH08 Q) : CX_RH05 := by
  intro K _ _
  obtain ⟨E, e, nf, data⟩ := D.complement K
  letI : Field E := e
  letI : NumberField E := nf
  obtain ⟨gal, u, hu, eq⟩ := data
  obtain ⟨g, hg, eg⟩ := hu.extend hQ
  refine ⟨D.continuations K, ?_⟩
  intro Z s hs hz
  let W : DedekindContinuation E := {
    value := fun z => Z.value z * g z
    holomorphic := Z.holomorphic.mul hg.differentiableOn
    euler_agreement := by
      intro z h
      change Z.value z * g z = NumberField.dedekindZeta E z
      rw [Z.euler_agreement z h, eg z h, eq z h] }
  apply (hG E gal).2 W s hs
  change Z.value s * g s = 0
  rw [hz, zero_mul]

/-- The nonemptiness witnesses belong to the arithmetic construction. -/
theorem dedekind_artin_iff
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (B : BrauerOrderSupply H A) (C : CyclotomicFactorizationSupply)
    (nH : Nonempty H.Object) (nA : Nonempty A.Object) :
    Native01To08 H A T ↔ CX_RH05 ∧ CX_RH08 T := by
  constructor
  · intro h
    exact ⟨h.rh05, h.rh08⟩
  · rintro ⟨h05, h08⟩
    exact (dedekind_iff P B C).mpr ⟨h05, nH, nA, h08⟩

/-- With the indicated arithmetic data, only two assertions over ℚ remain. -/
theorem rational_iff (D : RationalData T Q)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (B : BrauerOrderSupply H A) (C : CyclotomicFactorizationSupply)
    (nH : Nonempty H.Object) (nA : Nonempty A.Object) :
    Native01To08 H A T ↔ GALOIS_DEDEKIND_RH ∧ CX_RH08 Q := by
  constructor
  · intro h
    exact ⟨ALL_FIELD_TO_GALOIS h.rh05, D.artin_iff.mp h.rh08⟩
  · rintro ⟨hG, hQ⟩
    exact (dedekind_artin_iff P B C nH nA).mpr
      ⟨D.all_fields hG hQ, D.artin_iff.mpr hQ⟩

/-- The arithmetic meaning of r is the dimension of the fixed vectors.
Use the regular representation of Gal(E/ℚ) in the second field. -/
structure Invariants (Q : ArtinHolomorphyData) (r : Q.Object → ℕ) : Prop where
  noFixed : ∀ q, Q.irreducibleNontrivial q → r q = 0
  regular : ∀ (E : Type) [Field E] [NumberField E], IsGalois ℚ E →
    ∃ q, r q = 1 ∧ ∀ s : ℂ, 1 < s.re → Q.eulerValue q s = NumberField.dedekindZeta E s

/-- Sernau's combined theorem restricted to the rational base, after
identifying the convergent Euler product. This is an explicit hypothesis. -/
def RationalArtin (Q : ArtinHolomorphyData) (r : Q.Object → ℕ) : Prop :=
  ∀ q, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s / (s - 1) ^ r q = Q.eulerValue q s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = (1 : ℝ) / 2

theorem of_rational_artin (D : RationalData T Q)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (B : BrauerOrderSupply H A) (C : CyclotomicFactorizationSupply)
    (nH : Nonempty H.Object) (nA : Nonempty A.Object)
    {r : Q.Object → ℕ} (I : Invariants Q r) (h : RationalArtin Q r) :
    Native01To08 H A T := by
  apply (rational_iff D P B C nH nA).mpr
  constructor
  · intro E _ _ gal
    obtain ⟨q, hr, e⟩ := I.regular E gal
    obtain ⟨f, hf, ef, line⟩ := h q
    have hd : Differentiable ℂ (fun s : ℂ => s - 1) := by fun_prop
    let W : DedekindContinuation E := {
      value := fun s => f s / (s - 1)
      holomorphic := hf.differentiableOn.div hd.differentiableOn
        (fun s hs => sub_ne_zero.mpr (show s ≠ 1 from hs))
      euler_agreement := by
        intro s hs
        simpa only [hr, pow_one] using (ef s hs).trans (e s hs) }
    apply DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION W
    intro s hs hz
    have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h1
      have hi := hs.2
      rw [h1, Complex.one_re] at hi
      exact (lt_irrefl (1 : ℝ)) hi)
    change f s / (s - 1) = 0 at hz
    apply line s hs.1
    simpa only [zero_mul] using (div_eq_iff hn).mp hz
  · refine ⟨D.witness, ?_⟩
    intro q hq
    obtain ⟨f, hf, ef, _⟩ := h q
    refine ⟨f, hf, ?_⟩
    intro s hs
    simpa only [I.noFixed q hq, pow_zero, div_one] using ef s hs

end TheEndOfRH.LiteratureRH.Native01To08
