import GL2EligibleCriterion.Spine.Bounds

/-! BX08. Work with the chosen Hecke representative and the two actual
local polynomials. Multiplicities are retained at repeated parameters. -/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open GL2Improvement GL2Improvement.Native GL2PairingData
open GrandRHGL12.Arithmetic
open GL2Mismatch (Pair Good Row traceRow hecke)

universe u v w
variable {K : Type u} [Field K] [NumberField K] {A : Type v} {B : Type w}

/-- Equality within a rank means equality of representation classes. -/
inductive Constituent (A : Type v) (B : Type w) where
  | one
  | ad (a : A)
  | sym (b : B)

/-- A proposed assignment of lifts. Its validity is a separate proposition. -/
structure LiftMap (K : Type u) [Field K] [NumberField K] (A : Type v) (B : Type w) where
  ad : CuspTwo K → A
  sym : CuspTwo K → B
  cusp3 : A → Prop
  cusp5 : B → Prop
  roots3 : A → PrimePlace K → Multiset ℂ
  roots5 : B → PrimePlace K → Multiset ℂ

variable (T : LiftMap K A B) (D : Pair K)

def selected : Lifts A B :=
  ⟨T.ad D.left, T.ad D.right, T.sym D.left, T.sym D.right, T.cusp3, T.cusp5⟩

def FourCusps : Prop :=
  (T.cusp3 (T.ad D.left) ∧ T.cusp5 (T.sym D.left)) ∧
  (T.cusp3 (T.ad D.right) ∧ T.cusp5 (T.sym D.right))

/-- Only the four cuspidalities and the inequivalence of the adjoints. -/
def Eligible : Prop := (selected T D).Eligible

def source : Label → Constituent A B
  | .one => .one
  | .u => .ad (T.ad D.left)
  | .v => .ad (T.ad D.right)
  | .w => .sym (T.sym D.left)
  | .z => .sym (T.sym D.right)

def roots : Constituent A B → PrimePlace K → Multiset ℂ
  | .one => fun _ => {1}
  | .ad a => T.roots3 a
  | .sym b => T.roots5 b

def rankOf : Constituent A B → ℕ
  | .one => 1
  | .ad _ => 3
  | .sym _ => 5

def cusp : Constituent A B → Prop
  | .one => True
  | .ad a => T.cusp3 a
  | .sym b => T.cusp5 b

def coeff (c : Constituent A B) (i : Row D.S) : ℝ :=
  (powerTrace (roots T c i.1.val) i.2).re

def Spherical (c : Constituent A B) : Prop :=
  cusp T c ∧ ∀ p : Good D.S, (roots T c p.val).card = rankOf c ∧
    ∀ n : ℕ, powerTrace (roots T c p.val) n = (coeff T D c (p,n) : ℂ)

/-- The GL₂ tensor has four roots. Once the adjoint is recovered,
the nine quotients of its roots have multiplicities 1,2,3,2,1. -/
structure TwoComparisons (π : CuspTwo K) (p : PrimePlace K) where
  a : ℂ
  b : ℂ
  trace_eq : hecke π p = a + b
  det_unit : ‖a * b‖ = 1
  dual_eq : star (a + b) = a⁻¹ + b⁻¹
  first : CompareAt (q p : ℝ) a b
    (({1} : Multiset ℂ) + tri a b)
    (({1} : Multiset ℂ) + T.roots3 (T.ad π) p)
  second : T.roots3 (T.ad π) p = tri a b → CompareAt (q p : ℝ) a b
    ((({1} : Multiset ℂ) + tri a b) + pent a b)
    ((({1} : Multiset ℂ) + T.roots3 (T.ad π) p) + T.roots5 (T.sym π) p)

/-- A local input for individual GL₂ systems, independent of any pair. -/
def Transfer : Prop :=
  ∀ π : CuspTwo K, T.cusp3 (T.ad π) → T.cusp5 (T.sym π) →
    ∀ p : PrimePlace K, p ∉ (representative π).bad → Nonempty (TwoComparisons T π p)

variable {T D}

theorem TwoComparisons.exact_roots {π : CuspTwo K} {p : PrimePlace K}
    (C : TwoComparisons T π p) :
    T.roots3 (T.ad π) p = tri C.a C.b ∧ T.roots5 (T.sym π) p = pent C.a C.b := by
  have hu : T.roots3 (T.ad π) p = tri C.a C.b :=
    add_left_cancel (C.first.same (fun h ha hb => (tensor_bounds h C.det_unit ha hb).1)).symm
  have hw := (C.second hu).same (fun h ha hb => (tensor_bounds h C.det_unit ha hb).2)
  rw [hu] at hw
  exact ⟨hu, add_left_cancel hw.symm⟩

/-- Both traces are complex identities. Taking real parts loses no data. -/
theorem BX08 {π : CuspTwo K} {p : Good D.S} (C : TwoComparisons T π p.val) (n : ℕ) :
    powerTrace (T.roots3 (T.ad π) p.val) n = (adj (traceRow π D.S (p,n)) : ℂ) ∧
    powerTrace (T.roots5 (T.sym π) p.val) n = (fourth (traceRow π D.S (p,n)) : ℂ) := by
  obtain ⟨hu, hw⟩ := C.exact_roots
  obtain ⟨ha, hb⟩ := hecke_characters D π p C.a C.b C.trace_eq C.det_unit C.dual_eq n
  rw [hu, hw, ha, hb]
  constructor
  · simp [powerTrace, tri] <;> ring
  · have hs (r : ℂ) : (r ^ 2) ^ (n + 1) = (r ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    simp [powerTrace, pent, hs] <;> ring

/-- All five traces and degrees are recovered simultaneously. -/
theorem local_rows (F : Transfer T) (h : FourCusps T D) (i : Label) (p : Good D.S) :
    (roots T (source T D i) p.val).card = rankOf (source T D i) ∧
    ∀ n, powerTrace (roots T (source T D i) p.val) n =
      (row (x D) (y D) i (p,n) : ℂ) := by
  obtain ⟨hl, hr⟩ := h
  obtain ⟨C⟩ := F D.left hl.1 hl.2 p.val (fun hp => p.property (D.left_bad hp))
  obtain ⟨E⟩ := F D.right hr.1 hr.2 p.val (fun hp => p.property (D.right_bad hp))
  cases i with
  | one => simp [roots, source, rankOf, powerTrace, row]
  | u =>
    exact ⟨by simp [source, roots, rankOf, C.exact_roots.1, tri],
      fun n => (BX08 (D := D) (p := p) C n).1⟩
  | v =>
    exact ⟨by simp [source, roots, rankOf, E.exact_roots.1, tri],
      fun n => (BX08 (D := D) (p := p) E n).1⟩
  | w =>
    exact ⟨by simp [source, roots, rankOf, C.exact_roots.2, pent],
      fun n => (BX08 (D := D) (p := p) C n).2⟩
  | z =>
    exact ⟨by simp [source, roots, rankOf, E.exact_roots.2, pent],
      fun n => (BX08 (D := D) (p := p) E n).2⟩

theorem coeff_of_cusps (F : Transfer T) (h : FourCusps T D) (i : Label) :
    coeff T D (source T D i) = row (x D) (y D) i := by
  funext a
  rcases a with ⟨p,n⟩
  change (powerTrace (roots T (source T D i) p.val) n).re = _
  rw [(local_rows F h i p).2 n, Complex.ofReal_re]

theorem four_of_eligible (h : Eligible T D) : FourCusps T D := ⟨h.1,h.2.1⟩

theorem coeff_eq (F : Transfer T) (h : Eligible T D) (i : Label) :
    coeff T D (source T D i) = row (x D) (y D) i :=
  coeff_of_cusps F (four_of_eligible h) i

theorem spherical_source (F : Transfer T) (h : Eligible T D) (i : Label) :
    Spherical T D (source T D i) := by
  constructor
  · obtain ⟨hl, hr, _⟩ := h
    cases i with
    | one => exact True.intro
    | u => exact hl.1
    | v => exact hr.1
    | w => exact hl.2
    | z => exact hr.2
  · intro p
    rw [coeff_eq F h i]
    exact local_rows F (four_of_eligible h) i p

theorem fourths_equal (F : Transfer T) (h : Eligible T D)
    (e : T.sym D.left = T.sym D.right) :
    row (x D) (y D) .w = row (x D) (y D) .z := by
  rw [← coeff_eq F h .w, ← coeff_eq F h .z]
  simp only [source, e]

end GL2RankinSelbergProducts.Forward
end
