import ZetaSevenFarey
import ZetaSevenTailEnclosure
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rational seed certificates for finite zeta-seven denominator exclusion

Candidate prepared for the user-assigned native E worker 03, with Lean
4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
No assistant-local compiler or kernel execution was used.

The checker uses only finite rational and integer arithmetic. The general
series enclosure and actual `riemannZeta` identification supply its analytic
soundness. A returned certificate excludes the stated finite denominator
range. The final irrationality theorem has the explicit, unproved hypothesis
that such certificates exist for every bound.
-/

namespace ZetaSevenCertificates

open ZetaSevenTailEnclosure

/-- Finite data proposed by a search. No correctness is built into a raw row. -/
structure Row where
  cutoff : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving Repr, DecidableEq

/-- Every condition is finite rational or integer arithmetic. -/
def Valid (B : ℕ) (r : Row) : Prop :=
  1 ≤ r.cutoff ∧
  0 < r.b ∧
  0 < r.d ∧
  r.b * r.c - r.a * r.d = 1 ∧
  (r.a : ℚ) / (r.b : ℚ) < partialSumQ r.cutoff ∧
  partialSumQ r.cutoff + tailBoundQ r.cutoff < (r.c : ℚ) / (r.d : ℚ) ∧
  (B : ℤ) < r.b + r.d

instance validDecidable (B : ℕ) (r : Row) : Decidable (Valid B r) := by
  unfold Valid
  infer_instance

def check (B : ℕ) (r : Row) : Bool :=
  decide (Valid B r)

theorem check_eq_true_iff (B : ℕ) (r : Row) :
    check B r = true ↔ Valid B r := by
  simp [check]

theorem valid_mono (B C : ℕ) (r : Row) (hBC : B ≤ C)
    (h : Valid C r) : Valid B r := by
  rcases h with ⟨hN, hb, hd, hadj, hl, hu, hC⟩
  refine ⟨hN, hb, hd, hadj, hl, hu, ?_⟩
  exact lt_of_le_of_lt (by exact_mod_cast hBC) hC

/-- Transfer a real Farey interval to an integer denominator bound. -/
theorem farey_denominator_bound_real
    (z : ℝ) (a b c d p q : ℤ)
    (hb : 0 < b) (hd : 0 < d)
    (hadj : b * c - a * d = 1)
    (hleft : (a : ℝ) / (b : ℝ) < z)
    (hright : z < (c : ℝ) / (d : ℝ))
    (hrep : z = (p : ℝ) / (q : ℝ))
    (hq : 0 < q) :
    b + d ≤ q := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [hrep] at hleft hright
  have hleftR : (a : ℝ) * (q : ℝ) < (b : ℝ) * (p : ℝ) := by
    simpa only [mul_comm] using
      ((div_lt_div_iff₀ hbR hqR).mp hleft)
  have hrightR : (d : ℝ) * (p : ℝ) < (c : ℝ) * (q : ℝ) := by
    simpa only [mul_comm] using
      ((div_lt_div_iff₀ hqR hdR).mp hright)
  have hleftI : a * q < b * p := by exact_mod_cast hleftR
  have hrightI : d * p < c * q := by exact_mod_cast hrightR
  exact FareyDenominatorCertificate.farey_denominator_bound
    a b c d p q hb hd hadj hleftI hrightI

/-- A finite valid row encloses the actual Mathlib zeta-seven value. -/
theorem real_bounds_of_valid (B : ℕ) (r : Row) (h : Valid B r) :
    (r.a : ℝ) / (r.b : ℝ) < (riemannZeta (7 : ℂ)).re ∧
      (riemannZeta (7 : ℂ)).re < (r.c : ℝ) / (r.d : ℝ) := by
  rcases h with ⟨hN, _, _, _, hleft, hright, _⟩
  have hbound := z7Real_enclosure r.cutoff hN
  constructor
  · calc
      (r.a : ℝ) / (r.b : ℝ) < (partialSumQ r.cutoff : ℝ) := by
        exact_mod_cast hleft
      _ ≤ ZetaSevenSeriesBounds.z7Real := hbound.1
      _ = (riemannZeta (7 : ℂ)).re := ZetaSevenFarey.zeta7_re_eq_z7Real.symm
  · calc
      (riemannZeta (7 : ℂ)).re = ZetaSevenSeriesBounds.z7Real :=
        ZetaSevenFarey.zeta7_re_eq_z7Real
      _ ≤ ((partialSumQ r.cutoff + tailBoundQ r.cutoff : ℚ) : ℝ) := hbound.2
      _ < (r.c : ℝ) / (r.d : ℝ) := by exact_mod_cast hright

/-- A valid bound-B certificate forces every positive rational denominator
of the actual zeta value to exceed B. -/
theorem denominator_gt_of_valid (B : ℕ) (r : Row) (h : Valid B r)
    (p q : ℤ) (hq : 0 < q)
    (hrep : (riemannZeta (7 : ℂ)).re = (p : ℝ) / (q : ℝ)) :
    (B : ℤ) < q := by
  have hbounds := real_bounds_of_valid B r h
  rcases h with ⟨_, hb, hd, hadj, _, _, hB⟩
  exact hB.trans_le
    (farey_denominator_bound_real (riemannZeta (7 : ℂ)).re
      r.a r.b r.c r.d p q hb hd hadj hbounds.1 hbounds.2 hrep hq)

theorem ne_fraction_of_valid (B : ℕ) (r : Row) (h : Valid B r)
    (p q : ℤ) (hq : 0 < q) (hsmall : q ≤ (B : ℤ)) :
    (riemannZeta (7 : ℂ)).re ≠ (p : ℝ) / (q : ℝ) := by
  intro hrep
  exact (not_lt_of_ge hsmall) (denominator_gt_of_valid B r h p q hq hrep)

theorem check_sound (B : ℕ) (r : Row) (h : check B r = true)
    (p q : ℤ) (hq : 0 < q) (hsmall : q ≤ (B : ℤ)) :
    (riemannZeta (7 : ℂ)).re ≠ (p : ℝ) / (q : ℝ) :=
  ne_fraction_of_valid B r ((check_eq_true_iff B r).mp h) p q hq hsmall

/-- An accepted row carries the finite validity proof with its data. -/
def Checked (B : ℕ) := {r : Row // Valid B r}

def certify (B : ℕ) (r : Row) : Option (Checked B) :=
  if h : Valid B r then some ⟨r, h⟩ else none

/-- Refinement is structurally recursive on a finite search budget.
The checker below independently validates every returned candidate. -/
def refineRow (lower upper : ℚ) : ℕ → Row → Row
  | 0, r => r
  | fuel + 1, r =>
      let mediant : ℚ := ((r.a + r.c : ℤ) : ℚ) / ((r.b + r.d : ℤ) : ℚ)
      if mediant < lower then
        refineRow lower upper fuel {r with a := r.a + r.c, b := r.b + r.d}
      else if upper < mediant then
        refineRow lower upper fuel {r with c := r.a + r.c, d := r.b + r.d}
      else r

def propose (N fuel : ℕ) : Row :=
  refineRow (partialSumQ N) (partialSumQ N + tailBoundQ N) fuel
    {cutoff := N, a := 1, b := 1, c := 2, d := 1}

/-- The rational input selects a cutoff; it is not substituted for zeta. -/
def controlSeed (N : ℕ) : ℚ := 1 + 1 / (N : ℚ)

/-- Decode only seeds exactly of the prescribed form, with positive cutoff. -/
def decodeSeed (s : ℚ) : Option {N : ℕ // 1 ≤ N ∧ controlSeed N = s} :=
  let N := (1 / (s - 1)).num.toNat
  if h : 1 ≤ N ∧ controlSeed N = s then some ⟨N, h⟩ else none

def Output := Σ B : ℕ, Checked B

/-- One rational seed controls the finite search. The budget N+256 is an
implementation choice, not a completeness or arithmetic growth assertion.
`none` is inconclusive; `some` contains its own finite denominator bound. -/
def generate (s : ℚ) : Option Output :=
  match decodeSeed s with
  | none => none
  | some N =>
      let r := propose N.val (N.val + 256)
      let B := (r.b + r.d - 1).toNat
      match certify B r with
      | none => none
      | some cert => some ⟨B, cert⟩

/-- Every output of the public interface carries sufficient evidence for
the corresponding finite exclusion. No statistical premise is used. -/
theorem output_sound (out : Output) (p q : ℤ)
    (hq : 0 < q) (hsmall : q ≤ (out.1 : ℤ)) :
    (riemannZeta (7 : ℂ)).re ≠ (p : ℝ) / (q : ℝ) :=
  ne_fraction_of_valid out.1 out.2.val out.2.property p q hq hsmall

/-- The known five-term certificate is a finite regression of the general
checker, not an assertion about the generator's evaluated output. -/
def fiveTermRow : Row :=
  {cutoff := 5, a := 121, b := 120, c := 120, d := 119}

theorem fiveTermRow_valid : Valid 238 fiveTermRow := by
  norm_num [Valid, fiveTermRow, partialSumQ, tailBoundQ, Finset.sum_range_succ]

theorem fiveTermRow_checked : check 238 fiveTermRow = true :=
  (check_eq_true_iff 238 fiveTermRow).mpr fiveTermRow_valid

theorem controlSeed_five : controlSeed 5 = (6 : ℚ) / 5 := by
  norm_num [controlSeed]

theorem controlSeed_hundred : controlSeed 100 = (101 : ℚ) / 100 := by
  norm_num [controlSeed]

/-- The remaining arithmetic obligation. This definition asserts neither
an inhabitant nor that a finite sampling procedure finds one. -/
def CofinalCertificates : Prop :=
  ∀ B : ℕ, ∃ r : Row, Valid B r

/-- All analytic inputs have been supplied by the series and zeta binding.
The cofinal arithmetic certificate family remains an explicit hypothesis. -/
theorem zeta7_irrational_of_cofinal_certificates (H : CofinalCertificates) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  change (riemannZeta (7 : ℂ)).re ∉ Set.range ((↑) : ℚ → ℝ)
  rintro ⟨r, hr⟩
  obtain ⟨cert, hcert⟩ := H r.den
  have hden : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast (Rat.pos r)
  have hrep :
      (riemannZeta (7 : ℂ)).re = (r.num : ℝ) / ((r.den : ℤ) : ℝ) := by
    simpa only [Rat.cast_def, Int.cast_natCast] using hr.symm
  have hbad : (r.den : ℤ) < (r.den : ℤ) :=
    denominator_gt_of_valid r.den cert hcert r.num (r.den : ℤ) hden hrep
  exact (lt_irrefl (r.den : ℤ)) hbad

/-- A precise sufficient goal for the executable seed search. This is an
unbounded family assertion, not a consequence of any finite successful run. -/
def UnboundedGeneratedBounds : Prop :=
  ∀ B : ℕ, ∃ s : ℚ, ∃ out : Output,
    generate s = some out ∧ B ≤ out.1

theorem cofinal_of_unbounded_generated (H : UnboundedGeneratedBounds) :
    CofinalCertificates := by
  intro B
  obtain ⟨s, out, _, hB⟩ := H B
  exact ⟨out.2.val, valid_mono B out.1 out.2.val hB out.2.property⟩

theorem zeta7_irrational_of_unbounded_generated (H : UnboundedGeneratedBounds) :
    Irrational (riemannZeta (7 : ℂ)).re :=
  zeta7_irrational_of_cofinal_certificates (cofinal_of_unbounded_generated H)

end ZetaSevenCertificates
