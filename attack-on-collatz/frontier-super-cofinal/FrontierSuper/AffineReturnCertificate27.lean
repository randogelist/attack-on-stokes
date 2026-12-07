import FrontierSuper.FirstReturn27

/-!
# Affine finite-state certificates for first returns to `20 mod 27`

A residue-only state rank forces a uniform bound on the number of section
returns.  This module adds a more expressive finite-state potential

    slope[state(n)] * n + offset[state(n)].

Each finite rule records an affine identity

    denominator * target = numerator * source + shift

and a lower bound for the source.  The Boolean rule checker verifies a
coefficient condition and the potential inequality at that lower bound;
monotonicity then proves descent for every source covered by the rule.
The remaining coverage theorem is explicit: every genuine first return must
match one of the finite affine rules.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

/-- One finite affine rule.  `target` and `source` are residue states. -/
structure AffineReturnRule27 (stateCount : ℕ) where
  target : Fin stateCount
  source : Fin stateCount
  numerator : ℕ
  denominator : ℕ
  shift : ℕ
  lowerBound : ℕ

/-- Finite data for a piecewise-affine natural-valued return potential. -/
structure AffineReturnCertificate27 where
  stateCount : ℕ
  stateCount_pos : 0 < stateCount
  slope : Fin stateCount → ℕ
  offset : Fin stateCount → ℕ
  rules : List (AffineReturnRule27 stateCount)

namespace AffineReturnCertificate27

/-- The finite state attached to an integer. -/
def stateOf (C : AffineReturnCertificate27) (n : ℕ) : Fin C.stateCount :=
  ⟨n % C.stateCount, Nat.mod_lt n C.stateCount_pos⟩

/-- State-dependent affine potential. -/
def potential (C : AffineReturnCertificate27) (n : ℕ) : ℕ :=
  C.slope (C.stateOf n) * n + C.offset (C.stateOf n)

/-- Executable sufficient conditions for one affine rule to decrease the
certificate potential above its declared lower bound. -/
def ruleCheck (C : AffineReturnCertificate27)
    (r : AffineReturnRule27 C.stateCount) : Bool :=
  decide (0 < r.denominator) &&
    (decide
      (C.slope r.target * r.numerator ≤
        r.denominator * C.slope r.source) &&
     decide
      (C.slope r.target *
          (r.numerator * r.lowerBound + r.shift) +
          r.denominator * C.offset r.target <
        r.denominator *
          (C.slope r.source * r.lowerBound + C.offset r.source)))

/-- Check every rule in the finite table. -/
def checkRules (C : AffineReturnCertificate27) :
    List (AffineReturnRule27 C.stateCount) → Bool
  | [] => true
  | r :: rs => C.ruleCheck r && C.checkRules rs

/-- Executable part of the certificate. -/
def check (C : AffineReturnCertificate27) : Bool :=
  C.checkRules C.rules

/-- Every genuine first return must match one listed affine rule, including
its residue states, lower bound and exact affine identity. -/
def CoversFirstReturns (C : AffineReturnCertificate27) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n →
    ∃ r ∈ C.rules,
      C.stateOf m = r.target ∧
      C.stateOf n = r.source ∧
      r.lowerBound ≤ n ∧
      r.denominator * m = r.numerator * n + r.shift

/-- A valid affine certificate combines the finite Boolean check with the
mathematical coverage theorem. -/
def Valid (C : AffineReturnCertificate27) : Prop :=
  C.check = true ∧ C.CoversFirstReturns

end AffineReturnCertificate27

/-- Arithmetic kernel behind the affine-rule checker. -/
theorem affinePotential_lt_of_rule
    {targetSlope sourceSlope targetOffset sourceOffset : ℕ}
    {numerator denominator shift lower source target : ℕ}
    (hden : 0 < denominator)
    (hcoeff : targetSlope * numerator ≤ denominator * sourceSlope)
    (hbase :
      targetSlope * (numerator * lower + shift) +
          denominator * targetOffset <
        denominator * (sourceSlope * lower + sourceOffset))
    (hlower : lower ≤ source)
    (haffine : denominator * target = numerator * source + shift) :
    targetSlope * target + targetOffset <
      sourceSlope * source + sourceOffset := by
  have hsource : lower + (source - lower) = source :=
    Nat.add_sub_of_le hlower
  have hmono :
      targetSlope * numerator * (source - lower) ≤
        denominator * sourceSlope * (source - lower) := by
    exact Nat.mul_le_mul_right (source - lower) hcoeff
  have hscaled :
      denominator * (targetSlope * target + targetOffset) <
        denominator * (sourceSlope * source + sourceOffset) := by
    calc
      denominator * (targetSlope * target + targetOffset) =
          targetSlope * (denominator * target) +
            denominator * targetOffset := by ring
      _ = targetSlope * (numerator * source + shift) +
            denominator * targetOffset := by rw [haffine]
      _ =
          (targetSlope * (numerator * lower + shift) +
            denominator * targetOffset) +
          targetSlope * numerator * (source - lower) := by
            rw [← hsource]
            ring
      _ <
          denominator * (sourceSlope * lower + sourceOffset) +
            denominator * sourceSlope * (source - lower) :=
        add_lt_add_of_lt_of_le hbase hmono
      _ = denominator * (sourceSlope * source + sourceOffset) := by
        rw [← hsource]
        ring
  exact (Nat.mul_lt_mul_left hden).mp hscaled

/-- Soundness of one checked affine rule. -/
theorem affineRule_sound
    (C : AffineReturnCertificate27)
    (r : AffineReturnRule27 C.stateCount)
    (hcheck : C.ruleCheck r = true)
    {m n : ℕ}
    (hm : C.stateOf m = r.target)
    (hn : C.stateOf n = r.source)
    (hlower : r.lowerBound ≤ n)
    (haffine : r.denominator * m = r.numerator * n + r.shift) :
    C.potential m < C.potential n := by
  simp only [AffineReturnCertificate27.ruleCheck, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨hden, hcoeff, hbase⟩
  unfold AffineReturnCertificate27.potential
  rw [hm, hn]
  exact affinePotential_lt_of_rule
    (of_decide_eq_true hden)
    (of_decide_eq_true hcoeff)
    (of_decide_eq_true hbase)
    hlower haffine

/-- Soundness of the complete finite Boolean table check. -/
theorem affineRules_sound (C : AffineReturnCertificate27) :
    ∀ rules : List (AffineReturnRule27 C.stateCount),
      C.checkRules rules = true →
      ∀ r ∈ rules, C.ruleCheck r = true := by
  intro rules
  induction rules with
  | nil =>
      intro _ r hr
      simp at hr
  | cons head tail ih =>
      intro hcheck r hr
      simp only [AffineReturnCertificate27.checkRules, Bool.and_eq_true] at hcheck
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hcheck.1
      · exact ih hcheck.2 r hr

/-- A valid affine certificate induces a natural-valued ranking for every
actual first return. -/
theorem returnRanking27_of_affineCertificate
    (C : AffineReturnCertificate27) (hvalid : C.Valid) :
    ReturnRanking27 C.potential := by
  intro m n hret
  obtain ⟨r, hrules, hm, hn, hlower, haffine⟩ := hvalid.2 hret
  have hrcheck : C.ruleCheck r = true :=
    affineRules_sound C C.rules hvalid.1 r hrules
  exact affineRule_sound C r hrcheck hm hn hlower haffine

/-- Affine first-return certificate plus bad-orbit capture implies shortcut
Collatz. -/
theorem AFFINE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27) (hvalid : C.Valid) : ShortcutCollatz :=
  BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_SHORTCUT_COLLATZ
    hCapture C.potential (returnRanking27_of_affineCertificate C hvalid)

/-- Affine first-return certificate plus bad-orbit capture implies ordinary
Collatz. -/
theorem AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27) (hvalid : C.Valid) : Collatz :=
  BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_COLLATZ
    hCapture C.potential (returnRanking27_of_affineCertificate C hvalid)

end FrontierSuper
