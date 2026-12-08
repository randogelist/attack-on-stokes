import AttackOnCollatz.LeastBadReturnObstruction27
import AttackOnCollatz.FirstReturnEquivalence27

/-!
# Exact least-bad obstruction equivalence

The modulo-9 section theorem and modulo-27 excursion analysis now derive
bad-orbit capture internally.  Therefore the sharp least-bad affine return
obstruction is not merely necessary under an external capture premise: its
existence is exactly equivalent to failure of first-return well-foundedness,
and hence exactly equivalent to failure of root shortcut Collatz.

The obstruction carries a least bad section source, its first return, the
canonical dyadic affine rule, and the sharpened residual alternative:

* a contracting rule below its finite threshold; or
* an expanding rule with strict two-adic defect-valuation descent.

No exclusion of either residual class is proved here.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Proof-carrying sharp obstruction produced by a hypothetical least bad
section point. -/
structure SharpLeastBadReturnObstruction27 where
  source : ℕ
  target : ℕ
  depth : ℕ
  badSource : BadSectionPoint27 source
  firstReturn : FirstReturn27 target source
  source_le_target : source ≤ target
  depth_pos : 0 < depth
  affine :
    let r := source % prefixDenominator depth
    prefixDenominator depth * target =
      prefixNumerator depth r * source + prefixShift depth r
  residual :
    let r := source % prefixDenominator depth
    (prefixNumerator depth r < prefixDenominator depth ∧
        (prefixDenominator depth - prefixNumerator depth r) * source ≤
          prefixShift depth r) ∨
      (prefixDenominator depth ≤ prefixNumerator depth r ∧
        padicValNat 2 (prefixExpansionDefect depth r target) <
          padicValNat 2 (prefixExpansionDefect depth r source))

/-- Proposition-level existence of a sharp least-bad return obstruction. -/
def HasSharpLeastBadReturnObstruction27 : Prop :=
  Nonempty SharpLeastBadReturnObstruction27

/-- Failure of root Collatz supplies the packaged sharp obstruction.  Capture
is discharged by the internal modulo-9/modulo-27 theorem. -/
theorem hasSharpLeastBadReturnObstruction27_of_not_collatz
    (hnot : ¬ CollatzConjecture) :
    HasSharpLeastBadReturnObstruction27 := by
  obtain ⟨n, m, k, hbad, hret, hle, hk, hsharp⟩ :=
    leastBadSectionPoint27_sharp_return_obstruction
      badOrbitHitsTwentyModTwentySeven_unconditional hnot
  refine ⟨{
    source := n
    target := m
    depth := k
    badSource := hbad
    firstReturn := hret
    source_le_target := hle
    depth_pos := hk
    affine := ?_
    residual := ?_
  }⟩
  · dsimp at hsharp ⊢
    exact hsharp.1
  · dsimp at hsharp ⊢
    exact hsharp.2

/-- Failure of first-return well-foundedness supplies the same sharp
obstruction through the exact root equivalence. -/
theorem hasSharpLeastBadReturnObstruction27_of_not_wellFounded
    (hnotWF : ¬ WellFounded FrontierSuper.FirstReturn27) :
    HasSharpLeastBadReturnObstruction27 := by
  apply hasSharpLeastBadReturnObstruction27_of_not_collatz
  intro hCollatz
  exact hnotWF (COLLATZ_IFF_WELLFOUNDED_FIRST_RETURN_27.mp hCollatz)

/-- First-return well-foundedness rules out every sharp least-bad obstruction
because it is already equivalent to root Collatz. -/
theorem noSharpLeastBadReturnObstruction27_of_wellFounded
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    ¬ HasSharpLeastBadReturnObstruction27 := by
  rintro ⟨obstruction⟩
  have hCollatz : CollatzConjecture :=
    COLLATZ_IFF_WELLFOUNDED_FIRST_RETURN_27.mpr hWF
  have hsourcePos : 0 < obstruction.source :=
    FrontierSuper.twentyModTwentySeven_pos obstruction.badSource.1
  exact obstruction.badSource.2
    (hCollatz obstruction.source hsourcePos)

/-- First-return well-foundedness is exactly absence of the sharp least-bad
affine return obstruction. -/
theorem wellFoundedFirstReturn27_iff_noSharpLeastBadReturnObstruction :
    WellFounded FrontierSuper.FirstReturn27 ↔
      ¬ HasSharpLeastBadReturnObstruction27 := by
  constructor
  · exact noSharpLeastBadReturnObstruction27_of_wellFounded
  · intro hNoObstruction
    by_contra hnotWF
    exact hNoObstruction
      (hasSharpLeastBadReturnObstruction27_of_not_wellFounded hnotWF)

/-- Root shortcut Collatz is exactly absence of the sharp least-bad affine
return obstruction. -/
theorem COLLATZ_IFF_NO_SHARP_LEAST_BAD_RETURN_OBSTRUCTION_27 :
    CollatzConjecture ↔ ¬ HasSharpLeastBadReturnObstruction27 :=
  COLLATZ_IFF_WELLFOUNDED_FIRST_RETURN_27.trans
    wellFoundedFirstReturn27_iff_noSharpLeastBadReturnObstruction

/-- Negated form: failure of root Collatz is exactly existence of the sharp
least-bad affine return obstruction. -/
theorem NOT_COLLATZ_IFF_SHARP_LEAST_BAD_RETURN_OBSTRUCTION_27 :
    (¬ CollatzConjecture) ↔ HasSharpLeastBadReturnObstruction27 := by
  constructor
  · exact hasSharpLeastBadReturnObstruction27_of_not_collatz
  · intro hObstruction hCollatz
    exact (COLLATZ_IFF_NO_SHARP_LEAST_BAD_RETURN_OBSTRUCTION_27.mp hCollatz)
      hObstruction

/-- Negated first-return form of the same exact obstruction statement. -/
theorem NOT_WELLFOUNDED_FIRST_RETURN_27_IFF_SHARP_OBSTRUCTION :
    (¬ WellFounded FrontierSuper.FirstReturn27) ↔
      HasSharpLeastBadReturnObstruction27 := by
  constructor
  · exact hasSharpLeastBadReturnObstruction27_of_not_wellFounded
  · intro hObstruction hWF
    exact (wellFoundedFirstReturn27_iff_noSharpLeastBadReturnObstruction.mp hWF)
      hObstruction

end AttackOnCollatz
