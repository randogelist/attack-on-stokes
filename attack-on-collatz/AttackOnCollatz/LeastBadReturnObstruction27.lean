import AttackOnCollatz.LocalFirstReturn27
import AttackOnCollatz.PositiveAffineShift27

/-!
# Least-bad-section obstruction for the modulo-27 return system

Assume global bad-orbit capture and suppose shortcut Collatz fails. Capture
produces a bad point in the section `20 mod 27`; well-ordering then selects the
least such section point `n`. The local excursion theorem supplies its first
return `m`, and badness propagates to `m`, so minimality forces `n ≤ m`.

Every first return has a canonical dyadic affine rule. The least-bad inequality
eliminates the genuinely contracting, above-threshold case. Consequently the
return must lie in one of three explicit obstruction classes:

* a contracting rule below its finite threshold;
* an expanding rule with zero source or target defect;
* an expanding rule with strict two-adic defect-valuation descent.

The positivity theorem for expanding affine shifts then removes both zero-defect
classes, leaving only the finite contracting exception or strict valuation
descent. These are reduction theorems. They do not exclude the remaining
obstruction classes and do not prove the capture input or Collatz.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- A bad point already lying in the selected modulo-27 section. -/
def BadSectionPoint27 (n : ℕ) : Prop :=
  TwentyModTwentySeven n ∧ ¬ ReachesOne n

/-- Capture converts any counterexample to a bad section point. -/
theorem exists_badSectionPoint27_of_capture_not_collatz
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hnot : ¬ CollatzConjecture) :
    ∃ n : ℕ, BadSectionPoint27 n := by
  have hcounter : ∃ n : ℕ, 0 < n ∧ ¬ ReachesOne n := by
    by_contra hnone
    apply hnot
    intro n hn
    by_contra hbad
    exact hnone ⟨n, hn, hbad⟩
  obtain ⟨n, hn, hbad⟩ := hcounter
  have hbadFrontier : FrontierSuper.Bad n := by
    intro hreach
    exact hbad ((reachesOne_iff_frontier n).2 hreach)
  obtain ⟨k, hsection⟩ := hCapture n hn hbadFrontier
  let s := FrontierSuper.iter FrontierSuper.shortcut k n
  refine ⟨s, ?_, ?_⟩
  · simpa [s] using hsection
  · intro hsReach
    have hsFrontier : FrontierSuper.ReachesOne s :=
      (reachesOne_iff_frontier s).1 hsReach
    have hiterFrontier :
        FrontierSuper.ReachesOne
          (FrontierSuper.iter FrontierSuper.shortcut k n) := by
      simpa [s] using hsFrontier
    exact hbadFrontier
      (FrontierSuper.reachesOne_of_reachesOne_iter n k hiterFrontier)

/-- Exact obstruction forced by the first return of the least bad section
point. The residue parameter is the canonical one for the returned dyadic
prefix. -/
theorem leastBadSectionPoint27_return_obstruction
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hnot : ¬ CollatzConjecture) :
    ∃ n m k : ℕ,
      BadSectionPoint27 n ∧
      FirstReturn27 m n ∧
      n ≤ m ∧
      0 < k ∧
      let r := n % prefixDenominator k
      prefixDenominator k * m =
          prefixNumerator k r * n + prefixShift k r ∧
        ((prefixNumerator k r < prefixDenominator k ∧
            (prefixDenominator k - prefixNumerator k r) * n ≤
              prefixShift k r) ∨
          (prefixDenominator k ≤ prefixNumerator k r ∧
            (prefixExpansionDefect k r m = 0 ∨
              prefixExpansionDefect k r n = 0 ∨
              padicValNat 2 (prefixExpansionDefect k r m) <
                padicValNat 2 (prefixExpansionDefect k r n)))) := by
  classical
  have hexists : ∃ n : ℕ, BadSectionPoint27 n :=
    exists_badSectionPoint27_of_capture_not_collatz hCapture hnot
  let n := Nat.find hexists
  have hnBad : BadSectionPoint27 n := by
    simpa [n] using Nat.find_spec hexists
  obtain ⟨m, hret⟩ := firstReturn27_of_bad_section hnBad.1 hnBad.2
  have hmBad : BadSectionPoint27 m := by
    refine ⟨hret.2.1, ?_⟩
    intro hmReach
    exact hnBad.2 (reachesOne_of_firstReturn27 hret hmReach)
  have hle : n ≤ m := by
    by_contra hnotle
    have hlt : m < n := by omega
    have hminimal : ¬ BadSectionPoint27 m :=
      Nat.find_min hexists (by simpa [n] using hlt)
    exact hminimal hmBad
  obtain ⟨k, hk, hrule⟩ :=
    firstReturn27_has_contracting_or_expanding_rule hret
  dsimp at hrule
  have haffine := hrule.1
  have hlocal := prefixRule_numeric_or_defect_descent
    (k := k) (r := n % prefixDenominator k) (m := m) (n := n)
    hk haffine
  refine ⟨n, m, k, hnBad, hret, hle, hk, ?_⟩
  dsimp
  refine ⟨haffine, ?_⟩
  rcases hlocal with hcontract | hexpand
  · left
    refine ⟨hcontract.1, ?_⟩
    by_contra hthresholdFail
    have hthreshold :
        prefixShift k (n % prefixDenominator k) <
          (prefixDenominator k -
            prefixNumerator k (n % prefixDenominator k)) * n := by
      omega
    have hmn : m < n := hcontract.2 hthreshold
    omega
  · right
    refine ⟨hexpand.1, ?_⟩
    by_cases htarget :
        prefixExpansionDefect k (n % prefixDenominator k) m = 0
    · exact Or.inl htarget
    by_cases hsource :
        prefixExpansionDefect k (n % prefixDenominator k) n = 0
    · exact Or.inr (Or.inl hsource)
    · exact Or.inr (Or.inr (hexpand.2 htarget hsource))

/-- Sharpened least-bad obstruction. Positive expanding affine shift makes the
source and target defects automatically nonzero, so a hypothetical least bad
section point has only two possible first-return classes: a finite contracting
threshold exception, or strict two-adic expansion-defect descent. -/
theorem leastBadSectionPoint27_sharp_return_obstruction
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hnot : ¬ CollatzConjecture) :
    ∃ n m k : ℕ,
      BadSectionPoint27 n ∧
      FirstReturn27 m n ∧
      n ≤ m ∧
      0 < k ∧
      let r := n % prefixDenominator k
      prefixDenominator k * m =
          prefixNumerator k r * n + prefixShift k r ∧
        ((prefixNumerator k r < prefixDenominator k ∧
            (prefixDenominator k - prefixNumerator k r) * n ≤
              prefixShift k r) ∨
          (prefixDenominator k ≤ prefixNumerator k r ∧
            padicValNat 2 (prefixExpansionDefect k r m) <
              padicValNat 2 (prefixExpansionDefect k r n))) := by
  obtain ⟨n, m, k, hnBad, hret, hle, hk, hraw⟩ :=
    leastBadSectionPoint27_return_obstruction hCapture hnot
  refine ⟨n, m, k, hnBad, hret, hle, hk, ?_⟩
  dsimp at hraw ⊢
  refine ⟨hraw.1, ?_⟩
  rcases hraw.2 with hcontract | hexpand
  · exact Or.inl hcontract
  · refine Or.inr ⟨hexpand.1, ?_⟩
    rcases hexpand.2 with htarget | hsource | hdescent
    · exact False.elim
        ((prefixExpansionDefect_ne_zero_of_expanding
          (k := k) (r := n % prefixDenominator k)
          hk hexpand.1 m) htarget)
    · exact False.elim
        ((prefixExpansionDefect_ne_zero_of_expanding
          (k := k) (r := n % prefixDenominator k)
          hk hexpand.1 n) hsource)
    · exact hdescent

end AttackOnCollatz
