import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled
import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false
noncomputable section

open Set Metric

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
All actual positive-height zeta zeros up to T, with no critical-line
restriction.  This is the carrier to which the classical Riemann-von Mangoldt
count applies unconditionally.
-/
def zetaPositiveZerosUpToHeightSet (T : ℝ) : Set ℂ :=
  {s | s ∈ riemannZetaZeros ∧ 0 < s.im ∧ s.im ≤ T}

/-- Positive-height zeta zeros are automatically nontrivial in Mathlib's RH sense. -/
theorem positiveZetaZero_nontrivial
    {s : ℂ}
    (hz : s ∈ riemannZetaZeros)
    (him : 0 < s.im) :
    (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  constructor
  · rintro ⟨n, hn⟩
    have him0 := congrArg Complex.im hn
    simp at him0
    linarith
  · intro hs
    have him0 := congrArg Complex.im hs
    simp at him0
    linarith

/-- Literal Mathlib RH sends every positive-height zeta zero to Re(s)=1/2. -/
theorem positiveZetaZero_re_eq_half
    (hRH : RiemannHypothesis)
    {s : ℂ}
    (hz : s ∈ riemannZetaZeros)
    (him : 0 < s.im) :
    s.re = (1 / 2 : ℝ) := by
  obtain ⟨htriv, hone⟩ := positiveZetaZero_nontrivial hz him
  exact hRH s hz htriv hone

/--
Under literal Mathlib RH, the all-positive and critical-line bounded zero sets
are exactly equal.
-/
theorem zetaPositiveZerosUpToHeightSet_eq_critical
    (hRH : RiemannHypothesis) (T : ℝ) :
    zetaPositiveZerosUpToHeightSet T =
      zetaCriticalZerosUpToHeightSet T := by
  ext s
  constructor
  · intro hs
    exact ⟨hs.1, positiveZetaZero_re_eq_half hRH hs.1 hs.2.1, hs.2.1, hs.2.2⟩
  · intro hs
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩

/-- Finite type of all positive-height zeta zeros up to T. -/
def ZetaPositiveZeroUpToHeight (T : ℝ) : Type :=
  {s : ℂ // s ∈ zetaPositiveZerosUpToHeightSet T}

/--
Finiteness of the unconditional positive-height carrier follows from the same
compact-intersection theorem used for the critical carrier.
-/
theorem zetaPositiveZerosUpToHeightSet_finite (T : ℝ) :
    (zetaPositiveZerosUpToHeightSet T).Finite := by
  have hcompact :
      IsCompact (closedBall (0 : ℂ) (2 + |T|)) :=
    ProperSpace.isCompact_closedBall (0 : ℂ) (2 + |T|)
  apply hcompact.inter_riemannZetaZeros_finite.subset
  intro s hs
  refine ⟨?_, hs.1⟩
  rw [mem_closedBall, dist_zero_right]
  have him : |s.im| = s.im := abs_of_pos hs.2.1
  have hstrip :
      s.re ≤ 1 := by
    exact riemannZeta_zero_re_le_one hs.1
  have hreLower :
      0 ≤ s.re := by
    have hnontriv := positiveZetaZero_nontrivial hs.1 hs.2.1
    exact riemannZeta_zero_re_nonneg_of_nontrivial hs.1 hnontriv.1
  have hre : |s.re| = s.re := abs_of_nonneg hreLower
  calc
    ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    _ = s.re + s.im := by rw [hre, him]
    _ ≤ 2 + |T| := by
      have himT : s.im ≤ |T| := hs.2.2.trans (le_abs_self T)
      linarith

noncomputable instance zetaPositiveZeroUpToHeight_fintype (T : ℝ) :
    Fintype (ZetaPositiveZeroUpToHeight T) :=
  (zetaPositiveZerosUpToHeightSet_finite T).fintype

/-- Multiplicity-weighted unconditional positive-height count. -/
def positiveZeroCount (T : ℝ) : ℕ :=
  ∑ s : ZetaPositiveZeroUpToHeight T,
    analyticOrderNatAt riemannZeta s.1

/-- Twice the unconditional positive-height reciprocal-ordinate mass. -/
def positiveReciprocalMass (T : ℝ) : ℝ :=
  2 * ∑ s : ZetaPositiveZeroUpToHeight T,
    (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im

/--
RH transport target for the classical support quantities.  This is a finite
reindexing theorem, not an analytical assumption.
-/
def RHZeroCarrierTransport (hRH : RiemannHypothesis) : Prop :=
  (∀ T : ℝ, positiveZeroCount T = criticalZeroCount T) ∧
  (∀ T : ℝ, positiveReciprocalMass T = criticalReciprocalMass T)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
