import BUGEAUD_DURAND.PrefixTrace
import BUGEAUD_DURAND.FirstMomentSchedule

/-! Real prefix profile of the very same cyclic trace operator.
Two-sided discrepancy estimates can feed the first-moment reduction;
this file does not establish those quantitative estimates. -/
namespace BugeaudDurand.PrefixProfile

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.CyclicCharacter
open BugeaudDurand.ComplexCharacter BugeaudDurand.PrefixTrace
open BugeaudDurand.WeightedFlow BugeaudDurand.EarlyEnvelope

noncomputable section

def prefixExpected {h m Q c : ℕ} (hh : h ≤ m) (w : Word h) : ℝ :=
  ((extensions hh w).card:ℝ)*(shellZero ℂ Q c).re / ((3^m:ℕ):ℝ)

def prefixDiscrepancy {h m Q c : ℕ} (hh : h ≤ m) (w : Word h) : ℝ :=
  (∑ a ∈ extensions hh w,
    shellRemainder (complexRootCharacter (3^m) (by positivity)) Q c a).re /
      ((3^m:ℕ):ℝ)

/-- The literal integer prefix mass equals expected zero-mode mass
plus a real discrepancy. This uses the concrete complex character. -/
theorem BD_prefix_profile {h m Q c : ℕ} (hh : h ≤ m) (w : Word h)
    (hQ : 1 < Q) (hs : 2*c*(2*Q) < 3^m) :
    (prefixMass hh (hitMultiplicity Q c) w:ℝ) =
      prefixExpected (Q := Q) (c := c) hh w +
      prefixDiscrepancy (Q := Q) (c := c) hh w := by
  have he := congrArg Complex.re
    (BD_prefixMass_trace_split (complexRootCharacter (3^m) (by positivity))
      hh w hQ hs)
  have he' : ((3^m:ℕ):ℝ)*(prefixMass hh (hitMultiplicity Q c) w:ℝ) =
      ((extensions hh w).card:ℝ)*(shellZero ℂ Q c).re +
        (∑ a ∈ extensions hh w,
          shellRemainder (complexRootCharacter (3^m) (by positivity)) Q c a).re := by
    have hpow : Complex.ofReal ((3:ℝ)^m) = (3:ℂ)^m := by
      rw [Complex.ofReal_pow]
      norm_num
    have hre : ((3:ℂ)^m).re = (3:ℝ)^m :=
      (congrArg Complex.re hpow).symm.trans (Complex.ofReal_re _)
    simpa [Complex.mul_re,hre] using he
  unfold prefixExpected prefixDiscrepancy
  rw [← add_div]
  exact (eq_div_iff (by positivity : ((3^m:ℕ):ℝ) ≠ 0)).mpr
    (by simpa only [mul_comm] using he')

/-- General first-moment comparison: lower and upper bounds measured
against a common baseline imply the relative descendant envelope. -/
theorem BD_relative_from_baseline (H H' B L U g : ℝ)
    (hL : 0 < L) (hU : 0 ≤ U) (hg : 0 ≤ g)
    (hparent : L*B ≤ H) (hchild : H' ≤ U*g*B) :
    H' ≤ (U/L)*g*H := by
  calc
    _ ≤ U*g*B := hchild
    _ = ((U/L)*g)*(L*B) := by field_simp [hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hparent
      (mul_nonneg (div_nonneg hU hL.le) hg)

/-- At a parent and descendant, arithmetic discrepancy intervals
produce the exact relative first-moment cap used in B08. -/
theorem BD_prefix_envelope_of_profiles {h k m Q c : ℕ}
    (hh : h ≤ k) (hk : k ≤ m) (w : Word h) (a : Word k)
    (hQ : 1 < Q) (hs : 2*c*(2*Q) < 3^m)
    (B L U v : ℝ) (hL : 0 < L) (hU : 0 ≤ U)
    (hp : L*B ≤ prefixExpected (Q := Q) (c := c) (hh.trans hk) w +
        prefixDiscrepancy (Q := Q) (c := c) (hh.trans hk) w)
    (ha : prefixExpected (Q := Q) (c := c) hk a +
        prefixDiscrepancy (Q := Q) (c := c) hk a ≤
          U*(3:ℝ)^(-v*((k-h:ℕ):ℝ))*B) :
    (prefixMass hk (hitMultiplicity Q c) a:ℝ) ≤
      exponentialEnvelope h (U/L) v k *
        (prefixMass (hh.trans hk) (hitMultiplicity Q c) w:ℝ) := by
  rw [← BD_prefix_profile (hh.trans hk) w hQ hs] at hp
  rw [← BD_prefix_profile hk a hQ hs] at ha
  exact BD_relative_from_baseline _ _ B L U _
    hL hU (Real.rpow_nonneg (by norm_num) _) hp ha

#print axioms BD_prefix_profile
#print axioms BD_relative_from_baseline
#print axioms BD_prefix_envelope_of_profiles

end
end BugeaudDurand.PrefixProfile
