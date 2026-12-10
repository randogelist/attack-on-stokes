import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCore_uncompiled
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Number of distinct coordinates retained by the thin face core. -/
def faceCoreCard (H : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (positiveFaceWeightedPacket H).n =>
    faceCoreIndex H i).card

/-- Elementary logarithmic square-root bound. -/
theorem log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  let y := Real.sqrt x
  have hy : 0 ≤ y := Real.sqrt_nonneg x
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx
  have hbase : 0 < 1 + y := by linarith
  have hone :
      1 + x ≤ (1 + y) ^ 2 := by
    rw [← hy2]
    nlinarith
  have hlog :
      Real.log (1 + x) ≤ Real.log ((1 + y) ^ 2) := by
    exact Real.log_le_log (by linarith) hone
  have hp :
      Real.log ((1 + y) ^ 2) = 2 * Real.log (1 + y) := by
    rw [Real.log_pow]
    norm_num
  have hsmall : Real.log (1 + y) ≤ y :=
    Real.log_one_add_le_self (by linarith)
  rw [hp] at hlog
  exact hlog.trans (by linarith)

/-- Every retained core coordinate contributes at least one unit of entropy. -/
theorem faceCoreCard_le_entropy (H : ℕ) :
    (faceCoreCard H : ℝ) ≤ faceCoreEntropy H := by
  unfold faceCoreCard faceCoreEntropy
  push_cast
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : faceCoreIndex H i
  · simp only [hi, if_true]
    have htilt : 0 ≤ faceTilt H := by
      unfold faceTilt
      positivity
    have hw : 0 ≤ (positiveFaceWeightedPacket H).weight i :=
      (positiveFaceWeightedPacket H).weight_nonneg i
    have hlog :
        0 ≤ Real.log
          (1 + faceTilt H * (positiveFaceWeightedPacket H).weight i) := by
      exact Real.log_nonneg (by
        nlinarith [mul_nonneg htilt hw])
    linarith
  · simp [hi]

/-- Core entropy is controlled by a square-root moment of the core weights. -/
theorem faceCoreEntropy_le_sqrt_sum (H : ℕ) :
    faceCoreEntropy H ≤
      (faceCoreCard H : ℝ) +
        2 * Real.sqrt (faceTilt H) *
          ∑ i : Fin (positiveFaceWeightedPacket H).n,
            if faceCoreIndex H i then
              Real.sqrt ((positiveFaceWeightedPacket H).weight i)
            else 0 := by
  unfold faceCoreEntropy faceCoreCard
  have htilt : 0 ≤ faceTilt H := by
    unfold faceTilt
    positivity
  calc
    ∑ i : Fin (positiveFaceWeightedPacket H).n,
        if faceCoreIndex H i then
          1 + Real.log
            (1 + faceTilt H *
              (positiveFaceWeightedPacket H).weight i)
        else 0
      ≤
        ∑ i : Fin (positiveFaceWeightedPacket H).n,
          if faceCoreIndex H i then
            1 + 2 * Real.sqrt
              (faceTilt H * (positiveFaceWeightedPacket H).weight i)
          else 0 := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : faceCoreIndex H i
            · simp only [hi, if_true]
              apply add_le_add_left
              exact log_one_add_le_two_sqrt
                (mul_nonneg htilt
                  ((positiveFaceWeightedPacket H).weight_nonneg i))
                1
            · simp [hi]
    _ =
        (faceCoreCard H : ℝ) +
          2 * Real.sqrt (faceTilt H) *
            ∑ i : Fin (positiveFaceWeightedPacket H).n,
              if faceCoreIndex H i then
                Real.sqrt ((positiveFaceWeightedPacket H).weight i)
              else 0 := by
          simp only [Real.sqrt_mul htilt]
          push_cast
          rw [Finset.sum_ite_irrel, Finset.sum_add_distrib]
          simp [faceCoreCard]
          ring

/--
Finite Cauchy-Schwarz bound for the core square-root weights.
-/
theorem faceCore_sqrtWeight_sum_le (H : ℕ) :
    (∑ i : Fin (positiveFaceWeightedPacket H).n,
      if faceCoreIndex H i then
        Real.sqrt ((positiveFaceWeightedPacket H).weight i)
      else 0)
      ≤
      Real.sqrt (faceCoreCard H) * Real.sqrt (faceCoreMass H) := by
  let f : Fin (positiveFaceWeightedPacket H).n → ℝ :=
    fun i => if faceCoreIndex H i then 1 else 0
  let g : Fin (positiveFaceWeightedPacket H).n → ℝ :=
    fun i => if faceCoreIndex H i then
      (positiveFaceWeightedPacket H).weight i else 0
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    split <;> positivity
  have hg : ∀ i, 0 ≤ g i := by
    intro i
    dsimp [g]
    split
    · exact (positiveFaceWeightedPacket H).weight_nonneg i
    · positivity
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  have hleft :
      (∑ i, Real.sqrt (f i) * Real.sqrt (g i)) =
        ∑ i : Fin (positiveFaceWeightedPacket H).n,
          if faceCoreIndex H i then
            Real.sqrt ((positiveFaceWeightedPacket H).weight i)
          else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : faceCoreIndex H i <;>
      simp [f, g, hi, (positiveFaceWeightedPacket H).weight_nonneg i]
  have hfSum :
      (∑ i, f i) = (faceCoreCard H : ℝ) := by
    unfold faceCoreCard
    simp [f]
  have hgSum :
      (∑ i, g i) = faceCoreMass H := by
    unfold faceCoreMass
    simp [g]
  rw [hleft, hfSum, hgSum] at hcs
  exact hcs

/-- Closed deterministic entropy estimate used by the face-core asymptotics. -/
theorem faceCoreEntropy_le_cauchy (H : ℕ) :
    faceCoreEntropy H ≤
      (faceCoreCard H : ℝ) +
        2 * Real.sqrt (faceTilt H) *
          Real.sqrt (faceCoreCard H) *
          Real.sqrt (faceCoreMass H) := by
  have h1 := faceCoreEntropy_le_sqrt_sum H
  have h2 := faceCore_sqrtWeight_sum_le H
  have hmul :
      2 * Real.sqrt (faceTilt H) *
          (∑ i : Fin (positiveFaceWeightedPacket H).n,
            if faceCoreIndex H i then
              Real.sqrt ((positiveFaceWeightedPacket H).weight i)
            else 0)
        ≤
      2 * Real.sqrt (faceTilt H) *
        (Real.sqrt (faceCoreCard H) * Real.sqrt (faceCoreMass H)) := by
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
