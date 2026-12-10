import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreMassIdentity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FacePhaseGeometry_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Phase-box hit required only on the thin face core. -/
def FaceCorePositiveBoxHit (H : ℕ) (t δ : ℝ) : Prop :=
  ∀ i : FaceCoreIndexType H,
    ∃ m : ℤ, ∃ e : ℝ,
      |e| ≤ δ ∧
      (positiveFaceWeightedPacket H).frequency i.1 * t =
        (e - Real.pi / 2) + (m : ℝ) * (2 * Real.pi)

/-- Core contribution to the positive face defect. -/
def faceCorePositiveDefect (H : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if faceCoreIndex H i then
      (positiveFaceWeightedPacket H).weight i *
        (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t))
    else 0

/-- Outside-core contribution to the positive face defect. -/
def faceTailPositiveDefect (H : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if faceCoreIndex H i then 0
    else
      (positiveFaceWeightedPacket H).weight i *
        (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t))

/-- Exact core/tail decomposition of the full face defect. -/
theorem positiveDefect_eq_core_add_tail (H : ℕ) (t : ℝ) :
    (positiveFaceWeightedPacket H).positiveDefect t =
      faceCorePositiveDefect H t + faceTailPositiveDefect H t := by
  unfold WeightedPhasePacket.positiveDefect faceCorePositiveDefect
    faceTailPositiveDefect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : faceCoreIndex H i <;> simp [hi]

/-- A core box hit gives the same quadratic defect bound on the core mass. -/
theorem faceCorePositiveDefect_le_of_boxHit
    (H : ℕ) {t δ : ℝ}
    (hδ : 0 ≤ δ)
    (hHit : FaceCorePositiveBoxHit H t δ) :
    faceCorePositiveDefect H t ≤
      (δ ^ 2 / 2) * faceCoreMass H := by
  unfold faceCorePositiveDefect faceCoreMass
  calc
    ∑ i : Fin (positiveFaceWeightedPacket H).n,
        if faceCoreIndex H i then
          (positiveFaceWeightedPacket H).weight i *
            (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t))
        else 0
      ≤
    ∑ i : Fin (positiveFaceWeightedPacket H).n,
        if faceCoreIndex H i then
          (positiveFaceWeightedPacket H).weight i * (δ ^ 2 / 2)
        else 0 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : faceCoreIndex H i
          · simp only [hi, if_true]
            let ic : FaceCoreIndexType H := ⟨i, hi⟩
            obtain ⟨m, e, he, hphase⟩ := hHit ic
            have hsin :
                Real.sin ((positiveFaceWeightedPacket H).frequency i * t) =
                  Real.sin (e - Real.pi / 2) := by
              rw [hphase]
              simpa using
                Real.sin_add_int_mul_two_pi (e - Real.pi / 2) m
            have he' : |e| ≤ |δ| := by
              simpa [abs_of_nonneg hδ] using he
            have heSq : e ^ 2 ≤ δ ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg e) he' 2
            have hscalar :
                1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t) ≤
                  δ ^ 2 / 2 := by
              rw [hsin]
              exact (one_add_sin_face_error_le (e := e)).trans (by linarith)
            exact mul_le_mul_of_nonneg_left hscalar
              ((positiveFaceWeightedPacket H).weight_nonneg i)
          · simp [hi]
    _ = (δ ^ 2 / 2) *
        ∑ i : Fin (positiveFaceWeightedPacket H).n,
          if faceCoreIndex H i then
            (positiveFaceWeightedPacket H).weight i
          else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : faceCoreIndex H i <;> simp [hi] <;> ring

/-- Tail defect is bounded by twice the discarded face mass. -/
theorem faceTailPositiveDefect_le (H : ℕ) (t : ℝ) :
    faceTailPositiveDefect H t ≤
      2 * ((positiveFaceWeightedPacket H).mass - faceCoreMass H) := by
  unfold faceTailPositiveDefect WeightedPhasePacket.mass faceCoreMass
  have hterm :
      ∀ i : Fin (positiveFaceWeightedPacket H).n,
        (if faceCoreIndex H i then 0
         else (positiveFaceWeightedPacket H).weight i *
           (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t)))
        ≤
        2 *
          (if faceCoreIndex H i then 0
           else (positiveFaceWeightedPacket H).weight i) := by
    intro i
    by_cases hi : faceCoreIndex H i
    · simp [hi]
    · simp only [hi, if_false]
      have hs :
          1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t) ≤ 2 := by
        linarith [Real.sin_le_one ((positiveFaceWeightedPacket H).frequency i * t)]
      exact mul_le_mul_of_nonneg_left hs
        ((positiveFaceWeightedPacket H).weight_nonneg i)
  have hsum := Finset.sum_le_sum fun i _ => hterm i
  calc
    _ ≤ 2 * ∑ i : Fin (positiveFaceWeightedPacket H).n,
        (if faceCoreIndex H i then 0
         else (positiveFaceWeightedPacket H).weight i) := by
          simpa [Finset.mul_sum] using hsum
    _ = 2 * ((∑ i : Fin (positiveFaceWeightedPacket H).n,
          (positiveFaceWeightedPacket H).weight i) -
        ∑ i : Fin (positiveFaceWeightedPacket H).n,
          if faceCoreIndex H i then
            (positiveFaceWeightedPacket H).weight i else 0) := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : faceCoreIndex H i <;> simp [hi]
    _ = _ := by ring

/-- Core alignment plus small discarded mass controls the full positive defect. -/
theorem positiveDefect_le_of_coreBoxHit
    (H : ℕ) {t δ tail : ℝ}
    (hδ : 0 ≤ δ)
    (hHit : FaceCorePositiveBoxHit H t δ)
    (hTail :
      (positiveFaceWeightedPacket H).mass - faceCoreMass H ≤ tail) :
    (positiveFaceWeightedPacket H).positiveDefect t ≤
      (δ ^ 2 / 2) * faceCoreMass H + 2 * tail := by
  rw [positiveDefect_eq_core_add_tail]
  exact add_le_add
    (faceCorePositiveDefect_le_of_boxHit H hδ hHit)
    ((faceTailPositiveDefect_le H t).trans
      (mul_le_mul_of_nonneg_left hTail (by norm_num)))

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
