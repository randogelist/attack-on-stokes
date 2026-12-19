import OZDI_asym.DensityOne.PivotWeights
import OZDI_asym.DensityOne.MixedDet

/-!
# Bounded real rows at all frequency cutoffs

The determinant argument fixes one normalized row w. For each cutoff, a
separate pivot minor gives a bounded representation of the same target.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

theorem real_weight_rows {ι κ : Type} [Fintype ι] [Fintype κ]
    {s T : ℕ} {U : ℝ} (hs : 8 ≤ s) (hu : 1 ≤ U) (ht : (T : ℝ) ≤ U)
    (hι : Fintype.card ι ≤ s) (hcard : s ^ Fintype.card ι ≤ Fintype.card κ)
    (u : κ → ℕ) (hinj : Function.Injective u) (huT : ∀ i, u i ≤ T)
    (a : κ → ι → ℝ) (hne : ∀ k, ∃ j, a k j ≠ 0)
    (ha : ∀ i j, |a i j| ≤ Real.exp U) (hint : ∀ i j, ∃ z : ℤ, a i j = (z : ℝ)) :
    ∃ w : ι → ℝ, (∃ j, w j = 1) ∧ ∀ n : Fin s, ∃ z : κ → ℝ,
      (∀ l : Fin (n.val + 1), ∀ j,
        (∑ i, z i * (point l.val ^ u i * a i j)) = if l.val = n.val then w j else 0) ∧
      (∑ i, |z i|) ≤ Real.exp (U * (s : ℝ) ^ 4) := by
  classical
  obtain ⟨w, hw, hw1, hrows⟩ := common_offset_rows
    (ν := fun n : Fin s => Fin (n.val + 1))
    (offsetMatrix (s := s) u a) (fun n => Fin.last n.val)
    (offset_singular u a hinj hne hcard)
  refine ⟨w, hw1, ?_⟩
  intro n
  let v : Fin (n.val + 1) × ι → ℝ :=
    fun k => if k.1 = Fin.last n.val then w k.2 else 0
  have hv (k) : |v k| ≤ 1 := by
    unfold v
    split
    · exact hw _
    · rw [abs_zero]
      exact zero_le_one
  have hspan : ∃ y : κ → ℝ, ∀ k : Fin (n.val + 1) × ι,
      (∑ i, y i * (point k.1.val ^ u i * a i k.2)) = v k := by
    obtain ⟨y, hy⟩ := hrows n
    exact ⟨y, fun k => hy k.1 k.2⟩
  obtain ⟨z, hz, hbound⟩ := pivot_weights hs hu ht hι u huT a ha hint n v hv hspan
  refine ⟨z, ?_, hbound⟩
  intro l j
  have he : l = Fin.last n.val ↔ l.val = n.val :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simpa only [v, he] using hz (l, j)

end Secondgen.Admission.OZDIAsym.DensityOne

end
