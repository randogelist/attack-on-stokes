import OZDI_asym.DensityOne.MinorBound
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Bounded coefficient recovery from a rectangular system

Choose basis rows, then pivot columns in the resulting matrix. The solution
on the square minor is unique and agrees with a representation in the full
row space. Extending by zero preserves the sum of absolute weights.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem mem_row_span_iff_sum (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    v ∈ Submodule.span ℝ (Set.range A.row) ↔
      ∃ y : ι → ℝ, ∀ j, (∑ i, y i * A i j) = v j := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun y => ?_
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]

/-- Select as many pivot columns as there are independent rows. -/
private theorem pivot_columns (B : Matrix ι κ ℝ) [DecidableEq ι]
    (hB : LinearIndependent ℝ B.row) :
    ∃ c : ι → κ, Function.Injective c ∧
      IsUnit (Matrix.of fun i j => B i (c j)) := by
  classical
  obtain ⟨η, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ B.col
  let _ : Fintype η := Fintype.ofInjective a ha
  let C : Matrix η ι ℝ := Matrix.of fun i j => B j (a i)
  have hrank : C.rank = Fintype.card η :=
    LinearIndependent.rank_matrix (M := C) hli
  have he : Fintype.card ι = Fintype.card η := by
    rw [← LinearIndependent.rank_matrix (M := B) hB, ← hrank,
      Matrix.rank_eq_finrank_span_cols B, Matrix.rank_eq_finrank_span_row C]
    exact congrArg (fun V : Submodule ℝ (ι → ℝ) => Module.finrank ℝ V) hspan.symm
  let e : ι ≃ η := Fintype.equivOfCardEq he
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact hli.comp e e.injective

/-- A solution supported on independent rows obeys the Cramer bound with
the number of columns as a uniform upper bound for the minor size. -/
theorem exists_rectangular_weights (A : Matrix ι κ ℝ) (v : κ → ℝ)
    {H : ℝ} {D : ℕ} (d : κ → ℕ)
    (hspan : v ∈ Submodule.span ℝ (Set.range A.row)) (hH : 1 ≤ H)
    (ha : ∀ i j, |A i j| ≤ H) (hv : ∀ j, |v j| ≤ 1)
    (hd : ∀ j, 0 < d j) (hD : ∀ j, d j ≤ D) (hD0 : 0 < D)
    (hz : ∀ i j, ∃ z : ℤ, (d j : ℝ) * A i j = (z : ℝ)) :
    ∃ z : ι → ℝ, (∀ j, (∑ i, z i * A i j) = v j) ∧
      (∑ i, |z i|) ≤ minorWeight (Fintype.card κ) H D := by
  classical
  obtain ⟨ρ, r, hr, hrow, hli⟩ := exists_linearIndependent' ℝ A.row
  let _ : Fintype ρ := Fintype.ofInjective r hr
  let B : Matrix ρ κ ℝ := Matrix.of fun i j => A (r i) j
  have hb : v ∈ Submodule.span ℝ (Set.range B.row) := by
    rw [← hrow] at hspan
    exact hspan
  obtain ⟨y, hy⟩ := (mem_row_span_iff_sum B v).mp hb
  obtain ⟨c, hc, hunit⟩ := pivot_columns B hli
  let S : Matrix ρ ρ ℝ := Matrix.of fun i j => B i (c j)
  have hdet : S.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det S |>.mp hunit).ne_zero
  obtain ⟨z, hsolve, hbound⟩ := exists_bounded_weights S (v ∘ c) (d ∘ c)
    hdet hH (fun i j => ha (r i) (c j)) (fun j => hv (c j))
    (fun j => hd (c j)) (fun j => hD (c j)) (fun i j => hz (r i) (c j))
  have hyz : y = z := by
    apply (Matrix.vecMul_injective_iff_isUnit (A := S)).mpr hunit
    funext j
    change (∑ i, y i * B i (c j)) = ∑ i, z i * S i j
    exact (hy (c j)).trans (hsolve j).symm
  rw [hyz] at hy
  let w : ι → ℝ := Function.extend r z 0
  have hw (i : ρ) : w (r i) = z i := hr.extend_apply z 0 i
  have hw0 (i : ι) (hi : i ∉ Set.range r) : w i = 0 :=
    Function.extend_apply' (f := r) z (0 : ι → ℝ) i hi
  refine ⟨w, ?_, ?_⟩
  · intro j
    calc
      _ = ∑ i, z i * B i j := by
        symm
        refine Fintype.sum_of_injective r hr _ _ ?_ ?_
        · intro i hi
          rw [hw0 i hi, zero_mul]
        · intro i
          simp only [hw, B, Matrix.of_apply]
      _ = v j := hy j
  · calc
      _ = ∑ i, |z i| := by
        symm
        refine Fintype.sum_of_injective r hr _ _ ?_ ?_
        · intro i hi
          rw [hw0 i hi, abs_zero]
        · intro i
          rw [hw]
      _ ≤ _ := hbound.trans (minorWeight_mono (Fintype.card_le_of_injective c hc) hH hD0)

theorem exists_rectangular_weights_of_sum (A : Matrix ι κ ℝ) (v : κ → ℝ)
    {H : ℝ} {D : ℕ} (d : κ → ℕ)
    (hspan : ∃ y : ι → ℝ, ∀ j, (∑ i, y i * A i j) = v j) (hH : 1 ≤ H)
    (ha : ∀ i j, |A i j| ≤ H) (hv : ∀ j, |v j| ≤ 1)
    (hd : ∀ j, 0 < d j) (hD : ∀ j, d j ≤ D) (hD0 : 0 < D)
    (hz : ∀ i j, ∃ z : ℤ, (d j : ℝ) * A i j = (z : ℝ)) :
    ∃ z : ι → ℝ, (∀ j, (∑ i, z i * A i j) = v j) ∧
      (∑ i, |z i|) ≤ minorWeight (Fintype.card κ) H D :=
  exists_rectangular_weights A v d ((mem_row_span_iff_sum A v).mpr hspan)
    hH ha hv hd hD hD0 hz

end Secondgen.Admission.OZDIAsym.DensityOne

end
