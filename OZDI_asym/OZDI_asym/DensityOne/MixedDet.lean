import OZDI_asym.DensityOne.ProductZeros
import OZDI_asym.DensityOne.RowSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A mixed determinant for the offset rows

Each row may come from the kernel for a different cutoff. The smallest
product of GP points has exactly one contributor. Its coefficient is
the determinant of the last blocks of the chosen kernel vectors.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {s : ℕ}

def rowSample (n : ι → Fin s) (q : ∀ i, Fin ((n i).val + 1) × ι → ℝ)
    (u : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ l : Fin ((n i).val + 1), point l.val ^ u * q i (l,j)

/-- Multilinearity expands the determinant into at most s^card(ι) terms. -/
theorem end_det (n : ι → Fin s) (q : ∀ i, Fin ((n i).val + 1) × ι → ℝ)
    (T : Finset ℕ) (hT : s ^ Fintype.card ι ≤ T.card)
    (hz : ∀ u ∈ T, (rowSample n q u).det = 0) :
    (Matrix.of fun i j => q i (Fin.last (n i).val, j)).det = 0 := by
  classical
  let J := ∀ i, Fin ((n i).val + 1)
  let p : J := fun i => Fin.last (n i).val
  let b (f : J) : ℝ := ∏ i, point (f i).val
  let c (f : J) : ℝ := (Matrix.of fun i j => q i (f i,j)).det
  have hp (l : ℕ) : 0 < point l := by unfold point; positivity
  change c p = 0
  refine product_sum_unique T b c p ?_ ?_ ?_ ?_
  · intro j
    exact Finset.prod_pos fun i _ => hp _
  · intro f hne
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ p i := not_forall.mp (mt funext hne)
    have hle (j : ι) : (f j).val ≤ (p j).val := Nat.le_of_lt_succ (f j).isLt
    have hlt : (f i).val < (p i).val :=
      lt_of_le_of_ne (hle i) (fun h => hi (Fin.ext h))
    exact Finset.prod_lt_prod (fun j _ => hp _) (fun j _ => point_strictAnti.antitone (hle j))
      ⟨i, Finset.mem_univ _, point_strictAnti hlt⟩
  · apply le_trans _ hT
    unfold J
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _i : ι, s := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        rw [Fintype.card_fin]
        exact (n i).isLt
      _ = _ := by simp
  · intro u hu
    let d : MultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
      Matrix.detRowAlternating.toMultilinearMap
    let g (i : ι) (l : Fin ((n i).val + 1)) : ι → ℝ :=
      point l.val ^ u • (fun j => q i (l,j))
    have he : d (fun i => ∑ l, g i l) = (rowSample n q u).det := by
      change d _ = d (fun i j => ∑ l : Fin ((n i).val + 1), point l.val ^ u * q i (l,j))
      apply congrArg d
      funext i j
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hz u hu, ← he, d.map_sum g]
    refine Finset.sum_congr rfl ?_
    intro f _
    unfold g
    rw [d.map_smul_univ, smul_eq_mul, ← Finset.prod_pow]
    exact mul_comm _ _

def offsetMatrix (u : κ → ℕ) (a : κ → ι → ℝ) (n : Fin s) :
    Matrix κ (Fin (n.val + 1) × ι) ℝ :=
  Matrix.of fun i k => point k.1.val ^ u i * a i k.2

/-- At each sampled site the nonzero row annihilates the mixed matrix.
This proves the determinant obstruction required by common_offset_rows. -/
theorem offset_singular (u : κ → ℕ) (a : κ → ι → ℝ)
    (hu : Function.Injective u) (ha : ∀ k, ∃ j, a k j ≠ 0)
    (hcard : s ^ Fintype.card ι ≤ Fintype.card κ) (V : ι → ι → ℝ)
    (hv : ∀ i, V i ∈ kernelEnds (offsetMatrix (s := s) u a) (fun n => Fin.last n.val)) :
    (Matrix.of V).det = 0 := by
  classical
  unfold kernelEnds at hv
  change ∀ i, ∃ n : Fin s, ∃ q : Fin (n.val + 1) × ι → ℝ, (offsetMatrix u a n).mulVec q = 0 ∧ (fun j => q (Fin.last n.val, j)) = V i at hv
  choose n q hq hlast using hv
  have hV : V = fun i j => q i (Fin.last (n i).val, j) :=
    funext fun i => (hlast i).symm
  rw [hV]
  apply end_det n q (Finset.univ.image u) (by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ]
    exact hcard)
  intro x hx
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  have hzero : (rowSample n q (u k)).mulVec (a k) = 0 := by
    funext i
    have h := congrFun (hq i) k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, offsetMatrix,
      Matrix.of_apply, Pi.zero_apply] at h
    simp only [Matrix.mulVec, dotProduct, rowSample, Matrix.of_apply, Pi.zero_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro l _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  by_contra hn
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((rowSample n q (u k)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  have hak : a k = 0 := hinj (hzero.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨j, hj⟩ := ha k
  exact hj (congrFun hak j)

end Secondgen.Admission.OZDIAsym.DensityOne

end
