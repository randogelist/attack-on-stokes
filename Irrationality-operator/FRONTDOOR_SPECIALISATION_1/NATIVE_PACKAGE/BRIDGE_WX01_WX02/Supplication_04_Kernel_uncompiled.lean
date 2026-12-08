import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX01_WX02.Supplication_03_Residue_uncompiled
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
WX01.5–WX01.8. Exact rational kernel, rank-nullity, real scalar extension,
and the dimension interface to WX02. No congruence kernel is substituted
for the rational kernel.
-/
noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1.WX01

def residueLinearMap (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) :
    Coeff h →ₗ[ℚ] (Fin (W.rowCount p h) → ℚ) :=
  (W.residueMatrix p h).mulVecLin

def residueSubspace (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) : Submodule ℚ (Coeff h) :=
  LinearMap.ker (residueLinearMap P W p h)

theorem residueKernel_iff_mem (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) (v : Coeff h) :
    residueKernel P W p h v ↔ v ∈ residueSubspace P W p h := by
  constructor
  · intro hv
    change v ∈ LinearMap.ker (residueLinearMap P W p h)
    rw [LinearMap.mem_ker]
    funext i
    exact hv i
  · intro hv
    change v ∈ LinearMap.ker (residueLinearMap P W p h) at hv
    intro i
    exact congrFun (LinearMap.mem_ker.mp hv) i

theorem residue_rank_nullity (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) :
    (W.residueMatrix p h).rank +
        Module.finrank ℚ (residueSubspace P W p h) = 7*h+1 := by
  simpa [Matrix.rank, residueSubspace, residueLinearMap, Coeff,
    Module.finrank_pi] using
    (residueLinearMap P W p h).finrank_range_add_finrank_ker

theorem constructed_kernel_dim_lower (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) :
    7*h+1-p.val ≤ Module.finrank ℚ (residueSubspace P (constructed P) p h) := by
  have hr := constructed_rank_le_prime P p h
  have hn := residue_rank_nullity P (constructed P) p h
  omega

/-- Apply the exact rank bound to any rational subspace. This does not
assert that the PositiveKreinRow predicate is already a positive
submodule; that separate construction belongs to WX02. -/
theorem intersection_dim_lower (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) (V : Submodule ℚ (Coeff h)) :
    Module.finrank ℚ V - p.val ≤
      Module.finrank ℚ (V ⊓ residueSubspace P (constructed P) p h) := by
  let C := residueSubspace P (constructed P) p h
  have hr := constructed_rank_le_prime P p h
  have hn : ((constructed P).residueMatrix p h).rank + Module.finrank ℚ C =
      7*h+1 := residue_rank_nullity P (constructed P) p h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V C
  have hsup : Module.finrank ℚ (V ⊔ C : Submodule ℚ (Coeff h)) ≤ 7*h+1 := by
    simpa [Coeff, Module.finrank_pi] using
      (Submodule.finrank_le (V ⊔ C : Submodule ℚ (Coeff h)))
  change Module.finrank ℚ V - p.val ≤ Module.finrank ℚ (V ⊓ C : Submodule ℚ (Coeff h))
  omega

theorem intersection_dim_of_positive_dimension (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) (V : Submodule ℚ (Coeff h)) (hdim : h ≤ Module.finrank ℚ V) :
    h-p.val ≤ Module.finrank ℚ (V ⊓ residueSubspace P (constructed P) p h) := by
  have hbound := intersection_dim_lower P p h V
  omega

def realMatrix {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  fun i j => (A i j : ℝ)

def castVector {n : Type*} (v : n → ℚ) : n → ℝ :=
  fun j => (v j : ℝ)

theorem cast_kernel_iff {m n : Type*} [Fintype n]
    (A : Matrix m n ℚ) (v : n → ℚ) :
    castVector v ∈ LinearMap.ker (realMatrix A).mulVecLin ↔
      v ∈ LinearMap.ker A.mulVecLin := by
  constructor
  · intro h
    rw [LinearMap.mem_ker] at h ⊢
    funext i
    have hi := congrFun h i
    change (∑ j : n, (A i j : ℝ) * (v j : ℝ)) = 0 at hi
    change (∑ j : n, A i j * v j) = 0
    have hc : ((∑ j : n, A i j * v j : ℚ) : ℝ) = 0 := by
      push_cast
      exact hi
    exact_mod_cast hc
  · intro h
    rw [LinearMap.mem_ker] at h ⊢
    funext i
    have hi := congrFun h i
    change (∑ j : n, A i j * v j) = 0 at hi
    change (∑ j : n, (A i j : ℝ) * (v j : ℝ)) = 0
    have hc := congrArg (fun q : ℚ => (q : ℝ)) hi
    push_cast at hc
    exact hc

/-- The full real kernel is precisely the real span of the rational
kernel. Expand every real coordinate in a Q-basis of R; only finitely
many basis coordinates occur because the input vector is finite. Each
coordinate vector then satisfies the original rational equations. -/
theorem realKernel_eq_span {m n : Type*} [Fintype n]
    (A : Matrix m n ℚ) :
    LinearMap.ker (realMatrix A).mulVecLin =
      Submodule.span ℝ
        (castVector '' (↑(LinearMap.ker A.mulVecLin) : Set (n → ℚ))) := by
  classical
  apply le_antisymm
  · intro x hx
    let B := Module.Free.chooseBasis ℚ ℝ
    let S : Finset (Module.Free.ChooseBasisIndex ℚ ℝ) :=
      (Finset.univ : Finset n).biUnion (fun j => (B.repr (x j)).support)
    let w : Module.Free.ChooseBasisIndex ℚ ℝ → n → ℚ :=
      fun k j => B.coord k (x j)
    have hker : ∀ k, w k ∈ LinearMap.ker A.mulVecLin := by
      intro k
      rw [LinearMap.mem_ker]
      funext i
      have hi := congrFun (LinearMap.mem_ker.mp hx) i
      change (∑ j : n, (A i j : ℝ) * x j) = 0 at hi
      have hsum : (∑ j : n, A i j • x j) = 0 := by
        calc
          (∑ j : n, A i j • x j) =
              ∑ j : n, (A i j : ℝ) * x j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
          _ = 0 := hi
      have hc := congrArg (fun z : ℝ => B.coord k z) hsum
      change (∑ j : n, A i j * w k j) = 0
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, w] using hc
    have hd : (∑ k ∈ S, B k • castVector (w k)) = x := by
      funext j
      rw [Finset.sum_apply]
      change (∑ k ∈ S, B k * (w k j : ℝ)) = x j
      have hb : (∑ k ∈ (B.repr (x j)).support, B.repr (x j) k • B k) =
          x j := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          B.linearCombination_repr (x j)
      calc
        (∑ k ∈ S, B k * (w k j : ℝ)) =
            ∑ k ∈ (B.repr (x j)).support, B k * (w k j : ℝ) := by
          symm
          apply Finset.sum_subset
          · intro k hk
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hk⟩
          · intro k _ hk
            have hz : B.repr (x j) k = 0 := by
              by_contra hn
              exact hk (Finsupp.mem_support_iff.mpr hn)
            simp [w, B.coord_apply, hz]
        _ = ∑ k ∈ (B.repr (x j)).support, B.repr (x j) k • B k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
          simp [w, B.coord_apply, mul_comm]
        _ = x j := hb
    rw [← hd]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨w k, hker k, rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨v, hv, rfl⟩
    exact (cast_kernel_iff A v).2 hv

end NumberTheory.FrontdoorSpecialisation1.WX01
