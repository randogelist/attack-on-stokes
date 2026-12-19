import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Max

/-!
# A common row from singular families of last blocks

The determinant obstruction ranges over mixed choices of kernels, including
several vectors from the same kernel. The coefficient on the last block is
chosen once, before solving the separate row-space problems.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a set of possible last blocks spans the whole coordinate space, some
square array of them has nonzero determinant. -/
theorem exists_nonsingular_rows (S : Set (ι → ℝ)) (h : Submodule.span ℝ S = ⊤) :
    ∃ V : ι → ι → ℝ, (∀ i, V i ∈ S) ∧ (Matrix.of V).det ≠ 0 := by
  by_contra hn
  have hd : (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ) = 0 := by
    apply (Module.Basis.ofSpan h.ge).ext_alternating
    intro σ _
    change (Matrix.of (fun i => (Module.Basis.ofSpan h.ge) (σ i))).det = 0
    by_contra hne
    exact hn ⟨fun i => (Module.Basis.ofSpan h.ge) (σ i),
      fun i => Module.Basis.ofSpan_subset h.ge ⟨σ i, rfl⟩, hne⟩
  have hzero : (1 : Matrix ι ι ℝ).det = 0 :=
    congrArg (fun D : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ => D (1 : Matrix ι ι ℝ)) hd
  rw [Matrix.det_one] at hzero
  exact one_ne_zero hzero

/-- Normalize an annihilator at a coordinate of maximum absolute value. -/
theorem normalized_annihilator (S : Set (ι → ℝ))
    (hs : ∀ V : ι → ι → ℝ, (∀ i, V i ∈ S) → (Matrix.of V).det = 0) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ S, f x = 0) ∧
      (∀ j, |f (Pi.single j 1)| ≤ 1) ∧ ∃ j, f (Pi.single j 1) = 1 := by
  have hp : Submodule.span ℝ S < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    obtain ⟨V, hV, hne⟩ := exists_nonsingular_rows S h
    exact hne (hs V hV)
  obtain ⟨f, hf, hk⟩ := (Submodule.span ℝ S).exists_le_ker_of_lt_top hp
  have hne : ∃ j : ι, f (Pi.single j 1) ≠ 0 := by
    by_contra h
    apply hf
    apply (Pi.basisFun ℝ ι).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.zero_apply]
    by_contra h'
    exact h ⟨j, h'⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : ι => |f (Pi.single j 1)|) ⟨i, Finset.mem_univ _⟩
  have hkpos : 0 < |f (Pi.single k 1)| :=
    (abs_pos.mpr hi).trans_le (hmax i (Finset.mem_univ i))
  refine ⟨(f (Pi.single k 1))⁻¹ • f, ?_, ?_, k, ?_⟩
  · intro x hx
    have hz : f x = 0 := LinearMap.mem_ker.mp (hk (Submodule.subset_span hx))
    rw [LinearMap.smul_apply, hz, smul_zero]
  · intro j
    rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_le_one₀ hkpos]
    exact hmax j (Finset.mem_univ j)
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ (abs_pos.mp hkpos)]

variable {τ κ : Type*} {ν : τ → Type*} [∀ n, Fintype (ν n)]

/-- A kernel vector contributes just its block at the designated frequency. -/
def kernelEnds (A : ∀ n : τ, Matrix κ (ν n × ι) ℝ) (top : ∀ n, ν n) :
    Set (ι → ℝ) :=
  {v | ∃ n : τ, ∃ q : ν n × ι → ℝ,
    (A n).mulVec q = 0 ∧ (fun j => q (top n, j)) = v}

/-- A singularity obstruction gives one normalized row for every frequency
cutoff. The coefficients expressing that row may depend on the cutoff. -/
theorem common_offset_rows [Fintype κ] [∀ n, DecidableEq (ν n)]
    (A : ∀ n : τ, Matrix κ (ν n × ι) ℝ) (top : ∀ n, ν n)
    (hs : ∀ V : ι → ι → ℝ, (∀ i, V i ∈ kernelEnds A top) → (Matrix.of V).det = 0) :
    ∃ w : ι → ℝ, (∀ j, |w j| ≤ 1) ∧ (∃ j, w j = 1) ∧
      ∀ n, ∃ z : κ → ℝ, ∀ (l : ν n) (j : ι),
        (∑ i, z i * A n i (l, j)) = if l = top n then w j else 0 := by
  obtain ⟨f, hf, hmax, hunit⟩ := normalized_annihilator _ hs
  refine ⟨fun j => f (Pi.single j 1), hmax, hunit, ?_⟩
  intro n
  let L : κ → (ν n × ι → ℝ) →ₗ[ℝ] ℝ :=
    fun i => (LinearMap.proj (φ := fun _ : κ => ℝ) i).comp (A n).mulVecLin
  let last : (ν n × ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi (fun j => LinearMap.proj (φ := fun _ : ν n × ι => ℝ) (top n, j))
  have hk : (⨅ i, LinearMap.ker (L i)) ≤ LinearMap.ker (f.comp last) := by
    intro q hq
    apply LinearMap.mem_ker.mpr
    apply hf
    refine ⟨n, q, ?_, rfl⟩
    funext i
    have hi : q ∈ LinearMap.ker (L i) := (iInf_le (fun j => LinearMap.ker (L j)) i) hq
    exact LinearMap.mem_ker.mp hi
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨z, ?_⟩
  intro l j
  have he := LinearMap.congr_fun hz (Pi.single (l, j) 1)
  have heval (i : κ) : L i (Pi.single (l, j) 1) = A n i (l, j) := by
    change (A n).mulVec (Pi.single (l, j) 1) i = _
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have hend : last (Pi.single (l, j) 1) =
      if l = top n then Pi.single j 1 else 0 := by
    funext k
    change (Pi.single (l, j) 1 : ν n × ι → ℝ) (top n, k) = _
    by_cases h : l = top n
    · subst l
      simp [Pi.single_apply]
    · simp [Pi.single_apply, h, Ne.symm h]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    heval, LinearMap.comp_apply, hend] at he
  rw [he]
  split <;> simp

end Secondgen.Admission.OZDIAsym.DensityOne

end
