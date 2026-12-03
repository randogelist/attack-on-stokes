import AHVRDiagonal
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The maximal real multiplication operator on occurrence-indexed complex ℓ².
No boundedness of the eigenvalues or countability of the index is required. -/

noncomputable section
namespace AHVR

variable {ι : Type*}

private def coordinateMultiplication (γ : ι → ℝ) :
    OccurrenceSpace ι →ₗ[ℂ] PreLp (fun _ : ι => ℂ) where
  toFun x i := (γ i : ℂ) * x i
  map_add' x y := by
    funext i
    exact mul_add _ _ _
  map_smul' c x := by
    funext i
    change (γ i : ℂ) * (c * x i) = c * ((γ i : ℂ) * x i)
    ring

/-- The maximal multiplication domain consists of vectors whose weighted
coordinates are again square-summable. -/
def multiplicationDomain (γ : ι → ℝ) : Submodule ℂ (OccurrenceSpace ι) :=
  (lpSubmodule ℂ (fun _ : ι => ℂ) 2).comap (coordinateMultiplication γ)

theorem mem_multiplicationDomain (γ : ι → ℝ) (x : OccurrenceSpace ι) :
    x ∈ multiplicationDomain γ ↔ Memℓp (fun i => (γ i : ℂ) * x i) 2 := Iff.rfl

theorem mem_multiplicationDomain_of_coordinates (γ : ι → ℝ)
    (x w : OccurrenceSpace ι) (hw : ∀ i, w i = (γ i : ℂ) * x i) :
    x ∈ multiplicationDomain γ := by
  rw [mem_multiplicationDomain, ← funext hw]
  exact lp.memℓp (E := fun _ : ι => ℂ) (p := 2) w

def maximalMultiplication (γ : ι → ℝ) : OccurrenceSpace ι →ₗ.[ℂ] OccurrenceSpace ι where
  domain := multiplicationDomain γ
  toFun := {
    toFun := fun x => ⟨fun i => (γ i : ℂ) * x.val i, x.property⟩
    map_add' := fun x y => lp.ext <| funext fun i => mul_add _ _ _
    map_smul' := fun c x => by
      apply lp.ext
      funext i
      change (γ i : ℂ) * (c * x.val i) = c * ((γ i : ℂ) * x.val i)
      ring }

theorem maximalMultiplication_apply (γ : ι → ℝ) (x : (maximalMultiplication γ).domain)
    (i : ι) : maximalMultiplication γ x i = (γ i : ℂ) * x.val i := rfl

theorem single_mem_multiplicationDomain [DecidableEq ι] (γ : ι → ℝ) (i : ι) (z : ℂ) :
    lp.single 2 i z ∈ multiplicationDomain γ := by
  apply mem_multiplicationDomain_of_coordinates γ _ (lp.single 2 i ((γ i : ℂ) * z))
  intro j
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ h, mul_zero]

theorem maximalMultiplication_single [DecidableEq ι] (γ : ι → ℝ) (i : ι) (z : ℂ) :
    maximalMultiplication γ ⟨lp.single 2 i z, single_mem_multiplicationDomain γ i z⟩ =
      lp.single 2 i ((γ i : ℂ) * z) := by
  apply lp.ext
  funext j
  change (γ j : ℂ) * (lp.single 2 i z : OccurrenceSpace ι) j =
    (lp.single 2 i ((γ i : ℂ) * z) : OccurrenceSpace ι) j
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ h, mul_zero]

theorem maximalMultiplication_dense (γ : ι → ℝ) :
    Dense ((maximalMultiplication γ).domain : Set (OccurrenceSpace ι)) := by
  classical
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
  exact Filter.Eventually.of_forall fun s =>
    (multiplicationDomain γ).sum_mem fun i _ => single_mem_multiplicationDomain γ i (x i)

theorem maximalMultiplication_formalAdjoint (γ : ι → ℝ) :
    (maximalMultiplication γ).IsFormalAdjoint (maximalMultiplication γ) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [RCLike.inner_apply, maximalMultiplication_apply, mul_assoc, mul_comm, mul_left_comm]

/-- Testing the adjoint against each unit coordinate recovers all its
coordinates. In particular its domain is contained in the maximal domain. -/
theorem maximalMultiplication_adjoint_coordinate (γ : ι → ℝ)
    (y : (maximalMultiplication γ).adjoint.domain) (i : ι) :
    (maximalMultiplication γ).adjoint y i = (γ i : ℂ) * y.val i := by
  classical
  have h := (LinearPMap.adjoint_isFormalAdjoint (maximalMultiplication_dense γ)).symm
    ⟨lp.single 2 i 1, single_mem_multiplicationDomain γ i 1⟩ y
  change inner ℂ (maximalMultiplication γ
      ⟨lp.single 2 i 1, single_mem_multiplicationDomain γ i 1⟩) (y : OccurrenceSpace ι) =
    inner ℂ (lp.single 2 i 1) ((maximalMultiplication γ).adjoint y) at h
  rw [maximalMultiplication_single, lp.inner_single_left, lp.inner_single_left] at h
  simpa [RCLike.inner_apply, mul_comm] using h.symm

theorem maximalMultiplication_isSelfAdjoint (γ : ι → ℝ) :
    IsSelfAdjoint (maximalMultiplication γ) := by
  have hle : maximalMultiplication γ ≤ (maximalMultiplication γ).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint (maximalMultiplication_dense γ)
      (maximalMultiplication_formalAdjoint γ)
  have hdom : (maximalMultiplication γ).adjoint.domain ≤ (maximalMultiplication γ).domain := by
    intro y hy
    exact mem_multiplicationDomain_of_coordinates γ y ((maximalMultiplication γ).adjoint ⟨y, hy⟩)
      (maximalMultiplication_adjoint_coordinate γ ⟨y, hy⟩)
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

private theorem resolvent_scalar_cancel (g τ : ℝ) {a : ℝ} (ha : 0 < a) :
    ((g : ℂ) - ⟨τ, a⟩) * resolventEntry g τ a = 1 := by
  have he : (g : ℂ) - ⟨τ, a⟩ = ⟨g - τ, -a⟩ := by
    apply Complex.ext <;> simp
  have hn : (⟨g - τ, -a⟩ : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    change -a = 0 at hh
    linarith
  rw [he, resolventEntry, mul_inv_cancel₀ hn]

private theorem resolvent_coordinate_cancel (γ : ι → ℝ) (τ : ℝ) {a : ℝ} (ha : 0 < a)
    (x : OccurrenceSpace ι) (i : ι) :
    ((γ i : ℂ) - ⟨τ, a⟩) * diagonalResolvent γ τ ha x i = x i := by
  rw [diagonalResolvent_apply, ← mul_assoc, resolvent_scalar_cancel _ _ ha, one_mul]

theorem diagonalResolvent_mem_domain (γ : ι → ℝ) (τ : ℝ) {a : ℝ} (ha : 0 < a)
    (x : OccurrenceSpace ι) : diagonalResolvent γ τ ha x ∈ multiplicationDomain γ := by
  apply mem_multiplicationDomain_of_coordinates γ _
    (x + (⟨τ, a⟩ : ℂ) • diagonalResolvent γ τ ha x)
  intro i
  change x i + (⟨τ, a⟩ : ℂ) * diagonalResolvent γ τ ha x i =
    (γ i : ℂ) * diagonalResolvent γ τ ha x i
  linear_combination -(resolvent_coordinate_cancel γ τ ha x i)

theorem shiftedMultiplication_resolvent (γ : ι → ℝ) (τ : ℝ) {a : ℝ} (ha : 0 < a)
    (x : OccurrenceSpace ι) :
    maximalMultiplication γ ⟨diagonalResolvent γ τ ha x, diagonalResolvent_mem_domain γ τ ha x⟩ -
      (⟨τ, a⟩ : ℂ) • diagonalResolvent γ τ ha x = x := by
  apply lp.ext
  funext i
  change (γ i : ℂ) * _ - (⟨τ, a⟩ : ℂ) * _ = x i
  rw [← sub_mul]
  exact resolvent_coordinate_cancel γ τ ha x i

theorem resolvent_shiftedMultiplication (γ : ι → ℝ) (τ : ℝ) {a : ℝ} (ha : 0 < a)
    (x : (maximalMultiplication γ).domain) :
    diagonalResolvent γ τ ha
      (maximalMultiplication γ x - (⟨τ, a⟩ : ℂ) • (x : OccurrenceSpace ι)) = x.val := by
  apply lp.ext
  funext i
  rw [diagonalResolvent_apply]
  change resolventEntry (γ i) τ a * ((γ i : ℂ) * x.val i - (⟨τ, a⟩ : ℂ) * x.val i) = x.val i
  rw [← sub_mul, ← mul_assoc, mul_comm (resolventEntry (γ i) τ a),
    resolvent_scalar_cancel _ _ ha, one_mul]

end AHVR
