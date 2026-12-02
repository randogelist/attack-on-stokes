import AHVRDiagonalResolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The maximal multiplication operator on the Hilbert space of zero occurrences. -/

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

end AHVR
