import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! A one-parameter family of real sequences loses infinite rational rank
at most once when the fixed perturbation is pointwise rationally proportional
to the varying direction away from a single prescribed site. -/

noncomputable section

namespace Secondgen.Admission.Anchored

def InfiniteRank (x : ℕ → ℝ) : Prop :=
  ¬ FiniteDimensional ℚ (Submodule.span ℚ (Set.range x))

private abbrev rankSpace (x : ℕ → ℝ) := Submodule.span ℚ (Set.range x)

private theorem mem_rankSpace (x : ℕ → ℝ) (j : ℕ) : x j ∈ rankSpace x :=
  Submodule.subset_span ⟨j, rfl⟩

private theorem finite_difference {x y : ℕ → ℝ}
    (hx : FiniteDimensional ℚ (rankSpace x)) (hy : FiniteDimensional ℚ (rankSpace y)) :
    FiniteDimensional ℚ (rankSpace (fun j => x j - y j)) := by
  let _ : FiniteDimensional ℚ (rankSpace x) := hx
  let _ : FiniteDimensional ℚ (rankSpace y) := hy
  apply Submodule.finiteDimensional_of_le (S₂ := rankSpace x ⊔ rankSpace y)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact (rankSpace x ⊔ rankSpace y).sub_mem
    (Submodule.mem_sup_left (mem_rankSpace x j)) (Submodule.mem_sup_right (mem_rankSpace y j))

/-- Although the scalar may be irrational, multiplication by it is ℚ-linear. -/
private theorem finite_scale (a : ℝ) {x : ℕ → ℝ} (hx : FiniteDimensional ℚ (rankSpace x)) :
    FiniteDimensional ℚ (rankSpace (fun j => a * x j)) := by
  let _ : FiniteDimensional ℚ (rankSpace x) := hx
  apply Submodule.finiteDimensional_of_le (S₂ := (rankSpace x).map (LinearMap.mulLeft ℚ a))
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_map.mpr ⟨x j, mem_rankSpace x j, rfl⟩

private theorem finite_except_one {w v : ℕ → ℝ} (k : ℕ)
    (h : ∀ j, j ≠ k → ∃ q : ℚ, w j = (q : ℝ) * v j)
    (hv : FiniteDimensional ℚ (rankSpace v)) :
    FiniteDimensional ℚ (rankSpace w) := by
  let _ : FiniteDimensional ℚ (rankSpace v) := hv
  apply Submodule.finiteDimensional_of_le
    (S₂ := rankSpace v ⊔ Submodule.span ℚ ({w k} : Set ℝ))
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = k
  · subst j
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  · obtain ⟨q, hq⟩ := h j hj
    apply Submodule.mem_sup_left
    rw [hq]
    simpa only [Rat.smul_def] using (rankSpace v).smul_mem q (mem_rankSpace v j)

/-- Two exceptional parameters would recover v by subtraction and scaling.
The exceptional coordinate of w adds at most one dimension. -/
theorem rank_stability_subsingleton {x w v : ℕ → ℝ} (hx : InfiniteRank x) (k : ℕ)
    (h : ∀ j, j ≠ k → ∃ q : ℚ, w j = (q : ℝ) * v j) (c : ℝ) :
    {t : ℝ | ¬ InfiniteRank (fun j => x j + c * w j + t * v j)}.Subsingleton := by
  let F : ℝ → ℕ → ℝ := fun t j => x j + c * w j + t * v j
  intro t ht u hu
  by_contra htu
  have ht' : FiniteDimensional ℚ (rankSpace (F t)) := not_not.mp ht
  have hu' : FiniteDimensional ℚ (rankSpace (F u)) := not_not.mp hu
  have hv := finite_scale (t - u)⁻¹ (finite_difference ht' hu')
  have hd : (fun j => (t - u)⁻¹ * (F t j - F u j)) = v := by
    funext j
    have he : F t j - F u j = (t - u) * v j := by
      unfold F
      ring
    rw [he, inv_mul_cancel_left₀ (sub_ne_zero.mpr htu)]
  rw [hd] at hv
  have hw := finite_except_one k h hv
  have hback := finite_difference (finite_difference ht' (finite_scale t hv)) (finite_scale c hw)
  have he : (fun j => F t j - t * v j - c * w j) = x := by
    funext j
    unfold F
    ring
  rw [he] at hback
  exact hx hback

theorem rank_stability {x w v : ℕ → ℝ} (hx : InfiniteRank x) (k : ℕ)
    (h : ∀ j, j ≠ k → ∃ q : ℚ, w j = (q : ℝ) * v j) (c : ℝ) :
    Set.Countable {t : ℝ | ¬ InfiniteRank (fun j => x j + c * w j + t * v j)} :=
  (rank_stability_subsingleton hx k h c).countable

end Secondgen.Admission.Anchored

end
