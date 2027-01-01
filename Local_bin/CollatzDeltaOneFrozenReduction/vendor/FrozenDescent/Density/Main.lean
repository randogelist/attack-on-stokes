/- Adapted from Level.Descent.Density.Main by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Ordinary

/-! Natural density of starts reaching below a fixed 640-bit ceiling. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset Filter Topology
open scoped Classical

theorem lanes {F : ℕ → Prop} (hf : Stable F) {p : ℝ}
    (ht : Tendsto (average F) atTop (𝓝 p)) (u r : ℕ) (hr : r < u) :
    Tendsto (fun N : ℕ => ((#{i ∈ range N | F (u*i+r)}) : ℝ) / N) atTop (𝓝 p) := by
  refine (all_progressions hf ht hr).congr' (Eventually.of_forall fun n => ?_)
  have eq : progression F u r n = ((#{i ∈ range n | F (u*i+r)}) : ℝ) := by
    have h (i : ℕ) : lamp F (u*i+r) = if F (u*i+r) then (1:ℝ) else 0 := rfl
    simp only [progression,h,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact congrArg (fun x : ℝ => x / n) eq

end CollatzLocal.Descent

namespace CollatzLocal
open Descent Finset Filter Topology
open scoped Classical

/-- More than 99.71 percent of all starts eventually visit a positive integer below
2^640. The limiting proportion is the same on every fixed arithmetic progression. -/
theorem descent_640 :
    ∃ p : ℝ, 9971 / 10000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        0 < collatz^[t] (u*i+r) ∧ collatz^[t] (u*i+r) < 2 ^ 640}) : ℝ) / N)
        atTop (𝓝 p) := by
  obtain ⟨p,hp,ht⟩ := below_density
  exact ⟨p,by linarith,lanes stable_below ht⟩

end CollatzLocal
end
