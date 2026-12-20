import FRONTIER_PRIME.Euler.GaussianPoisson

/-! The Epstein sum is absolutely convergent at every real sample used
for the Dedekind moment formula. -/
namespace FrontierPrime.Expanded
set_option autoImplicit false
noncomputable section

variable {d : Type} [Fintype d] [Nonempty d]

abbrev NZ (d : Type) := {n : d → ℤ // n ≠ 0}

def radius (A : LatticeFrame d) (n : NZ d) : ℝ :=
  ‖A (fun i => (n.val i : ℝ))‖

theorem radius_pos (A : LatticeFrame d) (n : NZ d) : 0 < radius A n := by
  refine norm_pos_iff.mpr (fun h => n.property ?_)
  have he := A.injective (h.trans (map_zero A).symm)
  funext i
  have hh : (n.val i : ℝ) = 0 := congrFun he i
  exact_mod_cast hh

theorem epstein_summable (A : LatticeFrame d) {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun n : NZ d => radius A n ^ (-(Fintype.card d : ℝ) * x)) := by
  have hr : -(Fintype.card d : ℝ) * x < -(Fintype.card d : ℝ) := by
    have hd : 0 < (Fintype.card d : ℝ) := by positivity
    nlinarith only [hd,hx]
  have hs := (integer_image_bounds A).2 _ hr
  exact hs.comp_injective (show Function.Injective (fun n : NZ d => n.val) from
    Subtype.val_injective)

def epsteinSum (A : LatticeFrame d) (x : ℝ) : ℝ :=
  ∑' n : NZ d, radius A n ^ (-(Fintype.card d : ℝ) * x)

end
end FrontierPrime.Expanded
