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
  classical
  let b := (Pi.basisFun ℝ d).map A.toLinearEquiv
  let L := Submodule.span ℤ (Set.range b)
  let v : (d → ℤ) → EuclideanSpace ℝ d := fun n => A (fun i => (n i : ℝ))
  have hv : Function.Injective v := by
    intro n m h
    have he : (fun i => (n i : ℝ)) = (fun i => (m i : ℝ)) := A.injective h
    funext i
    exact_mod_cast congrFun he i
  have hL (n : d → ℤ) : v n ∈ L := by
    unfold L b
    rw [← ZSpan.map]
    refine ⟨fun i => (n i : ℝ), ?_, rfl⟩
    refine ((Pi.basisFun ℝ d).mem_span_iff_repr_mem ℤ _).mpr fun i => ⟨n i, ?_⟩
    simp
  let j : (d → ℤ) → L := fun n => ⟨v n, hL n⟩
  have hj : Function.Injective j := fun _ _ h => hv (congrArg Subtype.val h)
  have hr : -(Fintype.card d : ℝ) * x < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace]
    have hd : 0 < (Fintype.card d : ℝ) := by positivity
    nlinarith only [hd,hx]
  have hs : Summable (fun n : d → ℤ => ‖v n‖ ^ (-(Fintype.card d : ℝ) * x)) :=
    (ZLattice.summable_norm_rpow L _ hr).comp_injective hj
  exact hs.comp_injective (show Function.Injective (fun n : NZ d => n.val) from
    Subtype.val_injective)

def epsteinSum (A : LatticeFrame d) (x : ℝ) : ℝ :=
  ∑' n : NZ d, radius A n ^ (-(Fintype.card d : ℝ) * x)

end
end FrontierPrime.Expanded
