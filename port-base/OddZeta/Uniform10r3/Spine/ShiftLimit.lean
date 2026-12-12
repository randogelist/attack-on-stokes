import OddZeta.Uniform10r3.Spine.Agreement

/-! A telescoping derivative has a limit given by its lower endpoint. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

theorem partialTest_shift (r t : ℕ) (F T : ℝ → ℝ) (ht : SmoothTail r t T)
    (he : ∀ x : ℝ, (M t : ℝ) < x → F x = T (x+1) - T x)
    (hd : Tendsto (fun j => iteratedDeriv (r-1) T (endpoint t j)) atTop (𝓝 0)) :
    Tendsto (partialTest r t F) atTop
      (𝓝 (-iteratedDeriv (r-1) T ((M t:ℝ)+1))) := by
  have hh (j : ℕ) : iteratedDeriv (r-1) F (endpoint t j) =
      iteratedDeriv (r-1) T (endpoint t (j+1)) - iteratedDeriv (r-1) T (endpoint t j) := by
    have hx := endpoint_gt t j
    have hloc : F =ᶠ[𝓝 (endpoint t j)] (fun x => T (x+1) - T x) :=
      (eventually_gt_nhds hx).mono fun x hx => he x hx
    have hu : ContDiffAt ℝ (↑(r-1:ℕ)) (fun x => T (x+1)) (endpoint t j) :=
      ContDiffAt.fun_comp (g := T) (f := fun y : ℝ => y+1) (endpoint t j)
        (ht (endpoint t j + 1) (by linarith only [hx])) (by fun_prop)
    have hend : endpoint t (j+1) = endpoint t j + 1 := by unfold endpoint; push_cast; ring
    rw [hloc.iteratedDeriv_eq (r-1), iteratedDeriv_fun_sub hu (ht _ hx),
      iteratedDeriv_comp_add_const, hend]
  have hsum (N : ℕ) : partialTest r t F N =
      iteratedDeriv (r-1) T (endpoint t N) - iteratedDeriv (r-1) T ((M t:ℝ)+1) := by
    induction N with
    | zero => simp [partialTest, endpoint]
    | succ N ih =>
      unfold partialTest at ih ⊢
      rw [Finset.sum_range_succ, ih, hh]
      abel
  have hlim := hd.sub_const (iteratedDeriv (r-1) T ((M t:ℝ)+1))
  rw [zero_sub] at hlim
  exact hlim.congr' (Eventually.of_forall fun j => (hsum j).symm)

end UniformOddZeta
