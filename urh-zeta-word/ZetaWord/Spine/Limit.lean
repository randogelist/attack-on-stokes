import ZetaWord.Spine.Round
import ZetaWord.Spine.Kernel

/-!
Limit of each original finite rational quadratic form. For a fixed nonzero
vector the signed descent budget is positive, so a sufficiently late
approximation suffices. No uniformity in the choice of vector is required.
-/
set_option autoImplicit false
noncomputable section
namespace URHConditional.ZetaWord

open Registry S01Core Filter
open scoped Topology

def exactSample (i : ℕ) : ℝ :=
  60 * (harmonic (6+i) : ℝ) + 1 / (5 + (i : ℝ)) -
    ∑' r : ℕ, ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i)

private theorem ideal_limit (i : ℕ)
    (hs : Summable (fun r : ℕ => ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i))) :
    Tendsto (fun n : ℕ => ideal zeta n i) atTop (𝓝 (exactSample i)) := by
  let f : ℕ → ℝ := fun r => ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i)
  have heq (n : ℕ) :
      ∑ r ∈ Finset.Icc 2 n, f r = ∑ r ∈ Finset.range (n+1), f r := by
    refine Finset.sum_subset ?_ ?_
    · intro r hr
      have := (Finset.mem_Icc.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro r hr hnot
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc] at hnot
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [f]
  have shift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hn.trans (Nat.le_succ n)
  have hf : Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 2 n, f r) atTop (𝓝 (∑' r, f r)) := by
    simp_rw [heq]
    exact hs.hasSum.tendsto_sum_nat.comp shift
  let c : ℝ := 60 * (harmonic (6+i) : ℝ) + 1 / (5 + (i : ℝ))
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa [ideal, zeta, exactSample, c, f] using hc.sub hf

theorem sample_limit (i : ℕ)
    (hs : Summable (fun r : ℕ => ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i))) :
    Tendsto (fun n : ℕ => (sample zeta.code n i : ℝ)) atTop (𝓝 (exactSample i)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => 1 / (n : ℝ)^3) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv.pow 3
  have hlo := (ideal_limit i hs).sub hsmall
  have hhi := (ideal_limit i hs).add hsmall
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop 2] with n hn
    linarith only [(abs_le.mp (sample_error_one zeta n i hn)).1]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    linarith only [(abs_le.mp (sample_error_one zeta n i hn)).2]

private theorem grid_limit
    (summ : ∀ i : ℕ, Summable (fun r : ℕ =>
      ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i))) (i j : ℕ) :
    Tendsto (fun n : ℕ => (grid zeta.code n i j : ℝ)) atTop
      (𝓝 ((exactSample i + exactSample j) / (11 + (i : ℝ) + (j : ℝ)))) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu := ((sample_limit i (summ i)).add (sample_limit j (summ j))).div_const
    (11 + (i : ℝ) + (j : ℝ))
  by_cases hij : i = j
  · simpa [grid, hij] using hu.add (hinv.pow 2)
  · simpa [grid, hij] using hu

private theorem form_limit
    (summ : ∀ i : ℕ, Summable (fun r : ℕ =>
      ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i))) (m : ℕ) (v : Fin m → ℚ) :
    Tendsto (fun n : ℕ => (block zeta.code n v : ℝ)) atTop
      (𝓝 (∑ i : Fin m, ∑ j : Fin m, (v i : ℝ) *
        ((exactSample i.val + exactSample j.val) /
          (11 + (i.val : ℝ) + (j.val : ℝ))) * (v j : ℝ))) := by
  unfold block
  push_cast
  refine tendsto_finsetSum (f := fun i : Fin m => fun n : ℕ =>
    ∑ j : Fin m, (v i : ℝ) * (grid zeta.code n i.val j.val : ℝ) * (v j : ℝ)) Finset.univ ?_
  intro i _
  refine tendsto_finsetSum (f := fun j : Fin m => fun n : ℕ =>
    (v i : ℝ) * (grid zeta.code n i.val j.val : ℝ) * (v j : ℝ)) Finset.univ ?_
  intro j _
  exact ((grid_limit summ i.val j.val).const_mul (v i : ℝ)).mul_const (v j : ℝ)

/-- A separate later size is allowed for each fixed rational direction. -/
theorem pass_of_gram
    (summ : ∀ i : ℕ, Summable (fun r : ℕ =>
      ArithmeticFunction.vonMangoldt r / (r : ℝ)^(6+i)))
    (gram : Positive (pick exactSample)) (m : ℕ) (hm : 2 ≤ m) :
    Pass zeta.code m := by
  refine (pass_iff_strict _ _).mpr ⟨by omega, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have he : 0 < ∑ j : Fin m, (v j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hm0 : 0 < m := by omega
  let a : ℚ := ((m : ℚ)⁻¹)^2 / 3 * ∑ j, (v j)^2
  have ha : 0 < a := by unfold a; positivity
  have hneg : -(a : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast ha)
  have hl := form_limit summ m v
  have good : ∀ᶠ n in atTop, -(a : ℝ) < (block zeta.code n v : ℝ) :=
    hl.eventually (lt_mem_nhds (lt_of_lt_of_le hneg (gram m (fun j => (v j : ℝ)))))
  obtain ⟨n, hn, hu⟩ := ((eventually_ge_atTop (2*m)).and good).exists
  have hu' : -a < block zeta.code n v := by
    change -(a : ℝ) < (block zeta.code n v : ℝ) at hu
    exact_mod_cast hu
  have hc := StageOne.controlled_row zeta StageOne.zeta_bound.1 StageOne.zeta_bound.2
  apply signed_descent zeta.code m n hm hn
    (stable_samples_twice hc m n hm (by change 1 ≤ m; omega) hn) v hv
  change 0 ≤ block zeta.code n v + a
  linarith only [hu']

end URHConditional.ZetaWord
end
