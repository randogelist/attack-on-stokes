import Spine.SeriesEnergy
import Spine.CosineBound

/-! A connected interval uses only its own sector energy, at the exact
length fraction. The constant term imposes zero mean on that interval. -/

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem halfCost_nonneg (v : ℕ → ℝ) (N : ℕ) : 0 ≤ halfCost v N :=
  mul_nonneg (half_pos Real.pi_pos).le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

noncomputable def intervalShift (v : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  halfAverage (fun x => halfSeries v N (a + (b-a)/Real.pi * x))

theorem halfSeries_interval (v : ℕ → ℝ) (N : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    (∫ x in a..b, (halfSeries v N x - intervalShift v N a b) ^ 2) ≤
      (b-a)/Real.pi * halfCost v N := by
  let l := (b-a)/Real.pi
  let f (x : ℝ) := halfSeries v N (a + l * x)
  let d := intervalShift v N a b
  let p := seriesPoly v N (-d)
  let w : ℝ → ℝ := fun _ => 1
  have hw : HalfWeight w 1 :=
    ⟨intervalIntegrable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩, by simp [w]⟩
  have ht : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hf : Continuous f :=
    (continuous_halfSeries v N).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * trigEval p (a + l * x)) = 0 := by
    simp only [w, p, seriesPoly_eval, one_mul]
    change (∫ x in (0 : ℝ)..Real.pi, -d + f x) = 0
    rw [intervalIntegral.integral_add (f := fun _ => -d) (g := f)
      intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg,
      show Real.pi * d = _ from halfAverage_mul f, neg_add_cancel]
  have hi := halfTrace_bound ht hw (halfEstimate_full hw) p hab hz
  have hsub : (∫ x in a..b, angularEnergy p x) ≤ halfCost v N := by
    refine le_trans (intervalIntegral.integral_mono_interval ha hab.le hb
      (f := angularEnergy p) (Filter.Eventually.of_forall (angularEnergy_nonneg p))
      ((continuous_angularEnergy p).intervalIntegrable _ _)) ?_
    exact (seriesPoly_half v N (-d)).le
  rw [oddCosRecip_one, one_mul] at hi
  have hh := hi.trans hsub
  simp only [halfMass, w, one_mul, p, seriesPoly_eval, neg_add_eq_sub] at hh
  have he : a + l * Real.pi = b := by
    rw [show l * Real.pi = b-a from div_mul_cancel₀ _ Real.pi_pos.ne']
    ring
  have h := half_angular_substitution (fun x => (halfSeries v N x - d)^2) a l
  rw [he] at h
  exact h.symm.le.trans (mul_le_mul_of_nonneg_left hh
    (div_pos (sub_pos.mpr hab) Real.pi_pos).le)

end SteklovOdd
