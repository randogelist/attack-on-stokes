import RieszRoute

set_option maxHeartbeats 6000000

noncomputable section
namespace PNTPolar

open Filter MeasureTheory GRHReorg.SignedLandau
open scoped Topology BigOperators

private lemma growthClassPsi_mono (M : ℕ) : Monotone (classPsi M) := by
  intro x y h
  unfold classPsi
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor h))
  intro n _ _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem classPsi_nonneg (M : ℕ) (x : ℝ) : 0 ≤ classPsi M x := by
  unfold classPsi
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem classPsi_le_psi (M : ℕ) (x : ℝ) : classPsi M x ≤ Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  unfold classPsi
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (by omega) le_rfl)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private lemma measurable_moving_integral {F a b : ℝ → ℝ}
    (hf : Measurable F) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun v => ∫ t in Set.Ioc (a v) (b v), F t := by
  classical
  let S : Set (ℝ × ℝ) := {p | a p.1 < p.2 ∧ p.2 ≤ b p.1}
  have hs : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hprod : StronglyMeasurable (S.indicator (fun p : ℝ × ℝ => F p.2)) :=
    ((hf.comp measurable_snd).indicator hs).stronglyMeasurable
  have hmeas := (hprod.integral_prod_right' (ν := volume)).measurable
  have heq (v : ℝ) :
      (∫ t : ℝ, S.indicator (fun p : ℝ × ℝ => F p.2) (v,t)) =
      ∫ t in Set.Ioc (a v) (b v), F t := by
    change (∫ t : ℝ, (Set.Ioc (a v) (b v)).indicator F t) = _
    rw [MeasureTheory.integral_indicator measurableSet_Ioc]
  exact (show (fun v => ∫ t : ℝ, S.indicator (fun p : ℝ × ℝ => F p.2) (v,t)) =
    (fun v => ∫ t in Set.Ioc (a v) (b v), F t) from funext heq) ▸ hmeas

theorem signed_measurable (M : ℕ) (σ : ℝ) :
    Measurable (fun v ↦ Real.exp (-v) * primitive M σ v) := by
  let F := fun t : ℝ => (t / (Nat.totient M : ℝ) - classPsi M t) * t ^ (-1 - σ)
  have hf : Measurable F :=
    ((measurable_id.div_const _).sub (growthClassPsi_mono M).measurable).mul
      (measurable_id.pow_const _)
  have h1 : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
  have h := (measurable_moving_integral hf h1 Real.continuous_exp.measurable).sub
    (measurable_moving_integral hf Real.continuous_exp.measurable h1)
  exact (Real.continuous_exp.comp continuous_neg).measurable.mul h

theorem signed_growth (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, ∀ v ≥ 0, |Real.exp (-v) * primitive M σ v| ≤ C * Real.exp v := by
  let K : ℝ := Real.log 4 + 5
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hphi : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by
    have hn : 1 ≤ Nat.totient M := Nat.totient_pos.mpr (NeZero.pos M)
    exact_mod_cast hn
  refine ⟨K, ?_⟩
  intro v hv
  have hv1 : 1 ≤ Real.exp v := Real.one_le_exp hv
  have hpoint (t : ℝ) (ht : 1 ≤ t) :
      ‖(t / (Nat.totient M : ℝ) - classPsi M t) * t ^ (-1 - σ)‖ ≤ K := by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hsum := (classPsi_le_psi M t).trans (Chebyshev.psi_le_const_mul_self ht0)
    have hd : |t / (Nat.totient M : ℝ) - classPsi M t| ≤ K * t := by
      rw [abs_le]
      constructor
      · have hd0 : 0 ≤ t / (Nat.totient M : ℝ) := by positivity
        dsimp [K]
        nlinarith
      · have hfirst := div_le_self ht0 hphi
        have hl : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
        have hc : 1 ≤ K := by dsimp [K]; linarith
        linarith [classPsi_nonneg M t, mul_le_mul_of_nonneg_right hc ht0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    calc
      _ ≤ (K * t) * t ^ (-1 - σ) :=
        mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg ht0 _)
      _ = K * t ^ (-σ) := by
        rw [mul_assoc, mul_comm t (t ^ (-1 - σ)),
          ← Real.rpow_add_one (zero_lt_one.trans_le ht).ne', show -1 - σ + 1 = -σ by ring]
      _ ≤ K := mul_le_of_le_one_right hK
        (Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hσ))
  have hint : |primitive M σ v| ≤ K * (Real.exp v - 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 1) (b := Real.exp v) (C := K)
      (f := fun t : ℝ => (t / (Nat.totient M : ℝ) - classPsi M t) * t ^ (-1 - σ))
      (fun t ht => by
        rw [Set.uIoc_of_le hv1] at ht
        exact hpoint t ht.1.le)
    simpa only [primitive, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv1)] using h
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ 1 * |primitive M σ v| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ ≤ K * (Real.exp v - 1) := by simpa using hint
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK

end PNTPolar
end

#print axioms PNTPolar.signed_measurable
#print axioms PNTPolar.signed_growth
