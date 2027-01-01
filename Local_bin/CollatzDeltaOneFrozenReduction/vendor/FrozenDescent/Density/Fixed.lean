/- Adapted from Level.Descent.Density.Fixed by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Mean
public import FrozenDescent.Density.Period
public import FrozenDescent.Density.Window

/-! A fixed trit precision in the signed sum. -/

@[expose] public section
namespace CollatzLocal.Descent
open Filter Topology Finset CollatzPosDens
open scoped Classical
variable {F P : ℕ → Prop} {k : ℕ}

noncomputable def sliceWeight (P : ℕ → Prop) (k x : ℕ) : ℝ :=
  if P x then rho k x else 0

theorem slice_period (h : ∀ x, P (3 ^ k + x) ↔ ¬ P x) :
    PeriodMean (sliceWeight P k) (3^k + 3^k) (1/2) := by
  have hr (x : ℕ) : rho k (3 ^ k + x) = rho k x := by
    simp only [rho, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, three_pow_self_residueGroup,
      zero_add]
  refine ⟨by positivity, fun x => ?_, ?_⟩
  · rw [Nat.add_assoc]
    simp only [sliceWeight,h,not_not,hr]
  · rw [sum_range_add,← sum_add_distrib]
    have he (x : ℕ) : sliceWeight P k x + sliceWeight P k (3^k + x) = rho k x := by
      simp only [sliceWeight,h,hr]
      by_cases hx : P x <;> simp [hx]
    simp_rw [he]
    unfold rho
    rw [period_range k (refDensity k) (dvd_refl _), residueAvg_refDensity, Nat.cast_add]
    ring

theorem slice_limit [DecidablePred P] (hf : Stable F) (h : ∀ x, P (3 ^ k + x) ↔ ¬ P x) {u v : ℕ}
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 6) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ (Ico (u*n) (v*n)).filter P, ticket F k i) -
      average F n / 2 * (Real.log v - Real.log u)) atTop (𝓝 0) := by
  refine (interval_limit hf (slice_period h) hu huv hv).congr' (Eventually.of_forall fun n => ?_)
  simp only [sum_filter, sub_left_inj]

  apply sum_congr rfl
  intro x _
  by_cases h1 : P x <;> by_cases h2 : F x <;> simp [lamp,sliceWeight,ticket,h1,h2]

noncomputable def kappa : ℝ := Real.log 2 - Real.log 3 / 2

theorem kappa_lower : 0.1438 < kappa := by
  unfold kappa
  linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]

theorem fixed_precision (hf : Stable F) (k : ℕ) :
    Tendsto (fun n => net F n k - kappa * average F n) atTop (𝓝 0) := by
  have hodd : (3:ℕ)^k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have he := slice_limit (P := fun x => ¬Odd x) (k := k) hf
    (by intro x; simp only [Nat.odd_iff]; omega) (by decide : 1 ≤ (3:ℕ))
    (by decide : 3 ≤ (6:ℕ)) le_rfl
  have ho := slice_limit (P := Odd) (k := k) hf
    (by intro x; simp only [Nat.odd_iff]; omega) (by decide : 1 ≤ (2:ℕ))
    (by decide : 2 ≤ (3:ℕ)) (by decide)
  have h := he.sub ho
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold net partE partO kappa
  push_cast
  rw [show (6:ℝ) = 3*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

end CollatzLocal.Descent
end
