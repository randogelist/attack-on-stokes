import TheEndOfRH.GL2LitSymAnchor.Spine.Divisors

/-!
The dyadic contrast at zero controls the ordinary sum of nonnegative
self-pair coefficients. Only the value at t = 0 is used. At the doubled
cutoff every term up to X retains at least the fixed weight (1/2)^p.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField Classical BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {F : CuspEigen K}

/-- A finite unsmoothing inequality for any nonnegative sequence. -/
theorem sum_le_doubled_riesz (p : ℕ) {b : ℕ → ℝ}
    (hb : ∀ j : ℕ, 1 ≤ j → 0 ≤ b j) {X : ℕ} (hX : 1 ≤ X) :
    (∑ j ∈ Finset.Icc 1 X, b j) * (1/2 : ℝ)^p ≤ riesz p (2*X) b 0 := by
  have hY : (0 : ℝ) < ((2*X : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2*X by omega)
  have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 (2*X) := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨h₁, by omega⟩
  unfold riesz
  simp only [Real.rpow_zero, mul_one]
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 X, b j * (1 - (j : ℝ) / ((2*X : ℕ) : ℝ))^p := by
      refine Finset.sum_le_sum ?_
      intro j hj
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
      have hh : (2 : ℝ) * (j : ℝ) ≤ ((2*X : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 h₂
      have hr : (j : ℝ) / ((2*X : ℕ) : ℝ) ≤ 1/2 :=
        (div_le_iff₀ hY).mpr (by linarith only [hh])
      apply mul_le_mul_of_nonneg_left _ (hb j h₁)
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [hr]) p
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro j hj _
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
      have hr : (j : ℝ) / ((2*X : ℕ) : ℝ) ≤ 1 := by
        apply (div_le_iff₀ hY).mpr
        rw [one_mul]
        exact_mod_cast h₂
      exact mul_nonneg (hb j h₁) (pow_nonneg (sub_nonneg.mpr hr) p)

/-- A one-sided bound on the actual finite contrast, at zero only. -/
def OriginLower (F : CuspEigen K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, -B ≤ stage F n 0

def dyadicValue (F : CuspEigen K) (n : ℕ) : ℝ :=
  riesz (smoothing K) (2^n) (eulerSeries F) 0

private theorem truncate_origin (F : CuspEigen K) (n Y : ℕ) (hY : Y ≤ cutoff n) :
    riesz (smoothing K) Y (coeff F n) 0 = riesz (smoothing K) Y (eulerSeries F) 0 := by
  unfold riesz
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
  rw [coeff_eq_eulerSeries F n j hl (hu.trans hY)]

theorem stage_origin (F : CuspEigen K) (n : ℕ) :
    stage F n 0 = 2 * dyadicValue F n - dyadicValue F (n+1) := by
  have hcut : (2 : ℕ)^n ≤ cutoff n :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ n)
  unfold stage contrast dyadicValue
  rw [add_zero, Real.rpow_one, truncate_origin F n _ hcut, truncate_origin F n _ le_rfl] <;> rfl

theorem Expansions.originLower {V : ℝ → ℝ} (h : Expansions F V) : OriginLower F := by
  obtain ⟨C, ρ, hC, hρ, hr, hrows⟩ := h
  refine ⟨|V 0| + C, add_nonneg (abs_nonneg _) hC, ?_⟩
  filter_upwards [hrows] with n hn
  obtain ⟨b, e₁, e₂, h₁, h₂, he⟩ := hn 0 (by constructor <;> norm_num)
  have he' := (abs_sub ((2 : ℝ)^(1+(0 : ℝ)) * e₁) e₂).trans he
  have hu : C * ρ^n ≤ C :=
    mul_le_of_le_one_right hC (pow_le_one₀ hρ (by linarith only [hr]))
  unfold stage
  rw [cancel_main (smoothing K) n (coeff F n) 0 b (V 0) e₁ e₂ h₁ h₂]
  rw [add_zero, Real.rpow_one] at he' ⊢
  linarith only [(abs_le.mp (he'.trans hu)).1, neg_le_abs (V 0)]

/-- The nonpositive drift after dividing by 2^n gives an upper bound
even if the unknown main terms of consecutive expansions were unrelated. -/
theorem OriginLower.dyadic_bound (h : OriginLower F) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, dyadicValue F n ≤ A * (2 : ℝ)^n := by
  obtain ⟨B, hB, he⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let A := (dyadicValue F N + B) / (2 : ℝ)^N
  have hall (n : ℕ) (hn : N ≤ n) : dyadicValue F n + B ≤ A * (2 : ℝ)^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      unfold A
      rw [div_mul_cancel₀ _ (by positivity)]
    | succ n hn ih =>
      have hs := hN n hn
      rw [stage_origin] at hs
      rw [pow_succ]
      linarith only [hs, ih]
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (le_add_of_nonneg_right hB).trans (hall n hn)

/-- No degree-one condition is needed for the unitarity argument. -/
theorem OriginLower.small_prime (h : OriginLower F) (E : Finset (PrimePlace K)) :
    ∃ v, v ∉ F.bad ∧ v ∉ E ∧ ‖eigenvalue F v‖ < 2 := by
  by_contra hn
  have hlarge : ∀ v, v ∉ F.bad ∪ E → 2 ≤ ‖eigenvalue F v‖ := by
    intro v hv
    exact le_of_not_gt fun hlt => hn ⟨v, fun hbad => hv (Finset.mem_union.mpr (Or.inl hbad)),
      fun hE => hv (Finset.mem_union.mpr (Or.inr hE)), hlt⟩
  have hsuper := IdealCount.superlinear F (F.bad ∪ E) Finset.subset_union_left hlarge
  obtain ⟨A, hA⟩ := h.dyadic_bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  let d := (1/2 : ℝ)^(smoothing K)
  have hd : 0 < d := by unfold d; positivity
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨n, hn', hbig⟩ := ((eventually_ge_atTop N).and
    ((hsuper.comp hpow).eventually_gt_atTop (2*A/d))).exists
  let X : ℕ := 2^n
  have hX : 1 ≤ X := by unfold X; exact Nat.pow_pos (by decide)
  change 2*A/d < (∑ j ∈ Finset.Icc 1 X, eulerSeries F j) / (X : ℝ) at hbig
  have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hb := (div_lt_div_iff₀ hd hpos).mp hbig
  have hl := sum_le_doubled_riesz (smoothing K) (b := eulerSeries F)
    (fun j _ => eulerSeries_nonneg F j) hX
  have heq : 2*X = (2 : ℕ)^(n+1) := by unfold X; rw [pow_succ, mul_comm]
  rw [heq] at hl
  have hu : dyadicValue F (n+1) ≤ 2*A*(X : ℝ) := by
    refine (hN (n+1) (by omega)).trans ?_
    unfold X
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)
  exact hb.not_ge (hl.trans hu)

end R07GL2.LitSym
end
