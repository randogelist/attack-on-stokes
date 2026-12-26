import TheEndOfRH.GL2LitSymAnchor.Spine.Coding
import TheEndOfRH.GL2LitSymAnchor.Spine.Harmonic

/-! A finite divisor test for the native self-pair sum. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym.IdealCount

open GrandRHGL12.Arithmetic Filter
open scoped NumberField Classical Topology BigOperators nonZeroDivisors

universe u
variable {K : Type u} [Field K] [NumberField K]

private theorem column (S : Finset (PrimePlace K)) (X : ℝ) (J : Integral K)
    (hj : ∀ v ∈ S, ¬ v.asIdeal ∣ J.val) :
    (bag S (X / (Ideal.absNorm J.val : ℝ))).card ≤
      ((bag S X).filter fun I => J.val ∣ I.val).card := by
  have hm : J ∈ bag S (Ideal.absNorm J.val : ℝ) := (mem_bag _ _ _).mpr ⟨le_rfl, hj⟩
  refine Finset.card_le_card_of_injOn (fun I => J * I) ?_ ?_
  · intro I hi
    have hh := mul_mem hm hi
    rw [mul_div_cancel₀ _ (norm_positive J).ne'] at hh
    exact Finset.mem_filter.mpr ⟨hh, ⟨I.val, rfl⟩⟩
  · intro I _ I' _ he
    exact mul_left_cancel he

private theorem incidence (B T : Finset (Integral K)) :
    (∑ J ∈ B, ((T.filter fun I => J.val ∣ I.val).card : ℝ)) =
      ∑ I ∈ T, ((B.filter fun J => J.val ∣ I.val).card : ℝ) := by
  have h (U : Finset (Integral K)) (p : Integral K → Prop) [DecidablePred p] :
      ((U.filter p).card : ℝ) = ∑ I ∈ U, if p I then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h]
  exact Finset.sum_comm

/-- All good traces above the threshold force every finite family of
good ideal divisors to contribute simultaneously. -/
theorem finite_test (F : CuspEigen K) (S : Finset (PrimePlace K))
    (hS : F.bad ⊆ S) (hlarge : ∀ v, v ∉ S → 2 ≤ ‖eigenvalue F v‖)
    (B : Finset (Integral K)) (hb : ∀ J ∈ B, ∀ v ∈ S, ¬ v.asIdeal ∣ J.val)
    (X : ℕ) :
    (∑ J ∈ B, ((bag S ((X : ℝ) / (Ideal.absNorm J.val : ℝ))).card : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 X, eulerSeries F j := by
  let T := bag S (X : ℝ)
  calc
    _ ≤ ∑ J ∈ B, ((T.filter fun I => J.val ∣ I.val).card : ℝ) := by
      exact Finset.sum_le_sum fun J hJ => Nat.cast_le.mpr (column S X J (hb J hJ))
    _ = ∑ I ∈ T, ((B.filter fun J => J.val ∣ I.val).card : ℝ) := incidence B T
    _ ≤ ∑ I ∈ T, eulerWeight F (powers I) := by
      exact Finset.sum_le_sum fun I hI =>
        divisor_weight F S hlarge I ((mem_bag S X I).mp hI).2 B
    _ ≤ _ := sum_weight_le F S hS X

/-- The arithmetic obstruction has a limit along every sufficiently large
cutoff. It is independent of every lift and every analytic self-pair premise. -/
theorem superlinear (F : CuspEigen K) (S : Finset (PrimePlace K))
    (hS : F.bad ⊆ S) (hlarge : ∀ v, v ∉ S → 2 ≤ ‖eigenvalue F v‖) :
    Tendsto (fun X : ℕ => (∑ j ∈ Finset.Icc 1 X, eulerSeries F j) / (X : ℝ))
      atTop atTop := by
  obtain ⟨c, hc, hd⟩ := density S
  refine tendsto_atTop.2 ?_
  intro A
  obtain ⟨B, hb, hB⟩ := reciprocal_unbounded S (A / c)
  have hlim : Tendsto (fun X : ℕ =>
      ∑ J ∈ B, ((bag S ((X : ℝ) / (Ideal.absNorm J.val : ℝ))).card : ℝ) / (X : ℝ))
      atTop (𝓝 (∑ J ∈ B, c / (Ideal.absNorm J.val : ℝ))) := by
    refine tendsto_finsetSum B ?_
    intro J _
    exact (scaled hd (norm_positive J)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
  have hA : A < ∑ J ∈ B, c / (Ideal.absNorm J.val : ℝ) := by
    have he := (div_lt_iff₀ hc).mp hB
    rw [Finset.sum_mul] at he
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using he
  filter_upwards [hlim.eventually (lt_mem_nhds hA)] with X hx
  rw [← Finset.sum_div] at hx
  exact hx.le.trans (div_le_div_of_nonneg_right (finite_test F S hS hlarge B hb X)
    (Nat.cast_nonneg X))

end R07GL2.LitSym.IdealCount
end
