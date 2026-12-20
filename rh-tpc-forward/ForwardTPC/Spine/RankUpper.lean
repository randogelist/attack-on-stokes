import ForwardTPC.Spine.UpperRiesz
import ForwardTPC.Spine.Energy

/-! The two Riesz sums differ only by vanishing terms at 0 and 1. -/

set_option autoImplicit false
open Filter
namespace AttackOnTPC.RHTPC

theorem integratedPsi_eq_primeSum (n : ℕ) : integratedPsi n = RHRed.primeSum n := by
  unfold integratedPsi RHRed.primeSum
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp hj).2⟩
  · intro j hj hj'
    have h := (Finset.mem_Icc.mp hj).2
    have hh : ¬2 ≤ j := fun hj2 => hj' (Finset.mem_Icc.mpr ⟨hj2,h⟩)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp

theorem upperIntegratedPsi_of_rh (hrh : _root_.RiemannHypothesis) : UpperIntegratedPsi := by
  obtain ⟨K,hK,hs⟩ := RHRed.primeSum_upper_of_rh hrh
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  rw [integratedPsi_eq_primeSum]
  exact hs n hn

theorem subquartic_of_rh (hrh : _root_.RiemannHypothesis) : SubquarticEnergy :=
  subquartic_of_upper (upperIntegratedPsi_of_rh hrh)

end AttackOnTPC.RHTPC
