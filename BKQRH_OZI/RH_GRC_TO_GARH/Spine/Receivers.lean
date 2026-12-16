import Mathlib
namespace RH_GRC_TO_GARH

def wedge (Z : ℂ → ℂ) (m : ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    |s.im| < m * |s.re - 1 / 2| → Z s ≠ 0

theorem wedge_unbounded_iff (Z : ℂ → ℂ) :
    (∀ M : ℝ, ∃ m : ℝ, M < m ∧ wedge Z m) ↔
    (∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) := by
  constructor
  · intro h s hl hu hz
    by_contra hn
    have hp : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨m, hm, hw⟩ := h (|s.im| / |s.re - 1 / 2|)
    exact hw s hl hu ((div_lt_iff₀ hp).mp hm) hz
  · intro h M
    refine ⟨M + 1, by linarith, ?_⟩
    intro s hl hu hw hz
    rw [h s hl hu hz, sub_self, abs_zero, mul_zero] at hw
    exact (not_lt_of_ge (abs_nonneg _)) hw

theorem separation (v vX Q L T : ℝ)
    (hQ : 0 < Q) (hNum : L ≤ |Q * vX|)
    (hTail : |v - vX| ≤ T) (hBudget : Q * T < L) :
    v ≠ 0 := by
  intro hv
  rw [hv, zero_sub, abs_neg] at hTail
  rw [abs_mul, abs_of_pos hQ] at hNum
  exact (not_lt_of_ge (hNum.trans (mul_le_mul_of_nonneg_left hTail hQ.le))) hBudget

theorem confluent_rank_descent
    {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (pointEval : V →ₗ[ℚ] ℝ) (jetEval : V →ₗ[ℚ] W)
    (hJet : Function.Injective jetEval)
    (hDescent : pointEval.ker ≤ jetEval.ker) :
    Function.Injective pointEval := by
  intro x y hxy
  have hp : x - y ∈ pointEval.ker := by
    change pointEval (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hj := hDescent hp
  change jetEval (x - y) = 0 at hj
  rw [map_sub] at hj
  exact hJet (sub_eq_zero.mp hj)

theorem positive_energy_admission (v E C : ℝ)
    (hE : 0 < E) (hTransfer : E ≤ C * v ^ 2) : v ≠ 0 := by
  intro hv
  rw [hv] at hTransfer
  norm_num at hTransfer
  exact (not_lt_of_ge hTransfer) hE

#print axioms wedge_unbounded_iff
#print axioms separation
#print axioms confluent_rank_descent
#print axioms positive_energy_admission
end RH_GRC_TO_GARH
