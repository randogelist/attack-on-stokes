import CanonicalURH.M149Transfer.Spine.Threshold176

/-! A decaying cleared slice also controls every r1 harmonic prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter

private theorem telescoping176 (k : ℕ) {x : ℝ} (h : factor176 k * x ≤ 1) :
    x / ((k : ℝ)+1) ≤ 2 / ((k : ℝ)+1) - 2 / ((k : ℝ)+2) := by
  have ha : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have he : x ≤ 1 / ((k : ℝ)+1)^2 := by
    rw [le_div_iff₀ (by positivity : 0 < ((k : ℝ)+1)^2), mul_comm]
    exact h
  have hp : (k : ℝ)+2 ≤ 2 * ((k : ℝ)+1)^2 := by
    nlinarith only [ha, sq_nonneg (k : ℝ)]
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (k : ℝ)+1)).trans
  calc
    _ ≤ (2 / ((k : ℝ)+2)) / ((k : ℝ)+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hp
    _ = _ := by field_simp <;> ring

namespace Blocks
variable {L : ℕ} (B : Blocks L)

theorem bounded_prefix176 (q : Coeff L)
    (hs : Tendsto (fun k => factor176 k * B.slice k q) atTop (nhds 0)) :
    ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J → B.cost J q ≤ C := by
  have hev : ∀ᶠ k in atTop, factor176 k * B.slice k q ≤ 1 :=
    ((tendsto_order.1 hs).2 1 zero_lt_one).mono fun _ h => le_of_lt h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let C := B.cost N q + 2 / ((N : ℝ)+1)
  have htail (J : ℕ) (hJ : N ≤ J) : B.cost J q + 2 / ((J : ℝ)+1) ≤ C := by
    induction J, hJ using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have ht := telescoping176 k (hN k hk)
      have hd : B.cost (k+1) q = B.cost k q + B.slice k q / ((k : ℝ)+1) := by
        simp only [cost, Finset.sum_range_succ, add_assoc]
      rw [hd, Nat.cast_succ, show (k : ℝ)+1+1 = (k : ℝ)+2 by ring]
      linarith only [ih,ht]
  refine ⟨C,?_⟩
  intro J _
  rcases le_total N J with h | h
  · exact (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 2 / ((J : ℝ)+1))).trans (htail J h)
  · exact (B.cost_mono h q).trans (le_add_of_nonneg_right (by positivity))

end Blocks

theorem Window.rootEnergy_of_clearing176 {W : Window}
    (h : W.Clearing176) : RootEnergy W := by
  obtain ⟨L,hL,q,hq,hs⟩ := h
  exact ⟨L,hL,q,hq,(W L).bounded_prefix176 q hs⟩

end UniversalRHTransfer
end
