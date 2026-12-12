import OddZeta.Uniform10r3.Spine.Hankel

/-! A fixed denominator for the window. It does not depend on the determinant
size, the two index choices or the prime. -/
noncomputable section
namespace UniformOddZeta

def ClearsWindow (r Q : ℕ) : Prop :=
  0 < Q ∧ ∀ s ∈ Indices r, ∃ a : ℤ, (Q : ℝ) * OddZeta.zetaR s = (a : ℝ)

theorem clears_of_rational (r : ℕ) (hr : Odd r) (h : RationalWindow r) :
    ∃ Q : ℕ, ClearsWindow r Q := by
  classical
  have hc : ∀ s : ℕ, ∃ q : ℚ, s ∈ Indices r → (q : ℝ) = OddZeta.zetaR s := by
    intro s
    by_cases hs : s ∈ Indices r
    · obtain ⟨q, hq⟩ := h s ((window_finset r s hr).mp hs)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun hs' => False.elim (hs hs')⟩
  choose q hq using hc
  let Q : ℕ := ∏ s ∈ Indices r, (q s).den
  refine ⟨Q, Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (q i).den_nz, ?_⟩
  intro s hs
  have hdiv : (q s).den ∣ Q := Finset.dvd_prod_of_mem _ hs
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨(k : ℤ) * (q s).num, ?_⟩
  have hq' : ((q s).den : ℚ) * q s = ((q s).num : ℚ) := by
    have hn : ((q s).den : ℚ) ≠ 0 := by exact_mod_cast (q s).den_nz
    rw [mul_comm]
    exact ((div_eq_iff hn).mp (Rat.num_div_den (q s))).symm
  have he : ((q s).den : ℝ) * (q s : ℝ) = ((q s).num : ℝ) := by
    exact_mod_cast hq'
  rw [← hq s hs, hk]
  push_cast
  linear_combination (k : ℝ) * he

theorem rational_of_clears {r Q : ℕ} (hr : Odd r) (h : ClearsWindow r Q) :
    RationalWindow r := by
  intro s hs
  obtain ⟨a, ha⟩ := h.2 s ((window_finset r s hr).mpr hs)
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  refine ⟨(a : ℚ) / Q, ?_⟩
  push_cast
  apply (div_eq_iff hQ).mpr
  rw [mul_comm, ha]

end UniformOddZeta
