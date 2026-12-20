import AttackOnTPC.RHTPC.Spine.ForwardGap

/-!
Test the signed row discrepancy only over finite windows of cube cutoffs.
The window starts after any prescribed N. Its weights are the successive
differences of the average of k^(-u) over u in [s,2s].
-/
set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def abelTail (s : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ)^(-s) - (k : ℝ)^(-(2*s))) / (s * Real.log k)

def abelWeight (s : ℝ) (k : ℕ) : ℝ := abelTail s k - abelTail s (k+1)

def normalizedRow (k : ℕ) : ℝ := signedRowError (k^3) / ((k^3 : ℕ) : ℝ)

/-- The theorem below only needs finite weighted inequalities. No infinite
    sum, interchange or asymptotic estimate is implicit in this proof. -/
def AbelWindows : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ (s : ℝ) (K : ℕ), 0 < s ∧ N ≤ K ∧
    (∀ k ∈ Finset.Icc N K, 0 ≤ abelWeight s k) ∧
    (∑ k ∈ Finset.Icc N K, abelWeight s k) ≤ 1 ∧
    9/8 ≤ (∑ k ∈ Finset.Icc N K, abelWeight s k * mainCoeff (k^3)) ∧
    (∑ k ∈ Finset.Icc N K, abelWeight s k * normalizedRow k) ≤ 1/16

theorem smallMainGap_of_windows (h : AbelWindows) : SmallMainGap := by
  refine ⟨1/32, by norm_num, ?_⟩
  intro N
  obtain ⟨s, K, _, _, hpos, hmass, hc, he⟩ := h (max N 2) (le_max_right _ _)
  by_contra hn
  have ht : (∑ k ∈ Finset.Icc (max N 2) K, abelWeight s k * mainCoeff (k^3)) ≤
      ∑ k ∈ Finset.Icc (max N 2) K,
        (abelWeight s k * normalizedRow k + abelWeight s k * (1 + 1/32)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hN, h2⟩ := max_le_iff.mp (Finset.mem_Icc.mp hk).1
    have hk0 : 0 < k := by omega
    have hk3 : k ≤ k^3 := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (show 1 ≤ k by omega) (by decide : 1 ≤ (3 : ℕ)))
    have hx : (0 : ℝ) < ((k^3 : ℕ) : ℝ) := by positivity
    have hs : smallMain (k^3) < (1 + 1/32) * ((k^3 : ℕ) : ℝ) :=
      lt_of_not_ge (fun hge => hn ⟨k^3, hN.trans hk3, hge⟩)
    rw [smallMain_eq_sub_signed] at hs
    have hb : mainCoeff (k^3) - (1 + 1/32) ≤ normalizedRow k := by
      unfold normalizedRow
      apply (le_div_iff₀ hx).mpr
      linarith only [hs]
    have hl := mul_le_mul_of_nonneg_left hb (hpos k hk)
    linarith only [hl]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at ht
  linarith only [ht, he, hc, hmass]

end AttackOnTPC.RHTPC
