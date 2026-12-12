import KTheta6N.Spine.MiddleRate
import KTheta6N.Spine.MoRateAmend

/-!
# A direct lower envelope for the middle prime sum

A finite partition with a lower bound A + B/x on each half-open interval
suffices. The shape of the true profile may differ from that bound. The
prime windows include their upper endpoint, so each inverse-ratio cell
includes its left endpoint. No equality to a continuum integral is used.
-/

open Filter Topology KTheta
open scoped BigOperators

namespace KTheta6N

/-- Certificate data for the target level. The pointwise condition includes
every left endpoint. A proof of this condition must accompany the data. -/
structure MiddleEnvelope where
  N : ℕ
  cut : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  first : cut 0 = 1/3
  last : cut N = 108
  pos : ∀ i ≤ N, 0 < cut i
  mono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j
  strict : ∀ i < N, cut i < cut (i+1)
  below : ∀ i < N, ∀ x ∈ Set.Ico (cut i) (cut (i+1)),
    A i + B i / x ≤ NextProof.Rate.profile x
  margin : -(1727/1000 : ℝ) ≤ ∑ i ∈ Finset.range N,
    (A i * (1/(cut i)-1/(cut (i+1))) +
      B i * ((1/(cut i)^2-1/(cut (i+1))^2)/2))

/-- The frozen prime-number theorem handles the affine lower bounds.
The actual profile needs only the indicated one-sided comparison. -/
theorem middleRate_of_envelope (h : MiddleEnvelope) :
    RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)) := by
  apply middleRate_of_weightedProfile
  obtain ⟨N, cut, A, B, hfirst, hlast, hpos, hmono, hstrict, hbelow, hmargin⟩ := h
  have hlim := RatePrimeClose.affineCells_tendsto (Finset.range N)
    cut (fun i => cut (i+1)) A B
    (by intro i hi; exact hpos i (Finset.mem_range.mp hi).le)
    (by intro i hi; exact hstrict i (Finset.mem_range.mp hi))
  intro ε hε
  have hlt := (sub_lt_self _ hε).trans_le hmargin
  have hevent := (tendsto_order.1 hlim).1 _ hlt
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq := sq_pos_of_pos hnpos
  have hle := MoRateAmend.weightedProfile_ge_affineCells n N hn0 cut A B
    hfirst hlast hpos hmono hstrict hbelow
  have hdiv := div_le_div_of_nonneg_right hle hsq.le
  rw [Finset.sum_div] at hdiv
  exact ((lt_div_iff₀ hsq).mp (lt_of_lt_of_le hn hdiv)).le

end KTheta6N
