/- Modified for KTheta6N. Local import names are scoped to this package. See NOTICE.md. -/
import KTheta6N.Spine.RatePrimeClose

/-!
# One-sided finite prime-window transfer

This adapts the one-sided prime-sum partition strategy from
mo271/Zeta5, Apery/PrimeSumStep.lean, commit
7fe736760f4b96bfdb4334b68e3b3124ecbe10b0 (Apache-2.0), using the project's
own PNT, sampled KTheta profile and normalizer. The comparison certificate
must be proved for the actual profile, including half-open endpoints.
This candidate has not been compiled or axiom-audited in this environment.
-/

open Finset Filter Topology
open scoped BigOperators
namespace KTheta.MoRateAmend
noncomputable section

/-- The full inverse-ratio window exactly reproduces the actual weighted
middle-band support, for any real-valued sample function. -/
theorem weightedProfile_eq_window (w : ℕ → ℕ → ℝ) (n : ℕ) :
    P3MidRate.weightedProfile w n =
      ∑ p ∈ Finset.Ioc ⌊(n : ℝ)/(108 : ℝ)⌋₊ ⌊(n : ℝ)/(1/3 : ℝ)⌋₊,
        w n p * Stage2High.cPrime p := by
  classical
  have hset : (CustomPrimeSum.primeSupport n).filter
      (fun p => ¬ 108*p ≤ n ∧ p ≤ 3*n) =
      (Finset.Ioc ⌊(n : ℝ)/(108 : ℝ)⌋₊ ⌊(n : ℝ)/(1/3 : ℝ)⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, CustomPrimeSum.primeSupport, Finset.mem_range,
      RatePrimeClose.full_middle_window, not_le]
    constructor
    · rintro ⟨⟨hp12, hp⟩, hlow, hhigh⟩
      exact ⟨⟨hlow, hhigh⟩, hp⟩
    · rintro ⟨⟨hlow, hhigh⟩, hp⟩
      refine ⟨⟨?_, hp⟩, hlow, hhigh⟩
      omega
  have hsum : P3MidRate.weightedProfile w n =
      ∑ p ∈ (CustomPrimeSum.primeSupport n).filter
        (fun p => ¬ 108*p ≤ n ∧ p ≤ 3*n), w n p * Real.log (p : ℝ) := by
    unfold P3MidRate.weightedProfile
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hs : 108*p ≤ n
    · simp [hs]
    · by_cases hm : p ≤ 3*n <;> simp [hs, hm]
  rw [hsum, hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  unfold Stage2High.cPrime
  by_cases h : p.Prime <;> simp [h]

/-- Adjacent inverse-ratio prime windows form an exact finite partition.
The explicit cut monotonicity includes all endpoint and empty-window cases. -/
theorem profileCellSum_partition (n N : ℕ) (cut : ℕ → ℝ)
    (hpos : ∀ i ≤ N, 0 < cut i)
    (hmono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j) :
    RatePrimeClose.profileCellSum n (cut 0) (cut N) =
      ∑ i ∈ Finset.range N, RatePrimeClose.profileCellSum n (cut i) (cut (i+1)) := by
  have hpart : ∀ K : ℕ,
      (∀ i ≤ K, 0 < cut i) →
      (∀ i j, i ≤ j → j ≤ K → cut i ≤ cut j) →
      RatePrimeClose.profileCellSum n (cut 0) (cut K) =
        ∑ i ∈ Finset.range K, RatePrimeClose.profileCellSum n (cut i) (cut (i+1)) := by
    intro K
    induction K with
    | zero =>
        intro hp hm
        simp [RatePrimeClose.profileCellSum]
    | succ K ih =>
        intro hp hm
        have hpos' : ∀ i ≤ K, 0 < cut i := by
          intro i hi
          exact hp i (Nat.le_trans hi (Nat.le_succ K))
        have hmono' : ∀ i j, i ≤ j → j ≤ K → cut i ≤ cut j := by
          intro i j hij hj
          exact hm i j hij (Nat.le_trans hj (Nat.le_succ K))
        have hlow : ⌊(n : ℝ)/cut (K+1)⌋₊ ≤ ⌊(n : ℝ)/cut K⌋₊ := by
          apply Nat.floor_mono
          exact div_le_div_of_nonneg_left (by positivity) (hp K (Nat.le_succ K))
            (hm K (K+1) (by omega) (by omega))
        have hhigh : ⌊(n : ℝ)/cut K⌋₊ ≤ ⌊(n : ℝ)/cut 0⌋₊ := by
          apply Nat.floor_mono
          exact div_le_div_of_nonneg_left (by positivity) (hp 0 (by omega))
            (hm 0 K (Nat.zero_le K) (by omega))
        have hs := Finset.sum_Ioc_consecutive
          (fun p : ℕ => Advance.Rate.sampledProfile n p * Stage2High.cPrime p) hlow hhigh
        rw [Finset.sum_range_succ, ← ih hpos' hmono']
        simpa only [RatePrimeClose.profileCellSum, add_comm] using hs.symm
  exact hpart N hpos hmono

/-- A one-sided affine estimate suffices. Unlike an exact cell-shape
statement, the actual profile may lie strictly above the envelope. -/
theorem profileCellSum_ge_affine (n : ℕ) (hn : n ≠ 0)
    (c d A B : ℝ) (hc : 0 < c) (hcd : c < d)
    (hbelow : ∀ x ∈ Set.Ico c d, A + B/x ≤ NextProof.Rate.profile x) :
    RatePrimeClose.affineCellSum n c d A B ≤
      RatePrimeClose.profileCellSum n c d := by
  unfold RatePrimeClose.affineCellSum RatePrimeClose.profileCellSum
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnnonneg : 0 ≤ (n : ℝ) := by positivity
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : p ≠ 0 := by
    have hh := (Finset.mem_Ioc.mp hp).1
    omega
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hb := hbelow ((n : ℝ)/p)
    (RatePrimeClose.window_ratio_mem n p c d hc hcd hp)
  have hm := mul_le_mul_of_nonneg_left hb hnnonneg
  have hid : (n : ℝ) * (A + B / ((n : ℝ)/(p : ℝ))) =
      A*(n : ℝ) + B*(p : ℝ) := by
    field_simp [hnR, hpR] <;> ring
  rw [hid] at hm
  apply mul_le_mul_of_nonneg_right _ (Stage3.High.cPrime_nonneg p)
  simpa only [Advance.Rate.sampledProfile] using hm

/-- The disjoint prime windows turn local one-sided estimates into an
inequality for the actual weighted middle-band profile. -/
theorem weightedProfile_ge_affineCells (n N : ℕ) (hn : n ≠ 0)
    (cut A B : ℕ → ℝ)
    (hfirst : cut 0 = 1/3) (hlast : cut N = 108)
    (hpos : ∀ i ≤ N, 0 < cut i)
    (hmono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j)
    (hstrict : ∀ i < N, cut i < cut (i+1))
    (hbelow : ∀ i < N, ∀ x ∈ Set.Ico (cut i) (cut (i+1)),
      A i + B i/x ≤ NextProof.Rate.profile x) :
    (∑ i ∈ Finset.range N,
      RatePrimeClose.affineCellSum n (cut i) (cut (i+1)) (A i) (B i)) ≤
      P3MidRate.weightedProfile Advance.Rate.sampledProfile n := by
  have hw := weightedProfile_eq_window Advance.Rate.sampledProfile n
  have hfull : P3MidRate.weightedProfile Advance.Rate.sampledProfile n =
      RatePrimeClose.profileCellSum n (cut 0) (cut N) := by
    rw [hw]
    simp only [RatePrimeClose.profileCellSum, hfirst, hlast]
  rw [hfull, profileCellSum_partition n N cut hpos hmono]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i < N := Finset.mem_range.mp hi
  exact profileCellSum_ge_affine n hn (cut i) (cut (i+1)) (A i) (B i)
    (hpos i (by omega)) (hstrict i hi') (hbelow i hi')

/-- The sample-profile lower rate follows from a finite lower envelope and its
explicit PNT margin. No limit or integrability of the actual profile is assumed. -/
theorem weightedProfile_rate_of_affineLower (N : ℕ) (cut A B : ℕ → ℝ)
    (hfirst : cut 0 = 1/3) (hlast : cut N = 108)
    (hpos : ∀ i ≤ N, 0 < cut i)
    (hmono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j)
    (hstrict : ∀ i < N, cut i < cut (i+1))
    (hbelow : ∀ i < N, ∀ x ∈ Set.Ico (cut i) (cut (i+1)),
      A i + B i/x ≤ NextProof.Rate.profile x)
    (hmargin : -(86421/50000 : ℝ) ≤ ∑ i ∈ Finset.range N,
      (A i * (1/(cut i)-1/(cut (i+1))) +
       B i * ((1/(cut i)^2-1/(cut (i+1))^2)/2))) :
    RateLower (P3MidRate.weightedProfile Advance.Rate.sampledProfile)
      (-(86421/50000 : ℝ)) := by
  have hlim := RatePrimeClose.affineCells_tendsto (Finset.range N)
    cut (fun i => cut (i+1)) A B
    (by intro i hi; exact hpos i (by have := Finset.mem_range.mp hi; omega))
    (by intro i hi; exact hstrict i (Finset.mem_range.mp hi))
  intro ε hε
  have hlt : (-(86421/50000 : ℝ)) - ε < ∑ i ∈ Finset.range N,
      (A i * (1/(cut i)-1/(cut (i+1))) +
       B i * ((1/(cut i)^2-1/(cut (i+1))^2)/2)) := by linarith
  have hevent := (tendsto_order.1 hlim).1 _ hlt
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq : (0 : ℝ) < (n : ℝ)^2 := sq_pos_of_pos hnpos
  have hle := weightedProfile_ge_affineCells n N hn0 cut A B hfirst hlast
    hpos hmono hstrict hbelow
  have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hsq)
  rw [Finset.sum_div] at hdiv
  have hstrict' : (-(86421/50000 : ℝ)) - ε <
      P3MidRate.weightedProfile Advance.Rate.sampledProfile n / (n : ℝ)^2 :=
    lt_of_lt_of_le hn hdiv
  exact le_of_lt ((lt_div_iff₀ hsq).1 hstrict')

/-- Direct transfer to the custom normalizer. The local comparison is still an
explicit assumption; the analytic side uses only finite lower bounds. -/
theorem middle_rate_of_affineLower (N : ℕ) (cut A B : ℕ → ℝ)
    (hfirst : cut 0 = 1/3) (hlast : cut N = 108)
    (hpos : ∀ i ≤ N, 0 < cut i)
    (hmono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j)
    (hstrict : ∀ i < N, cut i < cut (i+1))
    (hbelow : ∀ i < N, ∀ x ∈ Set.Ico (cut i) (cut (i+1)),
      A i + B i/x ≤ NextProof.Rate.profile x)
    (hmargin : -(86421/50000 : ℝ) ≤ ∑ i ∈ Finset.range N,
      (A i * (1/(cut i)-1/(cut (i+1))) +
       B i * ((1/(cut i)^2-1/(cut (i+1))^2)/2)))
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : P3MidRate.ProfileComparison Advance.Rate.sampledProfile C) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) := by
  apply P3MidRate.middle_rate_of_profile Advance.Rate.sampledProfile C hC
  · exact weightedProfile_rate_of_affineLower N cut A B hfirst hlast hpos hmono
      hstrict hbelow hmargin
  · exact hlocal

/-- Open-cell estimates can be supplied separately from the finitely many
left-endpoint checks. The endpoint conditions here are still explicit: no
claim that discontinuities have negligible prime contribution is made. -/
theorem middle_rate_of_openAffineLower (N : ℕ) (cut A B : ℕ → ℝ)
    (hfirst : cut 0 = 1/3) (hlast : cut N = 108)
    (hpos : ∀ i ≤ N, 0 < cut i)
    (hmono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j)
    (hstrict : ∀ i < N, cut i < cut (i+1))
    (hopen : ∀ i < N, ∀ x ∈ Set.Ioo (cut i) (cut (i+1)),
      A i + B i/x ≤ NextProof.Rate.profile x)
    (hboundary : ∀ i < N,
      A i + B i/(cut i) ≤ NextProof.Rate.profile (cut i))
    (hmargin : -(86421/50000 : ℝ) ≤ ∑ i ∈ Finset.range N,
      (A i * (1/(cut i)-1/(cut (i+1))) +
       B i * ((1/(cut i)^2-1/(cut (i+1))^2)/2)))
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : P3MidRate.ProfileComparison Advance.Rate.sampledProfile C) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) := by
  refine middle_rate_of_affineLower N cut A B hfirst hlast hpos hmono hstrict
    ?_ hmargin C hC hlocal
  intro i hi x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    exact hboundary i hi
  · exact hopen i hi x ⟨h, hx.2⟩

end
end KTheta.MoRateAmend
