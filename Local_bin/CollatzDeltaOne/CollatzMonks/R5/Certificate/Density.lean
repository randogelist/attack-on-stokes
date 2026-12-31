import CollatzMonks.R5.Certificate.CRT

/-!
Quantitative consequences of the R5 prime-root comparisons.
Fixing a prime cutoff and letting the shell grow permits intermediate
density bounds. A single finite shell does not supply recurrence.
-/
noncomputable section
namespace CollatzMonks.R5.Certificate.CRT
open Filter Topology CollatzDeltaOne
open CollatzDeltaOne.PrimeTransfer
open AnnihilatorPNT
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Only the permanent-miss floor is needed. No clock limit is assumed. -/
theorem density_of_frequent {δ b : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    (h : ∀ N : ℕ, ∃ m ≥ N, misses m < b) : 1 - b ≤ δ := by
  by_contra! hbad
  have he : b < 1 - δ := by linarith only [hbad]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp (floor_limit hd)).1 b he)
  obtain ⟨m,hm,hlt⟩ := h N
  exact (hN m hm).not_ge ((floor_le m (clock m)).trans hlt.le)

/-- Here only m must be cofinal. X may stay fixed. -/
def Recurs (k : ℕ) : Prop :=
  ∀ N : ℕ, ∃ m ≥ N, ∃ X : ℕ, CRTWitness k X m

theorem density_of_recurs {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {k : ℕ} (h : Recurs k) : 1 - 1 / (k : ℝ) ≤ δ := by
  apply density_of_frequent hd
  intro N
  obtain ⟨m,hm,X,w⟩ := h N
  exact ⟨m,hm,w.small⟩

/-- The project root test gives just 3 and 5 at this cutoff. -/
theorem mean_ten (u : ℝ) : rootMean 10 u =
    (Real.log 3 * AnnihilatorPNT.bernoulli (3*u) +
     Real.log 5 * AnnihilatorPNT.bernoulli (5*u)) / 10 := by
  have small (r : ℕ) (hp : Nat.Prime r) (hl : 3 ≤ r) (hu : r < 7) :
      IsPrimeRoot r := by
    change Agreement.Root r
    refine ⟨hp, hl, ?_⟩
    rintro ⟨p,hp',hle,he⟩
    have h := Agreement.step_large hp' hle
    rw [he] at h
    omega
  have h3 := small 3 (by decide) (by decide) (by decide)
  have h5 := small 5 (by decide) (by decide) (by decide)
  have he : Agreement.step 3 = 7 := by
    change Nat.minFac 7 = 7
    exact (by decide : Nat.Prime 7).minFac_eq
  have h7 : ¬ IsPrimeRoot 7 := by
    change ¬ Agreement.Root 7
    exact fun h => h.2.2 ⟨3, by decide, le_rfl, he⟩
  let f := fun n : ℕ => AnnihilatorPNT.weight .roots n *
    AnnihilatorPNT.bernoulli ((n:ℝ)*u)
  have hsum : ∑ n ∈ Finset.Icc 2 10, f n = ∑ n ∈ ({3,5} : Finset ℕ), f n := by
    symm
    apply Finset.sum_subset (by decide : ({3,5} : Finset ℕ) ⊆ Finset.Icc 2 10)
    intro n hn hnot
    have hr : ¬ IsPrimeRoot n := by
      intro r
      have hprime := r.1
      have hl := r.2.1
      have hu := (Finset.mem_Icc.mp hn).2
      have hn7 : n ≠ 7 := fun e => h7 (e ▸ r)
      have cases' : ∀ i ∈ Finset.Icc 3 10, Nat.Prime i →
          i ∈ ({3,5} : Finset ℕ) ∨ i = 7 := by decide
      exact hnot ((cases' n (Finset.mem_Icc.mpr ⟨hl,hu⟩) hprime).resolve_right hn7)
    simp [f, AnnihilatorPNT.weight, hr]
  rw [rootMean, W, stair, Nat.floor_natCast]
  change (∑ n ∈ Finset.Icc 2 10, f n) / ((10 : ℕ) : ℝ) = _
  rw [hsum]
  simp [f, AnnihilatorPNT.weight, h3, h5, primeWeight, h3.1, h5.1]

private theorem log_brackets :
    1 ≤ Real.log 3 ∧ Real.log 3 ≤ 109872/100000 ∧
    3/2 ≤ Real.log 5 ∧ Real.log 5 ≤ 160952/100000 := by
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  have b := Real.log_le_log (by norm_num : (0:ℝ) < 3^94) (by norm_num : (3:ℝ)^94 ≤ 2^149)
  have c := Real.log_le_log (by norm_num : (0:ℝ) < 2^9) (by norm_num : (2:ℝ)^9 ≤ 5^4)
  have d := Real.log_le_log (by norm_num : (0:ℝ) < 5^59) (by norm_num : (5:ℝ)^59 ≤ 2^137)
  rw [Real.log_pow, Real.log_pow] at a b c d
  norm_num at a b c d
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [a,Real.log_two_gt_d9]
  · linarith only [b,Real.log_two_lt_d9]
  · linarith only [c,Real.log_two_gt_d9]
  · linarith only [d,Real.log_two_lt_d9]

theorem ten_at_zero : (1:ℝ)/25 < rootMean 10 0 := by
  obtain ⟨ha,_,hb,_⟩ := log_brackets
  rw [mean_ten, mul_zero, mul_zero, AnnihilatorPNT.bernoulli_zero]
  linarith only [ha,hb]

private theorem cap (x : ℝ) : AnnihilatorPNT.bernoulli x ≤ 1/6 := by
  unfold AnnihilatorPNT.bernoulli
  nlinarith only [mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)]

private theorem away {x : ℝ} (n : ℤ)
    (h : 1/10 ≤ x - n) (h' : x - n ≤ 9/10) :
    AnnihilatorPNT.bernoulli x ≤ 23/300 := by
  have hf : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [AnnihilatorPNT.bernoulli, Int.fract, hf]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

private theorem near {x z : ℝ} (hz : 0 ≤ z) (h : z ≤ x) (hx : x ≤ 1/2) :
    AnnihilatorPNT.bernoulli x ≤ z^2 - z + 1/6 := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [AnnihilatorPNT.bernoulli, Int.fract, hf, Int.cast_zero, sub_zero]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-x-z by linarith)]

/-- A rational exclusion on the whole moving phase interval, at fixed X = 10. -/
theorem ten_gap {u : ℝ} (hlo : 4/865 ≤ u) (hhi : u ≤ 1/2) :
    rootMean 10 u < 1/25 := by
  obtain ⟨ha,ha',hb,hb'⟩ := log_brackets
  have pa : 0 ≤ Real.log 3 := by linarith only [ha]
  have pb : 0 ≤ Real.log 5 := by linarith only [hb]
  rw [mean_ten]
  by_cases hs : u ≤ 1/30
  · have a := near (x := 3*u) (z := 12/865) (by norm_num) (by linarith) (by linarith)
    have b := near (x := 5*u) (z := 20/865) (by norm_num) (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left a pa, mul_le_mul_of_nonneg_left b pb, ha', hb']
  have alt : AnnihilatorPNT.bernoulli (3*u) ≤ 23/300 ∨
      AnnihilatorPNT.bernoulli (5*u) ≤ 23/300 := by
    by_cases h : u ≤ 3/10
    · exact Or.inl (away 0 (by push_cast; linarith) (by push_cast; linarith))
    by_cases h' : u ≤ 11/30
    · exact Or.inr (away 1 (by push_cast; linarith) (by push_cast; linarith))
    exact Or.inl (away 1 (by push_cast; linarith) (by push_cast; linarith))
  rcases alt with a | b
  · linarith only [mul_le_mul_of_nonneg_left a pa,
      mul_le_mul_of_nonneg_left (cap (5*u)) pb, ha', hb']
  · linarith only [mul_le_mul_of_nonneg_left (cap (3*u)) pa,
      mul_le_mul_of_nonneg_left b pb, ha', hb']

theorem ten_separates : CRTSeparates 108 10 := by
  intro u hu hu'
  exact ten_gap (by norm_num at hu; linarith only [hu]) hu'

theorem ten_small {m : ℕ} (h : (1:ℝ)/25 ≤ rootMean 10 (misses m / 2)) :
    misses m < 8/865 := by
  by_contra! hn
  exact (ten_gap (u := misses m / 2) (by linarith only [hn])
    (by linarith only [(misses_mem m).2])).not_ge h

/-- One fixed cutoff, arbitrarily late shells. This remains an open input. -/
def TenOften : Prop :=
  ∀ N : ℕ, ∃ m ≥ N, (1:ℝ)/25 ≤ rootMean 10 (misses m / 2)

theorem density_of_ten {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    (h : TenOften) : 857/865 ≤ δ := by
  have hh : 1 - (8:ℝ)/865 ≤ δ := by
    apply density_of_frequent hd
    intro N
    obtain ⟨m,hm,hit⟩ := h N
    exact ⟨m,hm,ten_small hit⟩
  linarith only [hh]

theorem ten_density (h : TenOften) :
    ∃ δ : ℝ, 857/865 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := PrimeTransfer.density
  exact ⟨δ, density_of_ten hd h, hu, hd⟩

end CollatzMonks.R5.Certificate.CRT
end
