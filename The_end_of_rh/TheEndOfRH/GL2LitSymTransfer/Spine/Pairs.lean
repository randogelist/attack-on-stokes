import TheEndOfRH.GL2LitSymTransfer.Spine.Spread

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

/-- Only the two inclusions in the indicated directions are needed.
The same isobaric object must witness both inclusions. -/
def PairMatch (D : Parameters K) (π : CuspTwo K) (n : ℕ) (v w : Place K) : Prop :=
  ∃ A : D.Isobaric (n+1), symExps D π n v ⊆ outputExps D (n+1) A v ∧
    outputExps D (n+1) A w ⊆ symExps D π n w

def CofinalPairs (D : Parameters K) : Prop :=
  ∀ (π : CuspTwo K) (v w : Place K) (M : ℕ),
    ∃ n ≥ M, 0 < n ∧ PairMatch D π n v w

variable {π : CuspTwo K} {v w : Place K} {n : ℕ}

theorem pairMatch_of_matchAt {A : D.Isobaric (n+1)}
    (hv : MatchAt D π n A v) (hw : MatchAt D π n A w) :
    PairMatch D π n v w := by
  unfold MatchAt at hv hw
  refine ⟨A, ?_, ?_⟩
  · unfold outputExps symExps
    intro x hx
    rwa [hv]
  · unfold outputExps symExps
    intro x hx
    rwa [hw] at hx

theorem pairs_of_lifts (lifts : CofinalLifts D) : CofinalPairs D := by
  intro π v w M
  obtain ⟨n, hM, hn, A, ha⟩ := lifts π M
  exact ⟨n, hM, hn, pairMatch_of_matchAt (ha v) (ha w)⟩

theorem PairMatch.transfer (hm : PairMatch D π n v w) (hs : Spread D)
    {x : ℝ} (hx : x ∈ symExps D π n v) :
    ∃ y ∈ symExps D π n w, x < y + 1/2 := by
  obtain ⟨A, hv, hw⟩ := hm
  obtain ⟨y, hy, hlt⟩ := hs _ A v w x (hv hx)
  exact ⟨y, hw hy, hlt⟩

def PeakAt (D : Parameters K) (π : CuspTwo K) (v : Place K) (a : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → IsGreatest (symExps D π n v) ((n : ℝ) * a)

def SymPeak (D : Parameters K) : Prop :=
  ∀ π v, PeakAt D π v (D.theta π v)

theorem RankTwoData.symPeak (R : RankTwoData D) : SymPeak D := by
  intro π v n hn
  unfold symExps
  rw [R.weight_set π v n hn]
  refine ⟨extreme_weight n _, ?_⟩
  rintro x ⟨j, rfl⟩
  have ht : 0 ≤ D.theta π v := by rw [R.radius]; exact abs_nonneg _
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ht

theorem PairMatch.peak_bound (hm : PairMatch D π n v w) (hs : Spread D)
    (hn : 0 < n) {a b : ℝ} (ha : PeakAt D π v a) (hb : PeakAt D π w b) :
    (n : ℝ) * (a - b) < 1/2 := by
  obtain ⟨y, hy, hlt⟩ := hm.transfer hs (ha n hn).1
  have hle := (hb n hn).2 hy
  linarith only [hlt, hle]

/-- A one-way inclusion alone gives only the preceding bound. -/
theorem matchAt_abs_bound (hs : Spread D) (hn : 0 < n)
    {A : D.Isobaric (n+1)} (hv : MatchAt D π n A v) (hw : MatchAt D π n A w)
    {a b : ℝ} (ha : PeakAt D π v a) (hb : PeakAt D π w b) :
    (n : ℝ) * |a - b| < 1/2 := by
  have h₁ := (pairMatch_of_matchAt hv hw).peak_bound hs hn ha hb
  have h₂ := (pairMatch_of_matchAt hw hv).peak_bound hs hn hb ha
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₁
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact h₂

theorem peak_le (hs : Spread D) (pairs : CofinalPairs D)
    {a b : ℝ} (ha : PeakAt D π v a) (hb : PeakAt D π w b) : a ≤ b := by
  refine le_of_not_gt fun h => ?_
  have hp := sub_pos.mpr h
  obtain ⟨M, hM⟩ := exists_nat_gt ((1/2 : ℝ) / (a-b))
  obtain ⟨n, hMn, hn, hm⟩ := pairs π v w M
  have hl : (1/2 : ℝ) < (n : ℝ) * (a-b) :=
    (div_lt_iff₀ hp).mp (hM.trans_le (by exact_mod_cast hMn))
  exact (hm.peak_bound hs hn ha hb).not_ge hl.le

theorem theta_constant (hs : Spread D) (peaks : SymPeak D)
    (pairs : CofinalPairs D) (π : CuspTwo K) (v w : Place K) :
    D.theta π v = D.theta π w :=
  le_antisymm (peak_le hs pairs (peaks π v) (peaks π w))
    (peak_le hs pairs (peaks π w) (peaks π v))

end R07GL2.LitSym
end
