import MasterPackage.AffineProportionalWindows_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.RelativePrimePatternGaps_uncompiled

open ChallengerDefinitions
open AffinePrimePowerNativeBoundV32
open AffineProportionalWindows_uncompiled

/-! UNCOMPILED. The least next hit is defined from cofinal existence,
not computed by an executable search. Relative gaps vanish exactly when
every fixed multiplicative enlargement contains a sufficiently late hit.
No quantitative rate for a shrinking relative gap is asserted. -/

def CofinalHits (p : ℕ → Prop) : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ p n

def RelativeWindowHits (p : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    ∃ n : ℕ, X < n ∧ (n : ℝ) < (1 + ε) * (X : ℝ) ∧ p n

theorem relativeWindows_to_cofinal {p : ℕ → Prop}
    (h : RelativeWindowHits p) : CofinalHits p := by
  intro R
  obtain ⟨K, hK⟩ := h 1 zero_lt_one
  obtain ⟨n, hn, _hr, hp⟩ := hK (max K R) (le_max_left K R)
  exact ⟨n, (le_max_right K R).trans hn.le, hp⟩

noncomputable def nextHit (p : ℕ → Prop) (h : CofinalHits p) (X : ℕ) : ℕ := by
  classical
  exact Nat.find (h (X + 1))

theorem nextHit_spec (p : ℕ → Prop) (h : CofinalHits p) (X : ℕ) :
    X < nextHit p h X ∧ p (nextHit p h X) := by
  classical
  have hh := Nat.find_spec (h (X + 1))
  change X + 1 ≤ nextHit p h X ∧ p (nextHit p h X) at hh
  exact ⟨lt_of_lt_of_le (Nat.lt_succ_self X) hh.1, hh.2⟩

theorem nextHit_le (p : ℕ → Prop) (h : CofinalHits p) (X n : ℕ)
    (hn : X < n) (hp : p n) : nextHit p h X ≤ n := by
  classical
  unfold nextHit
  exact Nat.find_min' (h (X + 1)) ⟨by omega, hp⟩

def nextHitRatio (p : ℕ → Prop) (h : CofinalHits p) (X : ℕ) : ℝ :=
  (nextHit p h X : ℝ) / (X : ℝ)

theorem nextHitRatio_ge_one (p : ℕ → Prop) (h : CofinalHits p)
    (X : ℕ) (hX : 0 < X) : 1 ≤ nextHitRatio p h X := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  unfold nextHitRatio
  apply (le_div_iff₀ hx).mpr
  rw [one_mul]
  exact_mod_cast (nextHit_spec p h X).1.le

theorem RELATIVE_WINDOW_HITS_IFF_NEXT_HIT_RATIO_ONE
    (p : ℕ → Prop) (h : CofinalHits p) :
    RelativeWindowHits p ↔ Tendsto (nextHitRatio p h) atTop (𝓝 1) := by
  constructor
  · intro hWin
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨K, hK⟩ := hWin ε hε
    refine ⟨max K 1, ?_⟩
    intro X hX
    have hX1 : 0 < X := lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right K 1).trans hX)
    have hx : 0 < (X : ℝ) := by exact_mod_cast hX1
    obtain ⟨n, hn, hnr, hp⟩ := hK X ((le_max_left K 1).trans hX)
    have hle : (nextHit p h X : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (nextHit_le p h X n hn hp)
    have hUpper : nextHitRatio p h X < 1 + ε :=
      (div_lt_iff₀ hx).mpr (hle.trans_lt hnr)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (nextHitRatio_ge_one p h X hX1))]
    linarith
  · intro hLim ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hLim) ε hε
    refine ⟨max K 1, ?_⟩
    intro X hX
    have hx : 0 < (X : ℝ) := by
      exact_mod_cast (show 0 < X by
        have := (le_max_right K 1).trans hX
        omega)
    have hdist := hK X ((le_max_left K 1).trans hX)
    rw [Real.dist_eq] at hdist
    have hu : nextHitRatio p h X < 1 + ε := by
      have := (abs_lt.mp hdist).2
      linarith
    have hSpec := nextHit_spec p h X
    exact ⟨nextHit p h X, hSpec.1, (div_lt_iff₀ hx).mp hu, hSpec.2⟩

/-- Equivalent relative excess, i.e. (least next hit - X)/X → 0. -/
theorem NEXT_HIT_RATIO_ONE_IFF_SUBLINEAR_GAP
    (p : ℕ → Prop) (h : CofinalHits p) :
    Tendsto (nextHitRatio p h) atTop (𝓝 1) ↔
      Tendsto (fun X : ℕ =>
        ((nextHit p h X : ℝ) - (X : ℝ)) / (X : ℝ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ X : ℕ in atTop,
      nextHitRatio p h X - 1 =
        ((nextHit p h X : ℝ) - (X : ℝ)) / (X : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    have hx : (X : ℝ) ≠ 0 := by
      exact_mod_cast (show X ≠ 0 by omega)
    unfold nextHitRatio
    rw [sub_div, div_self hx]
  constructor
  · intro hLim
    have hSub : Tendsto (fun X => nextHitRatio p h X - 1) atTop (𝓝 0) := by
      simpa using hLim.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact hSub.congr' heq
  · intro hLim
    have hSub := hLim.congr' (heq.mono fun X hX => hX.symm)
    have hAdd := hSub.add (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simpa using hAdd

/-- For X at least q, the rounded window width floor(X/q)+1
is at most 2X/q and is strictly larger than X/q. -/
theorem rounded_width_bounds (X q : ℕ) (hq : 0 < q) (hX : q ≤ X) :
    (X : ℝ) < (q : ℝ) * ((X / q + 1 : ℕ) : ℝ) ∧
      (q : ℝ) * ((X / q + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
  have heq := Nat.mod_add_div X q
  have hrem := Nat.mod_lt X hq
  have hlow : X < q * (X / q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hhigh : q * (X / q + 1) ≤ 2 * X := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

/-- Correlation implies hits within every fixed fractional enlargement.
The chosen cutoff can depend arbitrarily on epsilon. -/
theorem AFFINE_CORRELATION_TO_RELATIVE_WINDOW_HITS
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) : RelativeWindowHits S.PrimePatternAt := by
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  have hqr : 0 < (q : ℝ) := (div_pos (by norm_num) hε).trans hq
  have hqn : 0 < q := by exact_mod_cast hqr
  have hqε : 2 < ε * (q : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp hq
    simpa [mul_comm] using hh
  let δ : ℝ := 1 / ((q : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := AFFINE_PROPORTIONAL_WINDOW_HIT S hSlopes hσ hCorr δ hδ
  refine ⟨max K q, ?_⟩
  intro X hX
  have hqX : q ≤ X := (le_max_right K q).trans hX
  let w := X / q + 1
  let Y := X + w
  have hXY : X < Y := by
    dsimp [Y, w]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos (X / q))
  have hx : 0 < (X : ℝ) := by exact_mod_cast (hqn.trans_le hqX)
  obtain ⟨hwlo, hwhi⟩ := rounded_width_bounds X q hqn hqX
  change (X : ℝ) < (q : ℝ) * (w : ℝ) at hwlo
  change (q : ℝ) * (w : ℝ) ≤ 2 * (X : ℝ) at hwhi
  have hYeq : (Y : ℝ) = (X : ℝ) + (w : ℝ) := by simp [Y]
  have hWidth : δ * (Y : ℝ) ≤ (Y : ℝ) - (X : ℝ) := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (show 0 < (q : ℝ) + 1 by positivity)).mpr
    rw [hYeq]
    linarith
  have hlt : (w : ℝ) < ε * (X : ℝ) := by
    have hh := mul_lt_mul_of_pos_right hqε hx
    have hmul : (q : ℝ) * (w : ℝ) < (q : ℝ) * (ε * (X : ℝ)) := by
      calc
        (q : ℝ) * (w : ℝ) ≤ 2 * (X : ℝ) := hwhi
        _ < (ε * (q : ℝ)) * (X : ℝ) := hh
        _ = (q : ℝ) * (ε * (X : ℝ)) := by ring
    by_contra hnot
    have hge : ε * (X : ℝ) ≤ (w : ℝ) := le_of_not_gt hnot
    have hmul' := mul_le_mul_of_nonneg_left hge hqr.le
    exact (not_lt_of_ge hmul') hmul
  obtain ⟨n, hn, hnY, hp⟩ := hK X Y
    ((le_max_left K q).trans hX) hXY hWidth
  have hnYr : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnY
  refine ⟨n, hn, ?_, hp⟩
  rw [hYeq] at hnYr
  nlinarith only [hnYr, hlt]

theorem AFFINE_CORRELATION_TO_SUBLINEAR_NEXT_GAP
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) {σ : ℝ}
    (hσ : 0 < σ)
    (hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) (h : CofinalHits S.PrimePatternAt) :
    Tendsto (fun X : ℕ =>
      ((nextHit S.PrimePatternAt h X : ℝ) - (X : ℝ)) / (X : ℝ))
      atTop (𝓝 0) :=
  (NEXT_HIT_RATIO_ONE_IFF_SUBLINEAR_GAP S.PrimePatternAt h).mp
    ((RELATIVE_WINDOW_HITS_IFF_NEXT_HIT_RATIO_ONE S.PrimePatternAt h).mp
      (AFFINE_CORRELATION_TO_RELATIVE_WINDOW_HITS S hSlopes hσ hCorr))

end MasterPackage.RelativePrimePatternGaps_uncompiled
