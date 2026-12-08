import MasterPackage.IndependentOnePointTauberian_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentCesaroWindowEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Ordinary Cesaro smallness of a nonnegative scalar loss supplies a good
cutoff in every sufficiently late proportional window. In particular
one obtains good bracketing cutoffs around every large integer, without
assuming a single selected subsequence or its gap control.
-/

def prefixMean (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (X+1), f n) / ((X : ℝ)+1)

def CesaroZero (f : ℕ → ℝ) : Prop :=
  Tendsto (prefixMean f) atTop (𝓝 0)

/-- Every proportional integer window has a small observation. -/
def ProportionalWindowSmall (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ R : ℕ, ∀ A B : ℕ, R ≤ B → A ≤ B →
      δ*((B : ℝ)+1) ≤ (B : ℝ)+1-(A : ℝ) →
      ∃ n : ℕ, A ≤ n ∧ n ≤ B ∧ f n < ε

theorem prefixMean_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (X : ℕ) : 0 ≤ prefixMean f X :=
  div_nonneg (Finset.sum_nonneg (fun n _ => hf n)) (by positivity)

/-- If every value in a window is at least ε, its positive contribution
forces a corresponding lower bound on the FULL prefix mean. -/
theorem PREFIX_MEAN_GE_WINDOW_FLOOR
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (A B : ℕ) (hAB : A ≤ B) (ε : ℝ)
    (hbad : ∀ n : ℕ, A ≤ n → n ≤ B → ε ≤ f n) :
    ε*((B : ℝ)+1-(A : ℝ)) ≤ prefixMean f B * ((B : ℝ)+1) := by
  have hsub : Finset.Icc A B ⊆ Finset.range (B+1) := by
    intro n hn
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
  have hc : ((Finset.Icc A B).card : ℝ) = (B : ℝ)+1-(A : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (show A ≤ B+1 by omega)]
    push_cast
    ring
  have hden : ((B : ℝ)+1) ≠ 0 := by positivity
  calc
    _ = ∑ n ∈ Finset.Icc A B, ε := by
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      ring
    _ ≤ ∑ n ∈ Finset.Icc A B, f n :=
      Finset.sum_le_sum (fun n hn => hbad n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
    _ ≤ ∑ n ∈ Finset.range (B+1), f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
    _ = _ := by unfold prefixMean; field_simp [hden]

theorem CESARO_ZERO_TO_PROPORTIONAL_WINDOW_SMALL
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (h : CesaroZero f) :
    ProportionalWindowSmall f := by
  intro ε hε δ hδ
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp h) (ε*δ) (mul_pos hε hδ)
  refine ⟨R, ?_⟩
  intro A B hRB hAB hsize
  by_contra hn
  have hbad : ∀ n : ℕ, A ≤ n → n ≤ B → ε ≤ f n := by
    intro n ha hb
    exact le_of_not_gt (fun he => hn ⟨n, ha, hb, he⟩)
  have hfloor := PREFIX_MEAN_GE_WINDOW_FLOOR f hf A B hAB ε hbad
  have hB := hR B hRB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prefixMean_nonneg f hf B)] at hB
  have hlo := mul_le_mul_of_nonneg_left hsize hε.le
  have hhi := mul_lt_mul_of_pos_right hB (by positivity : 0 < (B : ℝ)+1)
  nlinarith only [hfloor, hlo, hhi]

/-- Bracketing is allowed to depend on both the requested error and the
relative tolerance; no simultaneous subsequence-selection axiom. -/
def RelativeGoodBrackets (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
    ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
      ∃ A B : ℕ, K ≤ A ∧ 0 < A ∧ A ≤ X ∧ X ≤ B ∧
        (1-δ)*(X : ℝ) ≤ (A : ℝ) ∧
        (B : ℝ) ≤ (1+δ)*(X : ℝ) ∧ f A < ε ∧ f B < ε

/-- Round a proportional length down. The extra endpoint in Icc guarantees
a lower bound on its cardinality even after rounding. -/
theorem PROPORTIONAL_WINDOW_SMALL_TO_RELATIVE_GOOD_BRACKETS
    (f : ℕ → ℝ) (h : ProportionalWindowSmall f) :
    RelativeGoodBrackets f := by
  intro ε hε δ hδ K
  let d : ℝ := min (1/2) δ
  have hd : 0 < d := lt_min (by norm_num) hδ
  have hdhalf : d ≤ 1/2 := min_le_left _ _
  have hdd : d ≤ δ := min_le_right _ _
  obtain ⟨J, hJ⟩ := h ε hε (d/4) (by positivity)
  refine ⟨max J (2*(K+1)), ?_⟩
  intro X hX
  have hXJ : J ≤ X := (le_max_left _ _).trans hX
  have hXK : 2*(K+1) ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by omega
  have hxr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  let L : ℕ := Nat.floor (d*(X : ℝ))
  have hl : (L : ℝ) ≤ d*(X : ℝ) := Nat.floor_le (by positivity)
  have hll : d*(X : ℝ) < (L : ℝ)+1 := Nat.lt_floor_add_one _
  have hLhalf : (L : ℝ) ≤ (X : ℝ)/2 := hl.trans (by
    have hh := mul_le_mul_of_nonneg_right hdhalf (by positivity : 0 ≤ (X : ℝ))
    linarith)
  have hLX : L ≤ X := by exact_mod_cast (show (L : ℝ) ≤ X by linarith)
  have hKreal : 2*((K : ℝ)+1) ≤ (X : ℝ) := by exact_mod_cast hXK
  have hleft : (X-L : ℕ) ≥ K+1 := by
    have hh : ((X-L : ℕ) : ℝ) ≥ (K : ℝ)+1 := by
      rw [Nat.cast_sub hLX]
      linarith
    exact_mod_cast hh
  have hsizeL : (d/4)*((X : ℝ)+1) ≤ (X : ℝ)+1-((X-L : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLX]
    nlinarith only [hll, mul_nonneg hd.le (sub_nonneg.mpr hxr)]
  have hsizeR : (d/4)*(((X+L : ℕ) : ℝ)+1) ≤
      ((X+L : ℕ) : ℝ)+1-(X : ℝ) := by
    push_cast
    have hh := mul_le_mul_of_nonneg_left hLhalf hd.le
    nlinarith only [hll, hh, mul_nonneg hd.le (sub_nonneg.mpr hxr)]
  obtain ⟨A, hAlo, hAhi, hAgood⟩ := hJ (X-L) X hXJ (Nat.sub_le _ _) hsizeL
  obtain ⟨B, hBlo, hBhi, hBgood⟩ := hJ X (X+L) (hXJ.trans (by omega))
    (by omega) hsizeR
  have hAr : ((X-L : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAlo
  rw [Nat.cast_sub hLX] at hAr
  have hBr : (B : ℝ) ≤ ((X+L : ℕ) : ℝ) := by exact_mod_cast hBhi
  push_cast at hBr
  have hLδ := hl.trans (mul_le_mul_of_nonneg_right hdd (by positivity : 0 ≤ (X : ℝ)))
  exact ⟨A, by omega, by omega, hAhi, hBlo, by linarith, by linarith, hAgood, hBgood⟩

theorem CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (h : CesaroZero f) :
    RelativeGoodBrackets f :=
  PROPORTIONAL_WINDOW_SMALL_TO_RELATIVE_GOOD_BRACKETS f
    (CESARO_ZERO_TO_PROPORTIONAL_WINDOW_SMALL f hf h)

theorem RELATIVE_GOOD_BRACKETS_TO_ARBITRARILY_LATE_SMALL
    (f : ℕ → ℝ) (h : RelativeGoodBrackets f) :
    IndependentCofinalGramEdges.ArbitrarilyLateSmall f := by
  intro ε hε K
  obtain ⟨R, hR⟩ := h ε hε 1 zero_lt_one K
  obtain ⟨A, B, hK, _, _, _, _, _, ha, _⟩ := hR R le_rfl
  exact ⟨A, hK, ha⟩

#print axioms PREFIX_MEAN_GE_WINDOW_FLOOR
#print axioms CESARO_ZERO_TO_PROPORTIONAL_WINDOW_SMALL
#print axioms CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS

end MasterPackage.IndependentCesaroWindowEdges
