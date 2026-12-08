import MasterPackage.IndependentGoodCutoffAbel_uncompiled
import MasterPackage.IndependentDensityOneDiagonal_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentSubsqrtGramDensity

open IndependentDensityOneDiagonal IndependentCesaroWindowEdges
open IndependentStatisticalSharpEdges IndependentGoodCutoffAbel

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The stronger quantitative hypothesis sum_{r<=X} f(r)=o(sqrt(X+1))
allows a single diagonal good set whose exceptional prefix count is
eventually at most sqrt(X+1). This supplies the O(sqrt(A)) predecessor
cover needed by the literal boundary-gap Abel theorem. Ordinary Cesaro
zero alone does NOT give this rate.
-/

def subsqrtMean (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (X+1), f r)/Real.sqrt ((X+1 : ℕ) : ℝ)

def SubsqrtZero (f : ℕ → ℝ) : Prop :=
  Tendsto (subsqrtMean f) atTop (𝓝 0)

def badPrefixMass (G : Set ℕ) (X : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (X+1), outsideIndicator G r

def SqrtExceptionalBudget (G : Set ℕ) : Prop :=
  ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
    badPrefixMass G X ≤ Real.sqrt ((X+1 : ℕ) : ℝ)

theorem EXCEPTION_PREFIX_LE_SQRT_OF_SUBSQRT_THRESHOLD
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (ε : ℝ) (hε : 0 < ε)
    (X : ℕ) (h : subsqrtMean f X < ε) :
    (∑ r ∈ Finset.range (X+1), exceptionIndicator f 0 ε r) ≤
      Real.sqrt ((X+1 : ℕ) : ℝ) := by
  have hpt (r : ℕ) : ε*exceptionIndicator f 0 ε r ≤ f r := by
    unfold exceptionIndicator
    split_ifs with he
    · rw [mul_one]
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg (hf r)] at he
    · simpa only [mul_zero] using hf r
  have hs : ε*(∑ r ∈ Finset.range (X+1), exceptionIndicator f 0 ε r) ≤
      ∑ r ∈ Finset.range (X+1), f r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hpt r)
  have hd : 0 < Real.sqrt ((X+1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hh := (div_lt_iff₀ hd).mp h
  have hlt : ε*(∑ r ∈ Finset.range (X+1), exceptionIndicator f 0 ε r) <
      ε*Real.sqrt ((X+1 : ℕ) : ℝ) := hs.trans_lt hh
  exact ((mul_lt_mul_left hε).mp hlt).le

theorem SUBSQRT_ZERO_TO_GOOD_SET_WITH_SQRT_BUDGET
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (h : SubsqrtZero f) :
    ∃ G : Set ℕ, SqrtExceptionalBudget G ∧ VanishesAlong f G := by
  classical
  have hex (k : ℕ) : ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
      subsqrtMean f X < tolerance k := by
    obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) (tolerance k) (tolerance_pos k)
    refine ⟨R, fun X hX => ?_⟩
    have hh := hR X hX
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  choose R hR using hex
  refine ⟨diagonalGood f R, ⟨R 0, ?_⟩, diagonalGood_vanishes f R⟩
  intro X hX
  have h0 : 0 ∈ activeStages R X :=
    (activeStages_mem_iff R X 0).mpr ⟨Nat.zero_le _,hX⟩
  have hne : (activeStages R X).Nonempty := ⟨0,h0⟩
  let m := (activeStages R X).max' hne
  have hm : m ∈ activeStages R X := Finset.max'_mem _ _
  have hRX := ((activeStages_mem_iff R X m).mp hm).2
  have hd : badPrefixMass (diagonalGood f R) X ≤
      ∑ r ∈ Finset.range (X+1), exceptionIndicator f 0 (tolerance m) r := by
    unfold badPrefixMass
    exact Finset.sum_le_sum (fun r hr =>
      DIAGONAL_BAD_PREFIX_DOMINATION f hf R X hne r
        (by have := Finset.mem_range.mp hr; omega))
  exact hd.trans (EXCEPTION_PREFIX_LE_SQRT_OF_SUBSQRT_THRESHOLD
    f hf (tolerance m) (tolerance_pos m) X (hR m X hRX))

theorem SQRT_EXCEPTIONAL_BUDGET_TO_DENSITY_ONE (G : Set ℕ)
    (h : SqrtExceptionalBudget G) : DensityOne G := by
  obtain ⟨R,hR⟩ := h
  have hs : Tendsto (fun X : ℕ => Real.sqrt ((X+1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hi := tendsto_inv_atTop_zero.comp hs
  change Tendsto (prefixMean (outsideIndicator G)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop] at hi ⊢
  intro ε hε
  obtain ⟨J,hJ⟩ := hi ε hε
  refine ⟨max R J, ?_⟩
  intro X hX
  have hden : 0 < ((X+1 : ℕ) : ℝ) := by positivity
  have hs0 : 0 < Real.sqrt ((X+1 : ℕ) : ℝ) := Real.sqrt_pos.2 hden
  have hsq := Real.sq_sqrt hden.le
  have hb : prefixMean (outsideIndicator G) X ≤
      (Real.sqrt ((X+1 : ℕ) : ℝ))⁻¹ := by
    unfold prefixMean
    have hbound := hR X ((le_max_left R J).trans hX)
    unfold badPrefixMass at hbound
    have heq : (X : ℝ)+1 = (Real.sqrt ((X+1 : ℕ) : ℝ))^2 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hsq.symm
    rw [heq]
    calc
      _ ≤ Real.sqrt ((X+1 : ℕ) : ℝ) /
          (Real.sqrt ((X+1 : ℕ) : ℝ))^2 :=
        div_le_div_of_nonneg_right hbound (sq_nonneg _)
      _ = _ := by field_simp [hs0.ne'] <;> ring
  have hh := hJ X ((le_max_right R J).trans hX)
  change dist (Real.sqrt ((X+1 : ℕ) : ℝ))⁻¹ 0 < ε at hh
  rw [Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr hs0)] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (prefixMean_nonneg _ (outsideIndicator_nonneg G) X)]
  exact hb.trans_lt hh

/-- All sufficiently late windows of length floor(sqrt(X+1))+1
contain a good cutoff. This is a counting argument, not a prime gap claim. -/
theorem SQRT_EXCEPTIONAL_BUDGET_TO_PREDECESSOR_COVER
    (G : Set ℕ) (h : SqrtExceptionalBudget G) : SqrtPredecessorCover G := by
  classical
  obtain ⟨R,hR⟩ := h
  refine ⟨2,by norm_num, ?_⟩
  intro J
  refine ⟨max R (max 16 (2*(J+1))), ?_⟩
  intro X hX
  have hRX := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_left 16 _).trans ((le_max_right _ _).trans hX)
  have hXJ : 2*(J+1) ≤ X :=
    (le_max_right 16 _).trans ((le_max_right _ _).trans hX)
  let s : ℝ := Real.sqrt ((X+1 : ℕ) : ℝ)
  let L : ℕ := Nat.floor s
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hXreal : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hshalf : s ≤ (X : ℝ)/2 := by
    have hsq : ((X+1 : ℕ) : ℝ) ≤ ((X : ℝ)/2)^2 := by
      push_cast
      nlinarith only [hXreal, mul_nonneg (show 0 ≤ (X : ℝ)-16 by linarith)
        (show 0 ≤ (X : ℝ)+12 by linarith)]
    have hh := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (X : ℝ)/2)] at hh
  have hL : (L : ℝ) ≤ s := Nat.floor_le hs0
  have hLplus : s < (L : ℝ)+1 := Nat.lt_floor_add_one s
  have hLX : L ≤ X := by exact_mod_cast (show (L : ℝ) ≤ X by linarith)
  have hleft : J ≤ X-L := by
    have hreal : 2*((J : ℝ)+1) ≤ (X : ℝ) := by exact_mod_cast hXJ
    have hh : (J : ℝ) ≤ ((X-L : ℕ) : ℝ) := by
      rw [Nat.cast_sub hLX]
      linarith
    exact_mod_cast hh
  have hhit : ∃ A : ℕ, A ∈ G ∧ X-L ≤ A ∧ A ≤ X := by
    by_contra hn
    have hbad : ∀ n ∈ Finset.Icc (X-L) X, outsideIndicator G n = 1 := by
      intro n hn'
      have hnmem : n ∉ G := by
        intro hg
        exact hn ⟨n,hg,(Finset.mem_Icc.mp hn').1,(Finset.mem_Icc.mp hn').2⟩
      simp [outsideIndicator,hnmem]
    have hsub : Finset.Icc (X-L) X ⊆ Finset.range (X+1) := by
      intro n hn'
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn').2; omega)
    have hcount : (∑ n ∈ Finset.Icc (X-L) X, outsideIndicator G n) = (L : ℝ)+1 := by
      rw [Finset.sum_congr rfl hbad,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one]
      rw [show X+1-(X-L) = L+1 by omega,Nat.cast_add,Nat.cast_one]
    have hmass := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => outsideIndicator_nonneg G n)
    rw [hcount] at hmass
    have hbound := hR X hRX
    change badPrefixMass G X ≤ s at hbound
    change (L : ℝ)+1 ≤ badPrefixMass G X at hmass
    linarith only [hmass,hbound,hLplus]
  obtain ⟨A,hAg,hAlo,hAhi⟩ := hhit
  have hAr : ((X-L : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAlo
  rw [Nat.cast_sub hLX] at hAr
  have hAhalf : (X : ℝ)/2 ≤ (A : ℝ) := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by linarith
  have hsA : s ≤ 2*Real.sqrt (A : ℝ) := by
    have hc : ((X+1 : ℕ) : ℝ) ≤ 4*(A : ℝ) := by push_cast; linarith
    have hh := Real.sqrt_le_sqrt hc
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at hh
    exact hh
  exact ⟨A,hAg,hleft.trans hAlo,hAhi,by linarith only [hAr,hL,hsA]⟩

theorem SUBSQRT_ZERO_TO_DENSE_GOOD_COVER
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (h : SubsqrtZero f) :
    ∃ G : Set ℕ, DensityOne G ∧ SqrtPredecessorCover G ∧ VanishesAlong f G := by
  obtain ⟨G,hB,hv⟩ := SUBSQRT_ZERO_TO_GOOD_SET_WITH_SQRT_BUDGET f hf h
  exact ⟨G,SQRT_EXCEPTIONAL_BUDGET_TO_DENSITY_ONE G hB,
    SQRT_EXCEPTIONAL_BUDGET_TO_PREDECESSOR_COVER G hB,hv⟩

#print axioms SUBSQRT_ZERO_TO_GOOD_SET_WITH_SQRT_BUDGET
#print axioms SQRT_EXCEPTIONAL_BUDGET_TO_PREDECESSOR_COVER
#print axioms SUBSQRT_ZERO_TO_DENSE_GOOD_COVER

end MasterPackage.IndependentSubsqrtGramDensity
