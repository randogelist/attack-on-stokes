import MasterPackage.WeilWheelThirtyProjectionV38_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WheelFirstMomentObstructionV40

open WeilWheelSixCovarianceV37
open WeilWheelThirtyProjectionV38

/-!
# V40: exact countermodel for arbitrary finite residue first moments

For any prescribed nonnegative residue means alpha and beta at q,
put the whole left mass in alternate q-blocks and the whole right mass
in the intervening blocks, doubling their amplitudes.

Every fixed residue has its prescribed first moments, while the
pointwise products vanish identically. Thus the local projected
positive baseline and nonnegative Gram geometry alone cannot prove
a positive product margin.

These are non-arithmetic models; they are not counterexamples to
exact Mangoldt reconstruction or the full AHVRPNT hypothesis.
Prepared uncompiled source.
-/

def splitLeft (q : ℕ) (α : ℕ → ℝ) (m : ℕ) : ℝ :=
  if (m/q)%2=0 then 2*α (m%q) else 0

def splitRight (q : ℕ) (β : ℕ → ℝ) (m : ℕ) : ℝ :=
  if (m/q)%2=0 then 0 else 2*β (m%q)

theorem split_nonnegative (q : ℕ) (α β : ℕ → ℝ)
    (hα : ∀ r, 0 ≤ α r) (hβ : ∀ r, 0 ≤ β r) (m : ℕ) :
    0 ≤ splitLeft q α m ∧ 0 ≤ splitRight q β m := by
  unfold splitLeft splitRight
  by_cases h : (m/q)%2=0
  · rw [if_pos h,if_pos h]
    exact ⟨mul_nonneg (by norm_num) (hα _),le_rfl⟩
  · rw [if_neg h,if_neg h]
    exact ⟨le_rfl,mul_nonneg (by norm_num) (hβ _)⟩

theorem split_pointwise_disjoint (q : ℕ) (α β : ℕ → ℝ) (m : ℕ) :
    splitLeft q α m*splitRight q β m = 0 := by
  unfold splitLeft splitRight
  split_ifs <;> ring

theorem block_div_mod (q j r : ℕ) (hq : 0 < q) (hr : r < q) :
    (q*j+r)/q = j ∧ (q*j+r)%q = r := by
  constructor
  · rw [Nat.mul_comm q j,Nat.mul_add_div hq,Nat.div_eq_of_lt hr,add_zero]
  · rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]

theorem splitLeft_on_residue (q : ℕ) (α : ℕ → ℝ)
    (hq : 0 < q) (r j : ℕ) (hr : r<q) :
    splitLeft q α (q*j+r) = if j%2=0 then 2*α r else 0 := by
  have h := block_div_mod q j r hq hr
  simp only [splitLeft,h.1,h.2]

theorem splitRight_on_residue (q : ℕ) (β : ℕ → ℝ)
    (hq : 0 < q) (r j : ℕ) (hr : r<q) :
    splitRight q β (q*j+r) = if j%2=0 then 0 else 2*β r := by
  have h := block_div_mod q j r hq hr
  simp only [splitRight,h.1,h.2]

/-- Every pair of consecutive samples contributes exactly twice c. -/
theorem sum_paired_blocks (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ j, f (2*j)+f (2*j+1)=2*c) (k : ℕ) :
    (∑ j ∈ Finset.range (2*k), f j) = 2*(k : ℝ)*c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega,
      Finset.sum_range_succ,Finset.sum_range_succ,ih,Nat.cast_succ]
    linarith only [h k]

/-- For such a bounded alternating sequence, the full sequence of means
    tends to c, not only its even-length subsequence. -/
theorem paired_cellMean_tendsto (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ j, f (2*j)+f (2*j+1)=2*c)
    (hbound : ∀ j, |f (2*j)-c| ≤ |c|) :
    Tendsto (cellMean f) atTop (𝓝 c) := by
  have hErr (N : ℕ) : |cellMean f N-c| ≤ |c|/((N+1 : ℕ) : ℝ) := by
    let k := (N+1)/2
    have hden : 0 < ((N+1 : ℕ) : ℝ) := by positivity
    have hs := sum_paired_blocks f c h k
    by_cases he : (N+1)%2=0
    · have hsize : N+1 = 2*k := by dsimp [k]; omega
      have heq : cellMean f N = c := by
        unfold cellMean
        rw [hsize,hs]
        push_cast
        have hne : (k : ℝ) ≠ 0 := by
          exact_mod_cast (show k ≠ 0 by omega)
        field_simp [hne] <;> ring
      rw [heq,sub_self,abs_zero]
      positivity
    · have hsize : N+1 = 2*k+1 := by dsimp [k]; omega
      have hEq : cellMean f N-c = (f (2*k)-c)/((N+1 : ℕ) : ℝ) := by
        unfold cellMean
        rw [hsize,Finset.sum_range_succ,hs]
        push_cast
        field_simp [show 2*(k : ℝ)+1 ≠ 0 by positivity] <;> ring
      rw [hEq,abs_div,abs_of_pos hden]
      exact div_le_div_of_nonneg_right (hbound k) hden.le
  have hlim : Tendsto (fun N : ℕ => |c|/((N+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ => 1/((N : ℝ)+1)) atTop (𝓝 0)).const_mul |c|
    simpa [Nat.cast_add,div_eq_mul_inv,mul_zero] using hh
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨K,hK⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨K,?_⟩
  intro N hN
  have he := hK N hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at he
  rw [Real.dist_eq]
  exact (hErr N).trans_lt he

theorem split_residue_first_moments (q : ℕ) (hq : 0 < q)
    (α β : ℕ → ℝ) :
    ResidueFirstMoments q (splitLeft q α) (splitRight q β) α β := by
  intro r hr
  have hr' := Finset.mem_range.mp hr
  constructor
  · unfold residueMean
    apply paired_cellMean_tendsto
    · intro j
      rw [splitLeft_on_residue q α hq r (2*j) hr',
        splitLeft_on_residue q α hq r (2*j+1) hr']
      simp [show (2*j)%2=0 by omega,show (2*j+1)%2≠0 by omega]
    · intro j
      rw [splitLeft_on_residue q α hq r (2*j) hr']
      simp [show (2*j)%2=0 by omega,show 2*α r-α r=α r by ring]
  · unfold residueMean
    apply paired_cellMean_tendsto
    · intro j
      rw [splitRight_on_residue q β hq r (2*j) hr',
        splitRight_on_residue q β hq r (2*j+1) hr']
      simp [show (2*j)%2=0 by omega,show (2*j+1)%2≠0 by omega]
    · intro j
      rw [splitRight_on_residue q β hq r (2*j) hr']
      simp [show (2*j)%2=0 by omega]

/-- This finite-wheel model has every prescribed first moment but zero
    pair mass at every cutoff, including the largest diagonal cutoffs. -/
theorem ARBITRARY_RESIDUE_MEANS_WITH_ZERO_PAIR_MASS
    (q : ℕ) (hq : 0 < q) (α β : ℕ → ℝ)
    (hα : ∀ r, 0 ≤ α r) (hβ : ∀ r, 0 ≤ β r) :
    ∃ a b : ℕ → ℝ,
      (∀ m, 0 ≤ a m ∧ 0 ≤ b m) ∧
      ResidueFirstMoments q a b α β ∧
      (∀ N, cellMean (fun m => a m*b m) N = 0) := by
  refine ⟨splitLeft q α,splitRight q β,
    split_nonnegative q α β hα hβ,split_residue_first_moments q hq α β,?_⟩
  intro N
  unfold cellMean
  simp only [split_pointwise_disjoint,Finset.sum_const_zero,zero_div]

end MasterPackage.WheelFirstMomentObstructionV40

#print axioms MasterPackage.WheelFirstMomentObstructionV40.paired_cellMean_tendsto
#print axioms MasterPackage.WheelFirstMomentObstructionV40.split_residue_first_moments
#print axioms MasterPackage.WheelFirstMomentObstructionV40.ARBITRARY_RESIDUE_MEANS_WITH_ZERO_PAIR_MASS
