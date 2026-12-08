import MasterPackage.WeilWheelSixFiniteFourierV38_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilWheelThirtyProjectionV38

open WeilTwoPointGramV36
open WeilWheelSixCovarianceV37
open WeilWheelSixSharpFrontierV37
open AttackOnTPC.TraceReceiver
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge

attribute [local instance] Classical.propDecidable

/-!
# V38: residue-projected wheel covariance at modulus 30

Condition the wheel-six sample on the next prime modulus 5.
The two prohibited residues are r=0 (left) and r=3 (right).
The remaining one-point prime-log means are 30/phi(30)=15/4.

Thus the known projected pair mass is
  (1/5) * 3 * (15/4)^2 = 135/16.
The two excluded residue means are supplied by elementary arithmetic;
only the nonexcluded fixed-progression PNT means are explicit inputs.

The residual is the mean of the centered within-residue products.
Finite block reindexing and the centering expansion are exact.
One-point convergence makes the linear residual corrections vanish.

A cofinal strict lower margin above -135/16 suffices for TPC.
This threshold is for the NEW within-residue residual, not the old
wheel-six covariance. It does not assert an improvement in the
difficulty of the unknown correlation estimate.

Prepared uncompiled source. No new axiom declarations.
-/

/-- Partition a complete finite sample into q consecutive blocks. -/
theorem sum_range_blocks (f : ℕ → ℝ) (q M : ℕ) :
    (∑ m ∈ Finset.range (q*M), f m) =
      ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range q, f (q*j+r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Mean across residue classes, each having the same number of observations. -/
def residueMean (q : ℕ) (f : ℕ → ℝ) (r N : ℕ) : ℝ :=
  cellMean (fun j => f (q*j+r)) N

def residueAverage (q : ℕ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ Finset.range q, residueMean q f r N)/(q : ℝ)

theorem residueAverage_eq_cellMean
    (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) (N : ℕ) :
    residueAverage q f N = cellMean f (q*(N+1)-1) := by
  have hM : 0 < q*(N+1) := Nat.mul_pos hq (by omega)
  have he : q*(N+1)-1+1 = q*(N+1) := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hNR : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold residueAverage residueMean cellMean
  rw [he, sum_range_blocks f q (N+1)]
  rw [Finset.sum_comm]
  rw [← Finset.sum_div]
  push_cast
  field_simp [hqR, hNR] <;> ring

/-- Linear operations on the finite real sample mean. -/
theorem mean_add (f g : ℕ → ℝ) (N : ℕ) :
    cellMean (fun m => f m+g m) N = cellMean f N+cellMean g N := by
  unfold cellMean
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sub (f g : ℕ → ℝ) (N : ℕ) :
    cellMean (fun m => f m-g m) N = cellMean f N-cellMean g N := by
  unfold cellMean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_const_mul (c : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    cellMean (fun m => c*f m) N = c*cellMean f N := by
  unfold cellMean
  rw [← Finset.mul_sum]
  ring

theorem mean_const (c : ℝ) (N : ℕ) :
    cellMean (fun _ => c) N = c := by
  have h : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold cellMean
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [h]

/-- Exact general two-constant centering in one residue class. -/
theorem mean_centered_product (a b : ℕ → ℝ) (α β : ℝ) (N : ℕ) :
    cellMean (fun m => (a m-α)*(b m-β)) N =
      cellMean (fun m => a m*b m) N -
        β*cellMean a N - α*cellMean b N + α*β := by
  have h : (fun m => (a m-α)*(b m-β)) =
      (fun m => a m*b m-β*a m-α*b m+α*β) := by
    funext m
    ring
  rw [h, mean_add, mean_sub, mean_sub, mean_const_mul,
    mean_const_mul, mean_const]

/-- Projected first moments at each residue. -/
def ResidueFirstMoments (q : ℕ) (a b : ℕ → ℝ)
    (α β : ℕ → ℝ) : Prop :=
  ∀ r ∈ Finset.range q,
    Tendsto (residueMean q a r) atTop (𝓝 (α r)) ∧
    Tendsto (residueMean q b r) atTop (𝓝 (β r))

def localProjectionMass (q : ℕ) (α β : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range q, α r*β r)/(q : ℝ)

def localResidual (q : ℕ) (a b : ℕ → ℝ)
    (α β : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ Finset.range q,
    cellMean (fun j => (a (q*j+r)-α r)*(b (q*j+r)-β r)) N)/(q : ℝ)

def residueLinearError (q : ℕ) (a b : ℕ → ℝ)
    (α β : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ Finset.range q,
    (β r*(residueMean q a r N-α r) +
      α r*(residueMean q b r N-β r)))/(q : ℝ)

theorem RESIDUE_PROJECTION_EXACT
    (q : ℕ) (hq : 0 < q) (a b α β : ℕ → ℝ) (N : ℕ) :
    cellMean (fun m => a m*b m) (q*(N+1)-1) =
      localProjectionMass q α β +
        localResidual q a b α β N +
        residueLinearError q a b α β N := by
  rw [← residueAverage_eq_cellMean q hq (fun m => a m*b m) N]
  unfold residueAverage localProjectionMass localResidual residueLinearError
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have h := mean_centered_product
    (fun j => a (q*j+r)) (fun j => b (q*j+r)) (α r) (β r) N
  unfold residueMean
  linarith only [h]

/-- All linear correction terms vanish using just the separate means. -/
theorem RESIDUE_LINEAR_ERROR_TENDS_ZERO
    (q : ℕ) (a b α β : ℕ → ℝ)
    (h : ResidueFirstMoments q a b α β) :
    Tendsto (residueLinearError q a b α β) atTop (𝓝 0) := by
  have hs : Tendsto (fun N => ∑ r ∈ Finset.range q,
      (β r*(residueMean q a r N-α r) +
        α r*(residueMean q b r N-β r))) atTop
      (𝓝 (∑ _r ∈ Finset.range q, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro r hr
    have ha := ((h r hr).1.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => α r) atTop (𝓝 (α r)))).const_mul (β r)
    have hb := ((h r hr).2.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => β r) atTop (𝓝 (β r)))).const_mul (α r)
    simpa only [sub_self, mul_zero, add_zero] using ha.add hb
  unfold residueLinearError
  simpa only [Finset.sum_const_zero, zero_div] using hs.div_const (q : ℝ)

theorem RESIDUE_PROJECTION_ERROR_TENDS_ZERO
    (q : ℕ) (hq : 0 < q) (a b α β : ℕ → ℝ)
    (h : ResidueFirstMoments q a b α β) :
    Tendsto (fun N => cellMean (fun m => a m*b m) (q*(N+1)-1) -
      (localProjectionMass q α β+localResidual q a b α β N))
      atTop (𝓝 0) := by
  have he : (fun N => cellMean (fun m => a m*b m) (q*(N+1)-1) -
      (localProjectionMass q α β+localResidual q a b α β N)) =
      residueLinearError q a b α β := by
    funext N
    rw [RESIDUE_PROJECTION_EXACT q hq a b α β N]
    ring
  rw [he]
  exact RESIDUE_LINEAR_ERROR_TENDS_ZERO q a b α β h

/-- For q=5 the only prohibited left/right residues are 0 and 3. -/
def leftModelFive (r : ℕ) : ℝ := if r=0 then 0 else 15/4

def rightModelFive (r : ℕ) : ℝ := if r=3 then 0 else 15/4

theorem WHEEL_THIRTY_LOCAL_PROJECTION_MASS :
    localProjectionMass 5 leftModelFive rightModelFive = 135/16 := by
  norm_num [localProjectionMass, leftModelFive, rightModelFive,
    Finset.sum_range_succ]

/-- Excluded left residue contains only the isolated prime 5. -/
theorem excluded_left_cell
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (j : ℕ) :
    leftCell A (5*j+0) = if j=0 then Real.log 5 else 0 := by
  unfold leftCell
  rw [primeOnlyReadout_eq A hA]
  by_cases hj : j=0
  · subst j
    norm_num [Nat.prime_five]
  · have hnot : ¬ (6*(5*j+0)+5).Prime := by
      intro hp
      have hd : 5 ∣ 6*(5*j+0)+5 := ⟨6*j+1, by omega⟩
      rcases (Nat.dvd_prime hp).mp hd with hh | hh
      · omega
      · omega
    rw [if_neg hnot, if_neg hj]

/-- Excluded right residue is identically composite. -/
theorem excluded_right_cell
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (j : ℕ) :
    rightCell A (5*j+3) = 0 := by
  unfold rightCell
  rw [primeOnlyReadout_eq A hA]
  have hnot : ¬ (6*(5*j+3)+7).Prime := by
    intro hp
    have hd : 5 ∣ 6*(5*j+3)+7 := ⟨6*j+5, by omega⟩
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · omega
    · omega
  rw [if_neg hnot]

theorem excluded_left_mean_tends_zero
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    Tendsto (residueMean 5 (leftCell A) 0) atTop (𝓝 0) := by
  have he : residueMean 5 (leftCell A) 0 =
      fun N => Real.log 5/((N+1 : ℕ) : ℝ) := by
    funext N
    unfold residueMean cellMean
    simp_rw [excluded_left_cell A hA]
    have hs : (∑ j ∈ Finset.range (N+1),
        if j=0 then Real.log 5 else 0) = Real.log 5 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hs]
  rw [he]
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun N : ℕ => 1/((N : ℝ)+1)) atTop (𝓝 0)).const_mul
      (Real.log 5)
  simpa [Nat.cast_add, div_eq_mul_inv, mul_zero] using h

theorem excluded_right_mean_tends_zero
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    Tendsto (residueMean 5 (rightCell A) 3) atTop (𝓝 0) := by
  have he : residueMean 5 (rightCell A) 3 = fun _ => 0 := by
    funext N
    simp [residueMean, cellMean, excluded_right_cell A hA]
  rw [he]
  exact tendsto_const_nhds

/-- Only the nonexcluded PNT in the fixed progressions modulo 30 is
    retained as a classical analytic premise. -/
structure WheelThirtyReducedMeans (A : ℕ → ℝ) : Prop where
  left :
    ∀ r ∈ Finset.range 5, r ≠ 0 →
      Tendsto (residueMean 5 (leftCell A) r) atTop (𝓝 (15/4 : ℝ))
  right :
    ∀ r ∈ Finset.range 5, r ≠ 3 →
      Tendsto (residueMean 5 (rightCell A) r) atTop (𝓝 (15/4 : ℝ))

theorem wheelThirty_full_means
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (h : WheelThirtyReducedMeans A) :
    ResidueFirstMoments 5 (leftCell A) (rightCell A)
      leftModelFive rightModelFive := by
  intro r hr
  constructor
  · by_cases he : r=0
    · subst r
      simpa [leftModelFive] using excluded_left_mean_tends_zero A hA
    · simpa [leftModelFive, he] using h.left r hr he
  · by_cases he : r=3
    · subst r
      simpa [rightModelFive] using excluded_right_mean_tends_zero A hA
    · simpa [rightModelFive, he] using h.right r hr he

def wheelThirtyResidual (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  localResidual 5 (leftCell A) (rightCell A)
    leftModelFive rightModelFive N

/-- Exact known baseline and asymptotically vanishing linear error. -/
theorem WHEEL_THIRTY_RESIDUAL_IDENTIFICATION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelThirtyReducedMeans A) :
    Tendsto (fun N => wheelProductMean A (5*(N+1)-1) -
      (135/16+wheelThirtyResidual A N)) atTop (𝓝 0) := by
  have h := RESIDUE_PROJECTION_ERROR_TENDS_ZERO 5 (by decide)
    (leftCell A) (rightCell A) leftModelFive rightModelFive
    (wheelThirty_full_means A hA hMeans)
  simpa only [WHEEL_THIRTY_LOCAL_PROJECTION_MASS,
    wheelProductMean, wheelThirtyResidual] using h

/-- Cofinal strict lower bound on the new within-residue covariance. -/
def WheelThirtyResidualMargin (A : ℕ → ℝ) : Prop :=
  CofinalPositive (fun N => 135/16+wheelThirtyResidual A N)

theorem WHEEL_THIRTY_RESIDUAL_MARGIN_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelThirtyReducedMeans A)
    (h : WheelThirtyResidualMargin A) :
    AttackOnTPC.TwinPrimeConjecture := by
  have herr := WHEEL_THIRTY_RESIDUAL_IDENTIFICATION A hA hMeans
  have hp : CofinalPositive (fun N => wheelProductMean A (5*(N+1)-1)) := by
    apply cofinalPositive_of_vanishing_difference h
    simpa only [neg_sub, neg_zero] using herr.neg
  have hprod : CofinalPositive (wheelProductMean A) := by
    obtain ⟨c, hc, hco⟩ := hp
    refine ⟨c, hc, ?_⟩
    intro R
    obtain ⟨N, hN, hNp, hmass⟩ := hco R
    exact ⟨5*(N+1)-1, by omega, by omega, hmass⟩
  exact PRIME_LOG_MARGIN_TO_TPC A hA
    (wheelProductMargin_to_primeLogMargin A hA hprod)

theorem WEIL_WHEEL_THIRTY_RESIDUAL_MARGIN_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hMeans : WheelThirtyReducedMeans weilReadout)
    (h : WheelThirtyResidualMargin weilReadout) :
    AttackOnTPC.TwinPrimeConjecture :=
  WHEEL_THIRTY_RESIDUAL_MARGIN_TO_TPC weilReadout
    (WEIL_EXACT_RATIO_READOUT hW hRH) hMeans h

end MasterPackage.WeilWheelThirtyProjectionV38

#print axioms MasterPackage.WeilWheelThirtyProjectionV38.sum_range_blocks
#print axioms MasterPackage.WeilWheelThirtyProjectionV38.RESIDUE_PROJECTION_EXACT
#print axioms MasterPackage.WeilWheelThirtyProjectionV38.RESIDUE_PROJECTION_ERROR_TENDS_ZERO
#print axioms MasterPackage.WeilWheelThirtyProjectionV38.WHEEL_THIRTY_LOCAL_PROJECTION_MASS
#print axioms MasterPackage.WeilWheelThirtyProjectionV38.wheelThirty_full_means
#print axioms MasterPackage.WeilWheelThirtyProjectionV38.WEIL_WHEEL_THIRTY_RESIDUAL_MARGIN_TO_TPC
