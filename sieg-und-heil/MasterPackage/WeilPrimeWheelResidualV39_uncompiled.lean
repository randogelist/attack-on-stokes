import MasterPackage.WeilPrimeWheelBaselineV39_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilPrimeWheelResidualV39

open LiteralPairGramV35
open WeilTwoPointGramV36
open WeilTwoPointMarginAtlasV36
open WeilWheelSixCovarianceV37
open WeilWheelSixSharpFrontierV37
open WeilWheelThirtyProjectionV38
open WeilPrimeWheelBaselineV39
open AttackOnTPC.TraceReceiver
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge

attribute [local instance] Classical.propDecidable

/-!
# V39: actual arithmetic receiving theorem for an arbitrary finite prime wheel

Use a(n)=theta_A(n), b(n)=theta_A(n+2) on the full integer sample.
At each fixed modulus W the nonreduced residue means tend to zero by
elementary arithmetic. The only first-moment premises are the classical
PNT limits on reduced residue classes.

The exact finite projected baseline is supplied by the preceding CRT
module. The remaining residual is the centered within-residue product.
A strict positive cofinal margin above the negative baseline suffices
for TPC. A diagonal of growing wheels can be chosen to have vanishing
first-moment error, using fixed-modulus limits one at a time; this does
NOT bound the residual along that diagonal.

No uniform PNT for growing moduli, no rate of diagonal selection and no
two-point cancellation estimate is asserted. Uncompiled source candidate.
-/

def fullLeft (A : ℕ → ℝ) : ℕ → ℝ := primeOnlyReadout A

def fullRight (A : ℕ → ℝ) (n : ℕ) : ℝ := primeOnlyReadout A (n+2)

/-- A finite initial segment is negligible in a normalized cell mean. -/
theorem cellMean_tends_zero_of_eventually_zero
    (f : ℕ → ℝ) (R : ℕ) (h : ∀ n : ℕ, R ≤ n → f n = 0) :
    Tendsto (cellMean f) atTop (𝓝 0) := by
  let C := ∑ n ∈ Finset.range R, f n
  have he : cellMean f =ᶠ[atTop]
      (fun N => C/((N+1 : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop R] with N hN
    have hs : Finset.range R ⊆ Finset.range (N+1) :=
      Finset.range_mono (by omega)
    have hsum : (∑ n ∈ Finset.range R, f n) =
        ∑ n ∈ Finset.range (N+1), f n := by
      apply Finset.sum_subset hs
      intro n _ hn
      apply h
      by_contra hlt
      exact hn (Finset.mem_range.mpr (by omega))
    unfold cellMean
    rw [← hsum] <;> rfl
  have hlim : Tendsto (fun N : ℕ => C/((N+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ => 1/((N : ℝ)+1)) atTop (𝓝 0)).const_mul C
    simpa [Nat.cast_add,div_eq_mul_inv,mul_zero] using hh
  exact hlim.congr' he.symm

/-- A nonreduced residue contains no prime once the progression value exceeds W. -/
theorem nonreduced_progression_not_prime
    (W r j : ℕ) (hW : 0 < W) (h : ¬ Nat.Coprime r W) (hj : 2 ≤ j) :
    ¬ (W*j+r).Prime := by
  intro hp
  have hn : ¬ Nat.Coprime (W*j+r) W := by
    intro hc
    exact h ((Nat.coprime_mul_left_add_left r W j).mp hc)
  have hd : W*j+r ∣ W := hp.dvd_iff_not_coprime.mpr hn
  have hle := Nat.le_of_dvd hW hd
  have hmul := Nat.mul_le_mul_left W hj
  omega

theorem excluded_left_residue_mean
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (W r : ℕ) (hW : 0 < W) (h : ¬ Nat.Coprime r W) :
    Tendsto (residueMean W (fullLeft A) r) atTop (𝓝 0) := by
  apply cellMean_tends_zero_of_eventually_zero _ 2
  intro j hj
  unfold fullLeft
  rw [primeOnlyReadout_eq A hA, if_neg (nonreduced_progression_not_prime W r j hW h hj)]

theorem excluded_right_residue_mean
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (W r : ℕ) (hW : 0 < W) (h : ¬ Nat.Coprime (r+2) W) :
    Tendsto (residueMean W (fullRight A) r) atTop (𝓝 0) := by
  apply cellMean_tends_zero_of_eventually_zero _ 2
  intro j hj
  unfold fullRight
  rw [show W*j+r+2 = W*j+(r+2) by omega,
    primeOnlyReadout_eq A hA,
    if_neg (nonreduced_progression_not_prime W (r+2) j hW h hj)]

/-- Classical PNT in the two fixed reduced progressions, kept as a literal
    premise. Nonreduced means are not assumed. -/
structure PrimeWheelReducedMeans (A : ℕ → ℝ) (W : ℕ) : Prop where
  left :
    ∀ r ∈ Finset.range W, Nat.Coprime r W →
      Tendsto (residueMean W (fullLeft A) r) atTop
        (𝓝 ((W : ℝ)/(W.totient : ℝ)))
  right :
    ∀ r ∈ Finset.range W, Nat.Coprime (r+2) W →
      Tendsto (residueMean W (fullRight A) r) atTop
        (𝓝 ((W : ℝ)/(W.totient : ℝ)))

theorem primeWheel_full_means
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (W : ℕ) (hW : 0 < W) (h : PrimeWheelReducedMeans A W) :
    ResidueFirstMoments W (fullLeft A) (fullRight A)
      (leftWheelModel W) (rightWheelModel W) := by
  intro r hr
  constructor
  · by_cases hc : Nat.Coprime r W
    · simpa [leftWheelModel,hc] using h.left r hr hc
    · simpa [leftWheelModel,hc] using excluded_left_residue_mean A hA W r hW hc
  · by_cases hc : Nat.Coprime (r+2) W
    · simpa [rightWheelModel,hc] using h.right r hr hc
    · simpa [rightWheelModel,hc] using excluded_right_residue_mean A hA W r hW hc

def fullProductMean (A : ℕ → ℝ) (X : ℕ) : ℝ :=
  cellMean (fun n => fullLeft A n*fullRight A n) X

def fullWheelResidual (A : ℕ → ℝ) (W N : ℕ) : ℝ :=
  localResidual W (fullLeft A) (fullRight A)
    (leftWheelModel W) (rightWheelModel W) N

def fullWheelCutoff (W N : ℕ) : ℕ := W*(N+1)-1

theorem fullWheelCutoff_ge (W N : ℕ) (hW : 0 < W) :
    N ≤ fullWheelCutoff W N := by
  have hmul := Nat.mul_le_mul_right (N+1) (show 1 ≤ W by omega)
  simp only [one_mul] at hmul
  unfold fullWheelCutoff
  omega

/-- Inclusive starts 0,...,X and 1,...,X give the same log mass;
    the zero term vanishes. The mean is normalized by X+1. -/
theorem FULL_PRODUCT_MEAN_EQ_LITERAL_LOG_MASS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (X : ℕ) :
    fullProductMean A X = pairPrimeLogMass 2 X / ((X+1 : ℕ) : ℝ) := by
  classical
  have hs : Finset.range (X+1) = insert 0 (Finset.Icc 1 X) := by
    ext n
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  unfold fullProductMean cellMean fullLeft fullRight
  simp_rw [primeOnly_pair_eq A hA]
  rw [hs,Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 X)]
  simp [pairPrimeLogMass,pairPrimeAt,Nat.not_prime_zero]

/-- Fixed modulus: the first-moment correction tends to zero. -/
theorem PRIME_WHEEL_PROJECTION_ERROR_TENDS_ZERO
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (W : ℕ) (hW : 0 < W) (hMeans : PrimeWheelReducedMeans A W) :
    Tendsto (fun N => fullProductMean A (fullWheelCutoff W N) -
      (primeWheelBaseline W+fullWheelResidual A W N)) atTop (𝓝 0) := by
  have h := RESIDUE_PROJECTION_ERROR_TENDS_ZERO W hW
    (fullLeft A) (fullRight A) (leftWheelModel W) (rightWheelModel W)
    (primeWheel_full_means A hA W hW hMeans)
  simpa only [LOCAL_PROJECTION_EQ_PRIME_WHEEL_BASELINE W hW,
    fullProductMean,fullWheelCutoff,fullWheelResidual] using h

/-- An arithmetic positive margin survives the harmless X versus X+1 change. -/
theorem FULL_PRODUCT_MARGIN_TO_PRIME_LOG_MARGIN
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (h : CofinalPositive (fullProductMean A)) :
    CofinalPositive (fun X => pairPrimeLogMass 2 X/(X : ℝ)) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  intro R
  obtain ⟨X,hXR,hXp,hM⟩ := h R
  rw [FULL_PRODUCT_MEAN_EQ_LITERAL_LOG_MASS A hA X] at hM
  have hx : 0 < (X : ℝ) := by exact_mod_cast hXp
  have hxp : 0 < ((X+1 : ℕ) : ℝ) := by positivity
  have hmass := (lt_div_iff₀ hxp).mp hM
  have hle : c*(X : ℝ) ≤ c*((X+1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ X)) hc.le
  exact ⟨X,hXR,hXp,(lt_div_iff₀ hx).2 (hle.trans_lt hmass)⟩

/-- Fixed wheel: the projected baseline plus within-residue residual is
    the sufficient normalized arithmetic margin. -/
theorem PRIME_WHEEL_RESIDUAL_MARGIN_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (W : ℕ) (hW : 0 < W) (hMeans : PrimeWheelReducedMeans A W)
    (h : CofinalPositive (fun N => primeWheelBaseline W+fullWheelResidual A W N)) :
    AttackOnTPC.TwinPrimeConjecture := by
  have herr := PRIME_WHEEL_PROJECTION_ERROR_TENDS_ZERO A hA W hW hMeans
  have hp : CofinalPositive (fun N => fullProductMean A (fullWheelCutoff W N)) := by
    apply cofinalPositive_of_vanishing_difference h
    simpa only [neg_sub,neg_zero] using herr.neg
  have hfull : CofinalPositive (fullProductMean A) := by
    obtain ⟨c,hc,h⟩ := hp
    refine ⟨c,hc,?_⟩
    intro R
    obtain ⟨N,hNR,hNp,hm⟩ := h R
    have hle := fullWheelCutoff_ge W N hW
    exact ⟨fullWheelCutoff W N,hNR.trans hle,hNp.trans_le hle,hm⟩
  exact PRIME_LOG_MARGIN_TO_TPC A hA
    (FULL_PRODUCT_MARGIN_TO_PRIME_LOG_MARGIN A hA hfull)

theorem WEIL_PRIME_WHEEL_RESIDUAL_MARGIN_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hMeans : PrimeWheelReducedMeans weilReadout (wheelModulus P))
    (h : CofinalPositive (fun N =>
      primeWheelBaseline (wheelModulus P)+
        fullWheelResidual weilReadout (wheelModulus P) N)) :
    AttackOnTPC.TwinPrimeConjecture :=
  PRIME_WHEEL_RESIDUAL_MARGIN_TO_TPC weilReadout
    (WEIL_EXACT_RATIO_READOUT hW hRH) (wheelModulus P)
    (wheelModulus_pos P hP) hMeans h

/-- Without a cofinal twin set the full product mean tends to zero. -/
theorem FULL_PRODUCT_MEAN_TENDS_ZERO_OF_NOT_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hn : ¬ AttackOnTPC.TwinPrimeConjecture) :
    Tendsto (fullProductMean A) atTop (𝓝 0) := by
  classical
  unfold AttackOnTPC.TwinPrimeConjecture at hn
  push_neg at hn
  obtain ⟨R,hR⟩ := hn
  unfold fullProductMean
  apply cellMean_tends_zero_of_eventually_zero _ R
  intro n hn
  unfold fullLeft fullRight
  rw [primeOnly_pair_eq A hA]
  have hnot : ¬ pairPrimeAt 2 n := hR n hn
  rw [if_neg hnot]

theorem fixedWheelCutoff_tendsto_atTop (W : ℕ) (hW : 0 < W) :
    Tendsto (fullWheelCutoff W) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  exact eventually_atTop.2 ⟨R,fun N hN => hN.trans (fullWheelCutoff_ge W N hW)⟩

/-- For every fixed finite wheel the boundary forced by failure of TPC
    is the negative of that wheel's actual baseline. -/
theorem PRIME_WHEEL_RESIDUAL_TENDS_NEG_BASELINE_OF_NOT_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (W : ℕ) (hW : 0 < W) (hMeans : PrimeWheelReducedMeans A W)
    (hn : ¬ AttackOnTPC.TwinPrimeConjecture) :
    Tendsto (fullWheelResidual A W) atTop (𝓝 (-primeWheelBaseline W)) := by
  have hp := (FULL_PRODUCT_MEAN_TENDS_ZERO_OF_NOT_TPC A hA hn).comp
    (fixedWheelCutoff_tendsto_atTop W hW)
  have he := PRIME_WHEEL_PROJECTION_ERROR_TENDS_ZERO A hA W hW hMeans
  have h := (hp.sub he).sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => primeWheelBaseline W) atTop (𝓝 (primeWheelBaseline W)))
  have heq : (fun N => fullProductMean A (fullWheelCutoff W N) -
      (fullProductMean A (fullWheelCutoff W N) -
        (primeWheelBaseline W+fullWheelResidual A W N))-primeWheelBaseline W) =
      fullWheelResidual A W := by
    funext N
    ring
  simpa only [Function.comp_def,heq,sub_self,zero_sub] using h

/-! Growing prime wheels. The diagonal is selected using fixed-modulus
convergence, never by assuming uniform convergence over the moduli. -/

def diagonalWheelError (A : ℕ → ℝ) (J N : ℕ) : ℝ :=
  fullProductMean A (fullWheelCutoff (cutoffWheel J) N) -
    (primeWheelBaseline (cutoffWheel J)+fullWheelResidual A (cutoffWheel J) N)

/-- Fixed-modulus means give a non-effective choice of a diagonal with
    explicit first-moment accuracy at each wheel. No residual bound is supplied. -/
theorem EXISTS_GROWING_WHEEL_DIAGONAL
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : ∀ J : ℕ, PrimeWheelReducedMeans A (cutoffWheel J)) :
    ∃ K : ℕ → ℕ, ∀ J : ℕ, J ≤ K J ∧
      |diagonalWheelError A J (K J)| < 1/((J : ℝ)+1) := by
  classical
  have hExists (J : ℕ) : ∃ N : ℕ, J ≤ N ∧
      |diagonalWheelError A J N| < 1/((J : ℝ)+1) := by
    have h := PRIME_WHEEL_PROJECTION_ERROR_TENDS_ZERO A hA (cutoffWheel J)
      (cutoffWheel_pos J) (hMeans J)
    change Tendsto (diagonalWheelError A J) atTop (𝓝 0) at h
    obtain ⟨N₀,hN₀⟩ := (Metric.tendsto_atTop.mp h) (1/((J : ℝ)+1))
      (by positivity)
    let N := max J N₀
    have hh := hN₀ N (le_max_right _ _)
    rw [Real.dist_eq,sub_zero] at hh
    exact ⟨N,le_max_left _ _,hh⟩
  exact ⟨fun J => Classical.choose (hExists J),
    fun J => Classical.choose_spec (hExists J)⟩

theorem diagonalWheelError_tends_zero
    (A : ℕ → ℝ) (K : ℕ → ℕ)
    (hK : ∀ J : ℕ, J ≤ K J ∧
      |diagonalWheelError A J (K J)| < 1/((J : ℝ)+1)) :
    Tendsto (fun J => diagonalWheelError A J (K J)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun J : ℕ => 1/((J : ℝ)+1)) atTop (𝓝 0))) ε hε
  refine ⟨N,?_⟩
  intro J hJ
  have hh := hN J hJ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
  rw [Real.dist_eq,sub_zero]
  exact ((hK J).2.trans hh)

/-- The only remaining diagonal margin can be centered at the actual
    infinite singular series, because the finite wheel baseline converges. -/
theorem GROWING_WHEEL_RESIDUAL_MARGIN_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (K : ℕ → ℕ)
    (hK : ∀ J : ℕ, J ≤ K J ∧
      |diagonalWheelError A J (K J)| < 1/((J : ℝ)+1))
    (h : CofinalPositive (fun J =>
      pairSingularConstant 2+fullWheelResidual A (cutoffWheel J) (K J))) :
    AttackOnTPC.TwinPrimeConjecture := by
  let f : ℕ → ℝ := fun J =>
    pairSingularConstant 2+fullWheelResidual A (cutoffWheel J) (K J)
  let g : ℕ → ℝ := fun J =>
    fullProductMean A (fullWheelCutoff (cutoffWheel J) (K J))
  have hB := PRIME_WHEEL_BASELINE_TENDS_SINGULAR_SERIES
  have hErr := diagonalWheelError_tends_zero A K hK
  have he : Tendsto (fun J => f J-g J) atTop (𝓝 0) := by
    have hB' := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => pairSingularConstant 2) atTop
        (𝓝 (pairSingularConstant 2))).sub hB
    have hh := hB'.sub hErr
    have hEq : (fun J => pairSingularConstant 2 -
        primeWheelBaseline (cutoffWheel J) -
        diagonalWheelError A J (K J)) = fun J => f J-g J := by
      funext J
      dsimp [f,g,diagonalWheelError]
      ring
    simpa only [hEq,sub_self] using hh
  have hg : CofinalPositive g := cofinalPositive_of_vanishing_difference h he
  have hp : CofinalPositive (fullProductMean A) := by
    obtain ⟨c,hc,hg⟩ := hg
    refine ⟨c,hc,?_⟩
    intro R
    obtain ⟨J,hJR,hJp,hh⟩ := hg R
    have hcut := (hK J).1.trans
      (fullWheelCutoff_ge (cutoffWheel J) (K J) (cutoffWheel_pos J))
    exact ⟨fullWheelCutoff (cutoffWheel J) (K J),hJR.trans hcut,
      hJp.trans_le hcut,hh⟩
  exact PRIME_LOG_MARGIN_TO_TPC A hA
    (FULL_PRODUCT_MARGIN_TO_PRIME_LOG_MARGIN A hA hp)

/-- Every diagonal selected above is cofinal in the actual integer cutoff. -/
theorem growingWheelCutoff_tends_atTop (K : ℕ → ℕ)
    (hK : ∀ J : ℕ, J ≤ K J) :
    Tendsto (fun J => fullWheelCutoff (cutoffWheel J) (K J)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  exact eventually_atTop.2 ⟨R,fun J hJ =>
    hJ.trans ((hK J).trans
      (fullWheelCutoff_ge (cutoffWheel J) (K J) (cutoffWheel_pos J)))⟩

/-- Absence of cofinal twin primes forces the limiting negative singular-series
    boundary on EVERY diagonal with controlled first-moment error. -/
theorem GROWING_WHEEL_RESIDUAL_TENDS_NEG_SERIES_OF_NOT_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (K : ℕ → ℕ)
    (hK : ∀ J : ℕ, J ≤ K J ∧
      |diagonalWheelError A J (K J)| < 1/((J : ℝ)+1))
    (hn : ¬ AttackOnTPC.TwinPrimeConjecture) :
    Tendsto (fun J => fullWheelResidual A (cutoffWheel J) (K J))
      atTop (𝓝 (-pairSingularConstant 2)) := by
  have hp := (FULL_PRODUCT_MEAN_TENDS_ZERO_OF_NOT_TPC A hA hn).comp
    (growingWheelCutoff_tends_atTop K (fun J => (hK J).1))
  have he := diagonalWheelError_tends_zero A K hK
  have hB := PRIME_WHEEL_BASELINE_TENDS_SINGULAR_SERIES
  have hh := (hp.sub he).sub hB
  have heq : (fun J =>
      fullProductMean A (fullWheelCutoff (cutoffWheel J) (K J)) -
      diagonalWheelError A J (K J) -
      primeWheelBaseline (cutoffWheel J)) =
      (fun J => fullWheelResidual A (cutoffWheel J) (K J)) := by
    funext J
    unfold diagonalWheelError
    ring
  simpa only [Function.comp_def,heq,sub_self,zero_sub] using hh

/-- No limit identification at the Hardy--Littlewood value is required
    to exclude the finite-twin boundary. -/
theorem GROWING_WHEEL_NONBOUNDARY_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (K : ℕ → ℕ)
    (hK : ∀ J : ℕ, J ≤ K J ∧
      |diagonalWheelError A J (K J)| < 1/((J : ℝ)+1))
    (h : ¬ Tendsto (fun J => fullWheelResidual A (cutoffWheel J) (K J))
      atTop (𝓝 (-pairSingularConstant 2))) :
    AttackOnTPC.TwinPrimeConjecture := by
  by_contra hn
  exact h (GROWING_WHEEL_RESIDUAL_TENDS_NEG_SERIES_OF_NOT_TPC A hA K hK hn)

/-- The literal HL pair law transfers to the inclusive X+1 sample mean. -/
theorem FULL_PRODUCT_MEAN_TENDS_OF_LITERAL_TWIN_LAW
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (h : LiteralPairLaw 2) :
    Tendsto (fullProductMean A) atTop (𝓝 (pairSingularConstant 2)) := by
  have hp := (LITERAL_PAIR_WEIGHTED_IFF_PRIME_LOG_LAW 2
    (by decide) (by decide)).mp h
  have hr : Tendsto (fun X : ℕ => (X : ℝ)/((X+1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun X : ℕ => 1/((X : ℝ)+1)) atTop (𝓝 0))
    have he : (fun X : ℕ => (1 : ℝ)-1/((X : ℝ)+1)) =
        (fun X : ℕ => (X : ℝ)/((X+1 : ℕ) : ℝ)) := by
      funext X
      push_cast
      field_simp [show (X : ℝ)+1 ≠ 0 by positivity] <;> ring
    simpa only [he,sub_zero] using hh
  have hprod := hp.mul hr
  have hEq : (fun X : ℕ => pairPrimeLogMass 2 X/(X : ℝ) *
        ((X : ℝ)/((X+1 : ℕ) : ℝ))) =ᶠ[atTop] fullProductMean A := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    rw [FULL_PRODUCT_MEAN_EQ_LITERAL_LOG_MASS A hA X]
    have hx : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
    have hxp : ((X+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hx,hxp] <;> ring
  simpa only [mul_one] using hprod.congr' hEq

/-- The gap-two HL law predicts zero residual on every controlled diagonal.
    No converse HL asymptotic from a single sparse diagonal is claimed. -/
theorem GROWING_WHEEL_RESIDUAL_TENDS_ZERO_OF_TWIN_LAW
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (K : ℕ → ℕ)
    (hK : ∀ J : ℕ, J ≤ K J ∧
      |diagonalWheelError A J (K J)| < 1/((J : ℝ)+1))
    (h : LiteralPairLaw 2) :
    Tendsto (fun J => fullWheelResidual A (cutoffWheel J) (K J))
      atTop (𝓝 0) := by
  have hp := (FULL_PRODUCT_MEAN_TENDS_OF_LITERAL_TWIN_LAW A hA h).comp
    (growingWheelCutoff_tends_atTop K (fun J => (hK J).1))
  have he := diagonalWheelError_tends_zero A K hK
  have hB := PRIME_WHEEL_BASELINE_TENDS_SINGULAR_SERIES
  have hh := (hp.sub he).sub hB
  have heq : (fun J =>
      fullProductMean A (fullWheelCutoff (cutoffWheel J) (K J)) -
      diagonalWheelError A J (K J) -
      primeWheelBaseline (cutoffWheel J)) =
      (fun J => fullWheelResidual A (cutoffWheel J) (K J)) := by
    funext J
    unfold diagonalWheelError
    ring
  simpa only [Function.comp_def,heq,sub_zero,sub_self] using hh

end MasterPackage.WeilPrimeWheelResidualV39

#print axioms MasterPackage.WeilPrimeWheelResidualV39.cellMean_tends_zero_of_eventually_zero
#print axioms MasterPackage.WeilPrimeWheelResidualV39.excluded_left_residue_mean
#print axioms MasterPackage.WeilPrimeWheelResidualV39.excluded_right_residue_mean
#print axioms MasterPackage.WeilPrimeWheelResidualV39.PRIME_WHEEL_PROJECTION_ERROR_TENDS_ZERO
#print axioms MasterPackage.WeilPrimeWheelResidualV39.WEIL_PRIME_WHEEL_RESIDUAL_MARGIN_TO_TPC
#print axioms MasterPackage.WeilPrimeWheelResidualV39.PRIME_WHEEL_RESIDUAL_TENDS_NEG_BASELINE_OF_NOT_TPC
#print axioms MasterPackage.WeilPrimeWheelResidualV39.EXISTS_GROWING_WHEEL_DIAGONAL
#print axioms MasterPackage.WeilPrimeWheelResidualV39.GROWING_WHEEL_RESIDUAL_MARGIN_TO_TPC

#print axioms MasterPackage.WeilPrimeWheelResidualV39.GROWING_WHEEL_RESIDUAL_TENDS_NEG_SERIES_OF_NOT_TPC
#print axioms MasterPackage.WeilPrimeWheelResidualV39.GROWING_WHEEL_NONBOUNDARY_TO_TPC
#print axioms MasterPackage.WeilPrimeWheelResidualV39.GROWING_WHEEL_RESIDUAL_TENDS_ZERO_OF_TWIN_LAW
