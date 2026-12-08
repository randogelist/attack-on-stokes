import MasterPackage.WeilFiniteNumericalPacketV42_uncompiled
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilDigammaSeriesV43

open LanglandsAssembly.AHVRPNTSharpCutoff
open WeilFiniteNumericalPacketV42

/-!
SOURCE ONLY — UNCOMPILED.

Literal real part of the classical digamma partial-fraction expansion
(DLMF 5.7.6) at z=1/4+it/2. Keep the identification with Mathlib's
Complex.digamma as a named classical premise. Derive the quantitative
bounds below, rather than putting the desired numerical radius in
that premise. No RH or prime-correlation assumption is used here.
-/

def realDigamma (t : ℝ) : ℝ :=
  (Complex.digamma (point 0 t/2)).re

def digammaDenominator (k : ℕ) : ℝ := (k : ℝ)+1/4

def digammaTerm (t : ℝ) (k : ℕ) : ℝ :=
  1/((k : ℝ)+1) -
    digammaDenominator k / (digammaDenominator k ^ 2+(t/2)^2)

/-- The classical identity, separated from all numerical estimates. -/
def DigammaPartialFraction : Prop :=
  ∀ t : ℝ, HasSum (digammaTerm t)
    (realDigamma t+Real.eulerMascheroniConstant)

def digammaApprox (K : ℕ) (t : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant+∑ k ∈ Finset.range K, digammaTerm t k

def digammaTailBound (K : ℕ) (t : ℝ) : ℝ :=
  3/(4*((K : ℝ)-1))+t^2/(8*((K : ℝ)-1)^2)

theorem digammaDenominator_pos (k : ℕ) : 0 < digammaDenominator k := by
  unfold digammaDenominator
  positivity

theorem digammaTerm_split (t : ℝ) (k : ℕ) :
    digammaTerm t k =
      -(3/4)/(((k : ℝ)+1)*digammaDenominator k) +
      (t/2)^2/(digammaDenominator k*
        (digammaDenominator k^2+(t/2)^2)) := by
  have hd := digammaDenominator_pos k
  have hk : 0 < (k : ℝ)+1 := by positivity
  have hq : 0 < digammaDenominator k^2+(t/2)^2 := by positivity
  unfold digammaTerm
  field_simp [hd.ne',hk.ne',hq.ne'] <;> unfold digammaDenominator <;> ring

/-- Two bounds on the rational term. The first is summable for fixed t;
    the second is useful for the logarithmic global envelope. -/
theorem digammaTerm_bound (t : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    |digammaTerm t k| ≤ (3/4)/(k : ℝ)^2+t^2/(4*(k : ℝ)^3) ∧
    |digammaTerm t k| ≤ (3/4)/(k : ℝ)^2+1/(k : ℝ) := by
  let x : ℝ := (k : ℝ)
  let a := digammaDenominator k
  let y := (t/2)^2
  have hx : 0 < x := by exact_mod_cast (show 0<k by omega)
  have ha : 0 < a := digammaDenominator_pos k
  have hxa : x ≤ a := by dsimp [a,digammaDenominator,x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hd₁ : 0 < (x+1)*a := by positivity
  have hd₂ : 0 < a*(a^2+y) := by positivity
  have hbase : x^2 ≤ (x+1)*a := by
    calc
      x^2 = x*x := by ring
      _ ≤ (x+1)*a := mul_le_mul (by linarith) hxa hx.le (by positivity)
  have hcube : x^3 ≤ a*(a^2+y) := by
    have hs : x^2 ≤ a^2 := pow_le_pow_left₀ hx.le hxa 2
    calc
      _ = x*x^2 := by ring
      _ ≤ _ := mul_le_mul hxa (by linarith) (sq_nonneg _) ha.le
  have h₁ : (3/4 : ℝ)/((x+1)*a) ≤ (3/4)/x^2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hx _) hbase
  have h₂ : y/(a*(a^2+y)) ≤ y/x^3 :=
    div_le_div_of_nonneg_left hy (pow_pos hx _) hcube
  have h₃ : y/(a*(a^2+y)) ≤ 1/x := by
    apply (div_le_div_iff₀ hd₂ hx).2
    have hm := mul_le_mul_of_nonneg_right hxa hy
    nlinarith only [hm, mul_nonneg ha.le (sq_nonneg a)]
  have he : |digammaTerm t k| ≤ (3/4)/((x+1)*a)+y/(a*(a^2+y)) := by
    rw [digammaTerm_split]
    exact (abs_add_le _ _).trans_eq (by
      change |-(3/4)/((x+1)*a)|+|y/(a*(a^2+y))| = _
      rw [neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (3/4)/((x+1)*a)),
        abs_of_nonneg (div_nonneg hy hd₂.le)])
  constructor
  · refine he.trans ((add_le_add h₁ h₂).trans_eq ?_)
    dsimp [x,y]
    ring
  · exact he.trans (add_le_add h₁ h₃)

theorem digammaTerm_zero_bound (t : ℝ) : |digammaTerm t 0| ≤ 3 := by
  have hd : 0 < (1/4 : ℝ)^2+(t/2)^2 := by positivity
  have h₁ : 0 ≤ (1/4 : ℝ)/((1/4)^2+(t/2)^2) := by positivity
  have h₂ : (1/4 : ℝ)/((1/4)^2+(t/2)^2) ≤ 4 := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg (t/2)]
  unfold digammaTerm digammaDenominator
  norm_num only [Nat.cast_zero,zero_add,div_one]
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- The rational series is summable independently of the classical identity. -/
theorem DIGAMMA_RATIONAL_SERIES_SUMMABLE (t : ℝ) :
    Summable (digammaTerm t) := by
  have h₂ : Summable (fun k : ℕ => 1/(k : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h₃ : Summable (fun k : ℕ => 1/(k : ℝ)^3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h : Summable (fun k : ℕ =>
      (3/4 : ℝ)/(k : ℝ)^2+t^2/(4*(k : ℝ)^3)) := by
    have hs := (h₂.mul_left (3/4 : ℝ)).add (h₃.mul_left (t^2/4))
    convert hs using 1
    funext k
    ring
  apply (summable_nat_add_iff 1).1
  apply ((summable_nat_add_iff 1).2 h).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs]
  exact (digammaTerm_bound t (k+1) (by omega)).1

/-- Elementary telescoping comparison for inverse squares and cubes. -/
theorem reciprocal_gap_bounds (x : ℝ) (hx : 1 < x) :
    1/x^2 ≤ 1/(x-1)-1/x ∧
    2/x^3 ≤ 1/(x-1)^2-1/x^2 := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < x-1 := by linarith
  have h₁ : 1/x^2 ≤ 1/(x*(x-1)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hx0 hy) (by nlinarith)
  have hid : 1/(x*(x-1)) = 1/(x-1)-1/x := by
    field_simp [hx0.ne',hy.ne'] <;> ring
  rw [hid] at h₁
  have hi : 1/x ≤ 1/(x-1) :=
    div_le_div_of_nonneg_left (by norm_num) hy (by linarith)
  have hh : (1/x^2)*(2/x) ≤
      (1/(x-1)-1/x)*(1/(x-1)+1/x) := by
    apply mul_le_mul h₁
    · linarith
    · positivity
    · exact sub_nonneg.mpr hi
  refine ⟨h₁,?_⟩
  calc
    _ = (1/x^2)*(2/x) := by field_simp [hx0.ne'] <;> ring
    _ ≤ _ := hh
    _ = _ := by ring

/-- Bound the finite-tail potential decrement by the actual term. -/
theorem digammaTailBound_step (t : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    |digammaTerm t k| ≤ digammaTailBound k t-digammaTailBound (k+1) t := by
  have hx : (1 : ℝ) < k := by exact_mod_cast (show 1<k by omega)
  have h := reciprocal_gap_bounds (k : ℝ) hx
  have h₁ := mul_le_mul_of_nonneg_left h.1 (by norm_num : (0 : ℝ)≤3/4)
  have h₂ := mul_le_mul_of_nonneg_left h.2 (by positivity : 0≤t^2/8)
  refine (digammaTerm_bound t k (by omega)).1.trans ?_
  unfold digammaTailBound
  push_cast
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- Every finite tail is dominated by the same telescoping potential. -/
theorem digamma_finite_tail_bound (t : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (N : ℕ) :
    |∑ j ∈ Finset.range N, digammaTerm t (j+K)| ≤
      digammaTailBound K t-digammaTailBound (K+N) t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hs : |digammaTerm t (N+K)| ≤
        digammaTailBound (K+N) t-digammaTailBound (K+(N+1)) t := by
      have h := digammaTailBound_step t (N+K) (by omega)
      have he₁ : N+K=K+N := by omega
      have he₂ : N+K+1=K+(N+1) := by omega
      simpa only [he₁,he₂,Nat.add_assoc] using h
    exact (abs_add_le _ _).trans
      ((add_le_add ih hs).trans_eq (by ring))

/-- Explicit rational truncation error at every coordinate t. -/
theorem DIGAMMA_TRUNCATION_ERROR
    (hD : DigammaPartialFraction) (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    |realDigamma t-digammaApprox K t| ≤ digammaTailBound K t := by
  have hs := (hD t).summable
  have htail := (summable_nat_add_iff K).2 hs
  have hsplit := hs.sum_add_tsum_nat_add K
  rw [(hD t).tsum_eq] at hsplit
  have he : realDigamma t-digammaApprox K t =
      ∑' j : ℕ, digammaTerm t (j+K) := by
    unfold digammaApprox
    linarith only [hsplit]
  rw [he]
  apply le_of_tendsto' htail.hasSum.tendsto_sum_nat.abs
  intro N
  have hnon : 0 ≤ digammaTailBound (K+N) t := by
    have hk : (1 : ℝ)<((K+N : ℕ) : ℝ) := by exact_mod_cast (show 1<K+N by omega)
    unfold digammaTailBound
    positivity
  exact (digamma_finite_tail_bound t K hK N).trans (by linarith)

/-- A finite reciprocal-square sum is at most 2. -/
theorem reciprocal_square_prefix_bound (J : ℕ) :
    (∑ k ∈ Finset.range (J+1), 1/((k : ℝ)+1)^2) ≤
      2-1/((J : ℝ)+1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    change (∑ k ∈ Finset.range (J+1), 1/((k : ℝ)+1)^2)+
      1/(((J+1 : ℕ) : ℝ)+1)^2 ≤ 2-1/(((J+1 : ℕ) : ℝ)+1)
    push_cast
    have h := (reciprocal_gap_bounds ((J : ℝ)+2) (by positivity)).1
    have he : (J : ℝ)+1+1=(J : ℝ)+2 := by ring
    rw [he]
    have he' : (J : ℝ)+2-1=(J : ℝ)+1 := by ring
    rw [he'] at h
    linarith only [ih,h]

theorem reciprocal_square_sum_le_two (J : ℕ) :
    (∑ k ∈ Finset.range J, 1/((k : ℝ)+1)^2) ≤ 2 := by
  cases J with
  | zero => norm_num
  | succ J =>
    exact (reciprocal_square_prefix_bound J).trans
      (sub_le_self _ (by positivity))

theorem reciprocal_prefix_log_bound (J : ℕ) :
    (∑ k ∈ Finset.range J, 1/((k : ℝ)+1)) ≤ 1+Real.log (J : ℝ) := by
  have h := harmonic_le_one_add_log J
  simpa [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div,
    Nat.cast_add] using h

/-- Euler's constant is bounded by one using the pinned native bounds. -/
theorem euler_abs_le_one : |Real.eulerMascheroniConstant| ≤ 1 := by
  have h₁ := Real.one_half_lt_eulerMascheroniConstant
  have h₂ := Real.eulerMascheroniConstant_lt_two_thirds
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- A logarithmic envelope for the literal real digamma. -/
theorem REAL_DIGAMMA_LOG_ENVELOPE
    (hD : DigammaPartialFraction) (t : ℝ) :
    |realDigamma t| ≤ 12+Real.log (2+|t|) := by
  let J := Nat.ceil |t|+1
  let K := J+1
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hj : (1 : ℝ)≤J := by exact_mod_cast hJ
  have htJ : |t| ≤ (J : ℝ) := by
    dsimp [J]
    push_cast
    linarith [Nat.le_ceil |t|]
  have hJup : (J : ℝ)≤2+|t| := by
    dsimp [J]
    push_cast
    linarith [Nat.ceil_lt_add_one (abs_nonneg t)]
  have hj0 : 0 < (J : ℝ) := by linarith
  have htail : digammaTailBound K t ≤ 1 := by
    unfold digammaTailBound
    dsimp [K]
    push_cast
    simp only [add_sub_cancel_right]
    have h₁ : 3/(4*(J : ℝ)) ≤ 3/4 := by
      apply (div_le_iff₀ (by positivity : 0<4*(J : ℝ))).2
      linarith
    have ht2 : t^2 ≤ (J : ℝ)^2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) htJ 2
    have h₂ : t^2/(8*(J : ℝ)^2) ≤ 1/8 := by
      apply (div_le_iff₀ (by positivity : 0<8*(J : ℝ)^2)).2
      linarith
    linarith
  have hsum : (∑ k ∈ Finset.range J, |digammaTerm t (k+1)|) ≤
      3/2+(1+Real.log (J : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range J,
          ((3/4 : ℝ)/((k : ℝ)+1)^2+1/((k : ℝ)+1)) := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [Nat.cast_add,Nat.cast_one] using
          (digammaTerm_bound t (k+1) (by omega)).2
      _ = (3/4 : ℝ)*(∑ k ∈ Finset.range J, 1/((k : ℝ)+1)^2)+
          ∑ k ∈ Finset.range J, 1/((k : ℝ)+1) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := by
        have hsq := mul_le_mul_of_nonneg_left (reciprocal_square_sum_le_two J)
          (by norm_num : (0 : ℝ)≤3/4)
        linarith [reciprocal_prefix_log_bound J]
  have hprefix : |digammaApprox K t| ≤ 1+3+3/2+1+Real.log (J : ℝ) := by
    unfold digammaApprox
    dsimp [K]
    rw [Finset.sum_range_succ']
    calc
      _ ≤ |-Real.eulerMascheroniConstant|+
          |(∑ k ∈ Finset.range J, digammaTerm t (k+1))+digammaTerm t 0| :=
        abs_add_le _ _
      _ ≤ 1+(∑ k ∈ Finset.range J, |digammaTerm t (k+1)|)+3 := by
        rw [abs_neg]
        have h := abs_add_le (∑ k ∈ Finset.range J, digammaTerm t (k+1))
          (digammaTerm t 0)
        have h' := Finset.abs_sum_le_sum_abs
          (fun k => digammaTerm t (k+1)) (Finset.range J)
        linarith [euler_abs_le_one,digammaTerm_zero_bound t]
      _ ≤ _ := by linarith
  have hlog := Real.log_le_log hj0 hJup
  have hErr := (DIGAMMA_TRUNCATION_ERROR hD K hK t).trans htail
  calc
    _ = |(realDigamma t-digammaApprox K t)+digammaApprox K t| := by
      rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hErr,hprefix,hlog])

/-- Difference of two rational terms on a compact ordinate interval.
    This algebraic proof avoids a new termwise differentiation premise. -/
theorem digammaTerm_lipschitz (H t u : ℝ) (ht : |t| ≤ H) (hu : |u| ≤ H)
    (k : ℕ) :
    |digammaTerm t k-digammaTerm u k| ≤
      (H/2)/digammaDenominator k^3*|t-u| := by
  let a := digammaDenominator k
  let b := a^2+(t/2)^2
  let c := a^2+(u/2)^2
  have ha : 0 < a := digammaDenominator_pos k
  have hH : 0 ≤ H := (abs_nonneg t).trans ht
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have he : digammaTerm t k-digammaTerm u k =
      a*(t-u)*(t+u)/(4*b*c) := by
    unfold digammaTerm
    change 1/((k : ℝ)+1)-a/b-(1/((k : ℝ)+1)-a/c) = _
    field_simp [hb.ne',hc.ne',show (k : ℝ)+1≠0 by positivity]
    dsimp [b,c]
    ring
  have hbc : a^4 ≤ b*c := by
    have hb' : a^2 ≤ b := by dsimp [b]; positivity
    have hc' : a^2 ≤ c := by dsimp [c]; positivity
    simpa only [← pow_add] using
      mul_le_mul hb' hc' (sq_nonneg a) hb.le
  have hsum : |t+u| ≤ 2*H := (abs_add_le _ _).trans (by linarith)
  rw [he,abs_div,abs_mul,abs_mul,abs_of_pos ha,
    abs_of_pos (by positivity : 0<4*b*c)]
  calc
    _ ≤ (a*|t-u|*(2*H))/(4*b*c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
        (by positivity)
    _ ≤ (a*|t-u|*(2*H))/(4*a^4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith only [hbc])
    _ = _ := by
      change _ = (H/2)/a^3*|t-u|
      field_simp [ha.ne'] <;> ring

/-- Sum of the cubic resolvent coefficients on every finite prefix. -/
theorem digamma_cubic_prefix_le_66 (N : ℕ) :
    (∑ k ∈ Finset.range N, 1/digammaDenominator k^3) ≤ 66 := by
  cases N with
  | zero => norm_num
  | succ N =>
    rw [Finset.sum_range_succ']
    have h₀ : 1/digammaDenominator 0^3 = 64 := by
      norm_num [digammaDenominator]
    rw [h₀]
    have h : (∑ k ∈ Finset.range N, 1/digammaDenominator (k+1)^3) ≤
        ∑ k ∈ Finset.range N, 1/((k : ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro k _
      have hx : 1 ≤ (k : ℝ)+1 := by positivity
      have ha : (k : ℝ)+1 ≤ digammaDenominator (k+1) := by
        unfold digammaDenominator
        push_cast
        linarith
      have hs : ((k : ℝ)+1)^2 ≤ ((k : ℝ)+1)^3 := by
        rw [show ((k : ℝ)+1)^3=((k : ℝ)+1)^2*((k : ℝ)+1) by ring]
        nlinarith only [mul_nonneg (sq_nonneg ((k : ℝ)+1))
          (show 0 ≤ (k : ℝ)+1-1 by linarith)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (hs.trans (pow_le_pow_left₀ (by positivity) ha 3))
    linarith [reciprocal_square_sum_le_two N]

/-- Compact Lipschitz bound for the actual digamma from the series. -/
theorem REAL_DIGAMMA_COMPACT_LIPSCHITZ
    (hD : DigammaPartialFraction) (H t u : ℝ) (ht : |t| ≤ H) (hu : |u| ≤ H) :
    |realDigamma t-realDigamma u| ≤ 33*H*|t-u| := by
  have hH := (abs_nonneg t).trans ht
  have hs := ((hD t).sub (hD u)).tendsto_sum_nat
  have hlim : Tendsto (fun N : ℕ =>
      |∑ k ∈ Finset.range N, (digammaTerm t k-digammaTerm u k)|)
      atTop (𝓝 |realDigamma t-realDigamma u|) := by
    simpa only [add_sub_add_right_eq_sub] using hs.abs
  apply le_of_tendsto' hlim
  intro N
  calc
    _ ≤ ∑ k ∈ Finset.range N, |digammaTerm t k-digammaTerm u k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N,
      (H/2)/digammaDenominator k^3*|t-u| :=
      Finset.sum_le_sum (fun k _ => digammaTerm_lipschitz H t u ht hu k)
    _ = (H/2*|t-u|)*(∑ k ∈ Finset.range N, 1/digammaDenominator k^3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (digamma_cubic_prefix_le_66 N)
        (show 0 ≤ H/2*|t-u| by positivity)
      nlinarith only [h]

end MasterPackage.WeilDigammaSeriesV43

#print axioms MasterPackage.WeilDigammaSeriesV43.DIGAMMA_RATIONAL_SERIES_SUMMABLE
#print axioms MasterPackage.WeilDigammaSeriesV43.DIGAMMA_TRUNCATION_ERROR
#print axioms MasterPackage.WeilDigammaSeriesV43.REAL_DIGAMMA_LOG_ENVELOPE
#print axioms MasterPackage.WeilDigammaSeriesV43.REAL_DIGAMMA_COMPACT_LIPSCHITZ
