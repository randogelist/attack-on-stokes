import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace LanglandsAssembly.AHVRPNTSharpCutoff

/-!
The scalar discrete-Abel kernel, separated from arithmetic integration.
There are no new project axioms. The original sharp-cutoff master is not
modified. The final receiving theorem makes the remaining arithmetic
readout explicit; it does not assert that readout for the actual primes.
-/

def abelStep (a x : ℝ) : ℝ :=
  x ^ (-a) - (x + 1) ^ (-a)

def abelKernel (a ε x : ℝ) : ℝ :=
  (x + 1) ^ ε * abelStep a x

def abelCoefficient (a ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ε * a / (ε - a)

def abelScale (a ε x : ℝ) : ℝ :=
  x ^ a / (x + 1) ^ ε

theorem abelStep_nonneg (a x : ℝ) (ha : 0 ≤ a) (hx : 0 < x) :
    0 ≤ abelStep a x := by
  unfold abelStep
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx (by linarith)
    (neg_nonpos.mpr ha))

theorem abelCoefficient_nonneg (a ε : ℝ) (ha : 0 < a) (he : a < ε) :
    0 ≤ abelCoefficient a ε := by
  unfold abelCoefficient
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ha.le)
    (sub_nonneg.mpr he.le)

/-- The single-interval comparison giving the telescoping majorant. -/
theorem DISCRETE_ABEL_KERNEL_STEP (a ε x : ℝ)
    (ha : 0 < a) (he : a < ε) (hx : 1 ≤ x) :
    abelKernel a ε x ≤
      abelCoefficient a ε * ((x + 1) ^ (ε - a) - x ^ (ε - a)) := by
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ x + 1 := by linarith
  have hε : 0 < ε := ha.trans he
  have hnot0 : (0 : ℝ) ∉ uIcc x (x + 1) := by
    rw [uIcc_of_le hxy]
    intro hz
    linarith [hz.1]
  have hleft : (∫ u in x..(x + 1), u ^ (-a - 1)) =
      ((x + 1) ^ (-a) - x ^ (-a)) / (-a) := by
    have h := integral_rpow (a := x) (b := x + 1) (r := -a - 1)
      (Or.inr ⟨by linarith, hnot0⟩)
    simpa only [show -a - 1 + 1 = -a by ring] using h
  have hright : (∫ u in x..(x + 1), u ^ (ε - a - 1)) =
      ((x + 1) ^ (ε - a) - x ^ (ε - a)) / (ε - a) := by
    have h := integral_rpow (a := x) (b := x + 1) (r := ε - a - 1)
      (Or.inl (by linarith))
    simpa only [show ε - a - 1 + 1 = ε - a by ring] using h
  have hc (p : ℝ) : ContinuousOn (fun u : ℝ => u ^ p) (Icc x (x + 1)) := by
    intro u hu
    exact (Real.continuousAt_rpow_const u p
      (Or.inl (ne_of_gt (hx0.trans_le hu.1)))).continuousWithinAt
  have hfi : IntervalIntegrable
      (fun u : ℝ => ((x + 1) ^ ε * a) * u ^ (-a - 1)) volume x (x + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hxy (continuousOn_const.mul (hc _))
  have hgi : IntervalIntegrable
      (fun u : ℝ => ((2 : ℝ) ^ ε * a) * u ^ (ε - a - 1)) volume x (x + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hxy (continuousOn_const.mul (hc _))
  have hcmp : ∀ u ∈ Icc x (x + 1),
      ((x + 1) ^ ε * a) * u ^ (-a - 1) ≤
        ((2 : ℝ) ^ ε * a) * u ^ (ε - a - 1) := by
    intro u hu
    have hu0 : 0 < u := hx0.trans_le hu.1
    have hxu : x + 1 ≤ 2 * u := by linarith [hu.1]
    have hp := Real.rpow_le_rpow (by linarith : 0 ≤ x + 1) hxu hε.le
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hu0.le] at hp
    calc
      _ = (x + 1) ^ ε * (a * u ^ (-a - 1)) := by ring
      _ ≤ ((2 : ℝ) ^ ε * u ^ ε) * (a * u ^ (-a - 1)) :=
        mul_le_mul_of_nonneg_right hp
          (mul_nonneg ha.le (Real.rpow_nonneg hu0.le _))
      _ = ((2 : ℝ) ^ ε * a) * (u ^ ε * u ^ (-a - 1)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hu0, show ε + (-a - 1) = ε - a - 1 by ring]
  have hint := intervalIntegral.integral_mono_on hxy hfi hgi hcmp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hleft, hright] at hint
  unfold abelKernel abelStep abelCoefficient
  calc
    _ = ((x + 1) ^ ε * a) * (((x + 1) ^ (-a) - x ^ (-a)) / (-a)) := by
      field_simp [ha.ne']
      ring
    _ ≤ ((2 : ℝ) ^ ε * a) *
        (((x + 1) ^ (ε - a) - x ^ (ε - a)) / (ε - a)) := hint
    _ = _ := by ring

/-- Summation over m=1,...,N. Thus the original cutoff is X=N+1. -/
theorem DISCRETE_ABEL_KERNEL_SUM_BOUND (a ε : ℝ) (ha : 0 < a)
    (he : a < ε) (N : ℕ) :
    (∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1)) ≤
      abelCoefficient a ε * (((N : ℝ) + 1) ^ (ε - a) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hx : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    calc
      _ ≤ abelCoefficient a ε * (((N : ℝ) + 1) ^ (ε - a) - 1) +
          abelCoefficient a ε *
            ((((N : ℝ) + 1) + 1) ^ (ε - a) -
              ((N : ℝ) + 1) ^ (ε - a)) :=
        add_le_add ih (DISCRETE_ABEL_KERNEL_STEP a ε _ ha he hx)
      _ = _ := by ring

theorem abelScale_nonneg (a ε x : ℝ) (hx : 1 ≤ x) :
    0 ≤ abelScale a ε x := by
  unfold abelScale
  exact div_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

theorem abelScale_le_one (a ε x : ℝ) (ha : 0 < a)
    (he : a < ε) (hx : 1 ≤ x) :
    abelScale a ε x ≤ 1 := by
  have hε : 0 < ε := ha.trans he
  unfold abelScale
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < x + 1) ε)).2
  rw [one_mul]
  exact (Real.rpow_le_rpow_of_exponent_le hx he.le).trans
    (Real.rpow_le_rpow (by linarith) (by linarith) hε.le)

/-- The sharp-cutoff normalization absorbs the endpoint power in the sum. -/
theorem DISCRETE_ABEL_NORMALIZED_KERNEL_BOUND (a ε : ℝ) (ha : 0 < a)
    (he : a < ε) (N : ℕ) :
    abelScale a ε ((N : ℝ) + 1) *
      (∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1)) ≤
      abelCoefficient a ε := by
  let x : ℝ := (N : ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hx0 : 0 < x := by linarith
  have hε : 0 < ε := ha.trans he
  have hc := abelCoefficient_nonneg a ε ha he
  have hs := abelScale_nonneg a ε x hx
  have hp : x ^ a * x ^ (ε - a) = x ^ ε := by
    rw [← Real.rpow_add hx0, show a + (ε - a) = ε by ring]
  have hratio : x ^ ε / (x + 1) ^ ε ≤ 1 := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < x + 1) ε)).2
    simpa only [one_mul] using
      Real.rpow_le_rpow hx0.le (show x ≤ x + 1 by linarith) hε.le
  change abelScale a ε x * _ ≤ _
  calc
    _ ≤ abelScale a ε x *
        (abelCoefficient a ε * (x ^ (ε - a) - 1)) :=
      mul_le_mul_of_nonneg_left (DISCRETE_ABEL_KERNEL_SUM_BOUND a ε ha he N) hs
    _ ≤ abelScale a ε x * (abelCoefficient a ε * x ^ (ε - a)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hc) hs
    _ = abelCoefficient a ε * (x ^ ε / (x + 1) ^ ε) := by
      unfold abelScale
      rw [← hp]
      ring
    _ ≤ abelCoefficient a ε * 1 := mul_le_mul_of_nonneg_left hratio hc
    _ = _ := mul_one _

/-- A scalar receiving theorem for the exact Abel comparison, before any
arithmetic or complex-analytic specialization. -/
theorem SCALED_PREFIX_BOUND_OF_DISCRETE_ABEL (a ε : ℝ)
    (ha : 0 < a) (he : a < ε) (N : ℕ) (u : ℕ → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hprefix : ∀ m : ℕ, m ≤ N + 1 → u m / ((m : ℝ) + 1) ^ ε ≤ M)
    (hreadout :
      ((N : ℝ) + 1) ^ (-a) * u (N + 1) ≤ C +
        ∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * u (m + 1)) :
    u (N + 1) / (((N : ℝ) + 1) + 1) ^ ε ≤
      C + abelCoefficient a ε * M := by
  let x : ℝ := (N : ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hx0 : 0 < x := by linarith
  have hsum :
      (∑ m ∈ Finset.range N, abelStep a ((m : ℝ) + 1) * u (m + 1)) ≤
        M * ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hmN : m + 1 ≤ N + 1 := by
      have hh := Finset.mem_range.mp hm
      omega
    have hden : 0 < (((m + 1 : ℕ) : ℝ) + 1) ^ ε :=
      Real.rpow_pos_of_pos (by positivity) _
    have hb := (div_le_iff₀ hden).mp (hprefix (m + 1) hmN)
    have hbb : u (m + 1) ≤ M * (((m : ℝ) + 1) + 1) ^ ε := by
      simpa only [Nat.cast_add, Nat.cast_one] using hb
    calc
      _ ≤ abelStep a ((m : ℝ) + 1) * (M * (((m : ℝ) + 1) + 1) ^ ε) :=
        mul_le_mul_of_nonneg_left hbb
          (abelStep_nonneg a _ ha.le (by positivity))
      _ = _ := by unfold abelKernel; ring
  have hs : 0 ≤ abelScale a ε x := abelScale_nonneg a ε x hx
  have hscale := abelScale_le_one a ε x ha he hx
  have hkernel := DISCRETE_ABEL_NORMALIZED_KERNEL_BOUND a ε ha he N
  have hid : abelScale a ε x * (x ^ (-a) * u (N + 1)) =
      u (N + 1) / (x + 1) ^ ε := by
    unfold abelScale
    rw [Real.rpow_neg hx0.le]
    have hp := Real.rpow_pos_of_pos hx0 a
    have hq := Real.rpow_pos_of_pos (show 0 < x + 1 by linarith) ε
    field_simp [hp.ne', hq.ne']
  change u (N + 1) / (x + 1) ^ ε ≤ _
  calc
    _ = abelScale a ε x * (x ^ (-a) * u (N + 1)) := hid.symm
    _ ≤ abelScale a ε x *
        (C + M * ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left
        (hreadout.trans (add_le_add le_rfl hsum)) hs
    _ = abelScale a ε x * C +
        M * (abelScale a ε x *
          ∑ m ∈ Finset.range N, abelKernel a ε ((m : ℝ) + 1)) := by ring
    _ ≤ 1 * C + M * abelCoefficient a ε :=
      add_le_add (mul_le_mul_of_nonneg_right hscale hC)
        (mul_le_mul_of_nonneg_left hkernel hM)
    _ = _ := by ring

/-- Exact historical width, without importing any historical RH axiom. -/
theorem sharpWidth_tendsto_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem sharpWidth_pos {X : ℕ} (hX : 2 ≤ X) : 0 < width X := by
  have hx : (1 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 1 < X by omega)
  exact inv_pos.mpr (Real.sqrt_pos.2 (Real.log_pos hx))

/-- The factor 2^ε is accounted for in the threshold, so this is the exact
one-third contraction required by the existing prefix-envelope theorem. -/
theorem MOVING_WIDTH_EVENTUAL_KERNEL_CONTRACTION (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ 0 < width X ∧ width X < ε ∧
      abelCoefficient (width X) ε ≤ 1 / 3 := by
  let d : ℝ := ε / (1 + 3 * (2 : ℝ) ^ ε)
  have hpow : 0 < (2 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  have hden : 0 < 1 + 3 * (2 : ℝ) ^ ε := by positivity
  have hd : 0 < d := div_pos he hden
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    sharpWidth_tendsto_zero.eventually (gt_mem_nhds hd)] with X hX hsmall
  have ha := sharpWidth_pos hX
  have hprod : width X * (1 + 3 * (2 : ℝ) ^ ε) < ε :=
    (lt_div_iff₀ hden).mp hsmall
  have hmul := mul_nonneg ha.le hpow.le
  have hlt : width X < ε := by nlinarith only [hprod, hmul]
  refine ⟨hX, ha, hlt, ?_⟩
  unfold abelCoefficient
  apply (div_le_iff₀ (sub_pos.mpr hlt)).2
  nlinarith only [hprod]

/-- Remaining actual arithmetic readout, at the UNNORMALIZED finite-sum
level. It is the triangle inequality for the exact discrete partial
summation formula including the principal-character continuous-pole
remainder and completion correction. No power envelope or GRH input is
stored in this interface. Its construction for the frozen prime sums
remains to be supplied. -/
structure DiscreteAbelNormReadout {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  estimate : ∀ T : ℝ, 0 < T → ∃ D : ℝ, 0 ≤ D ∧
    ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ) + 1) ^ (-width (N + 1)) *
        localL1 (boundarySum χ (N + 1)) T ≤
      localL1 (approxResponse χ (N + 1)) T + D +
        ∑ m ∈ Finset.range N,
          abelStep (width (N + 1)) ((m : ℝ) + 1) *
            localL1 (boundarySum χ (m + 1)) T

private theorem localL1_nonneg' (r : ℝ → ℝ) (T : ℝ) :
    0 ≤ localL1 r T := by
  unfold localL1
  exact integral_nonneg (fun t => abs_nonneg (r t))

/-- All the quantitative content of MovingAbelControl now follows from the
unnormalized Abel readout. The constants A=1 and D are explicit. -/
theorem MOVING_ABEL_CONTROL_OF_DISCRETE_READOUT {q : ℕ}
    (χ : DirichletCharacter ℂ q) (P : DiscreteAbelNormReadout χ) :
    MovingAbelControl χ := by
  refine ⟨?_⟩
  intro T hT ε hε
  obtain ⟨D, hD, hread⟩ := P.estimate T hT
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (MOVING_WIDTH_EVENTUAL_KERNEL_CONTRACTION ε hε)
  refine ⟨N₀, 1, D, zero_le_one, hD, ?_⟩
  intro X hX M hM hprefix
  obtain ⟨hX2, ha, hlt, hcoef⟩ := hN₀ X hX
  cases X with
  | zero => omega
  | succ N =>
    have hN : 1 ≤ N := by omega
    let u : ℕ → ℝ := fun m => localL1 (boundarySum χ m) T
    let C : ℝ := localL1 (approxResponse χ (N + 1)) T + D
    have hC : 0 ≤ C := add_nonneg (localL1_nonneg' _ _) hD
    have hp : ∀ m : ℕ, m ≤ N + 1 → u m / ((m : ℝ) + 1) ^ ε ≤ M := by
      intro m hm
      simpa only [u, scaledBoundaryNorm, Real.rpow_eq_pow, Nat.cast_add, Nat.cast_one]
        using hprefix m hm
    have hb := SCALED_PREFIX_BOUND_OF_DISCRETE_ABEL
      (width (N + 1)) ε ha hlt N u C M hC hM hp (hread N hN)
    have hk : abelCoefficient (width (N + 1)) ε * M ≤ M / 3 := by
      calc
        _ ≤ (1 / 3 : ℝ) * M := mul_le_mul_of_nonneg_right hcoef hM
        _ = _ := by ring
    have hh := hb.trans (add_le_add le_rfl hk)
    simpa only [u, C, scaledBoundaryNorm, Real.rpow_eq_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_succ, one_mul] using hh

theorem SUBPOLYNOMIAL_CANCELLATION_OF_DISCRETE_READOUT {q : ℕ}
    (χ : DirichletCharacter ℂ q) (P : DiscreteAbelNormReadout χ)
    (h : LocalL1Bound χ) : SubpolynomialCancellation χ :=
  MOVING_ABSCISSA_CANCELLATION_TRANSFER χ
    (MOVING_ABEL_CONTROL_OF_DISCRETE_READOUT χ P) h

end LanglandsAssembly.AHVRPNTSharpCutoff
