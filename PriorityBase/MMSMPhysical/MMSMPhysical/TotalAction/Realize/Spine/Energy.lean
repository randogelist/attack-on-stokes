import MMSMPhysical.TotalAction.Spine.Dissipation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
BX33. The weighted alternative on compact active intervals.
The Fourier readouts, transport estimates and differential identities
are inputs. The constructors below must work even before any smallness
criterion is met. None of the inputs mentions global survival as a goal.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace MMSMPhysical.TotalAction.Realize

/-- Weight at a distance h = ν (T − r) from the end of a window. -/
def heatWeight (c h : ℝ) : ℝ := h ^ c / Weighted.g c

/-- The coefficient −λ'(r)/ν. -/
def heatRate (c h : ℝ) : ℝ := c * h ^ (c - 1) / Weighted.g c

variable {ν K c E T U h C D R Q rate : ℝ}
variable {τ : ℝ≥0∞} {q : ℝ → ℝ≥0∞}

theorem heatWeight_pos (hc : 1 < c) (hh : 0 < h) : 0 < heatWeight c h :=
  div_pos (Real.rpow_pos_of_pos hh _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hc) _)

theorem heatRate_pos (hc : 1 < c) (hh : 0 < h) : 0 < heatRate c h :=
  div_pos (mul_pos (zero_lt_one.trans hc) (Real.rpow_pos_of_pos hh _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hc) _)

/-- The finite cutoffs measure the mass where ω^(2c) ≤ n. The last
inequality is obtained by integrating the pointwise lower bound on
the resolvent defect over that ball. -/
structure InitialSpectrum (l E Q : ℝ) where
  trunc : ℕ → ℝ
  pos : ∀ n, 0 ≤ trunc n
  exhausted : Tendsto trunc atTop (𝓝 E)
  weighted_nonneg : 0 ≤ Q
  cut : ∀ n, trunc n ≤ (1 + l * (n : ℝ)) * (E - l * Q)

theorem InitialSpectrum.entry
    (p : InitialSpectrum (heatWeight c (ν * T)) E Q)
    (hv : 0 < ν) (hc : 1 < c) (ht : 0 < T) (he : 0 ≤ E) :
    Q < Weighted.majorant ν c E T ∨ (Q = 0 ∧ Weighted.majorant ν c E T = 0) := by
  let l := heatWeight c (ν * T)
  have hl : 0 < l := heatWeight_pos hc (mul_pos hv ht)
  have hB : Weighted.majorant ν c E T = E / l := by
    unfold Weighted.majorant l heatWeight
    rw [div_div_eq_mul_div, mul_comm E]
  rw [hB]
  rcases he.eq_or_lt with hz | hp
  · have h₀ : 0 ≤ E - l * Q := by
      simpa only [Nat.cast_zero, mul_zero, add_zero, one_mul] using
        (p.pos 0).trans (p.cut 0)
    have hq : Q ≤ 0 := by
      by_contra! h
      exact (mul_pos hl h).not_ge (by linarith only [h₀, hz])
    exact .inr ⟨le_antisymm hq p.weighted_nonneg, by rw [← hz, zero_div]⟩
  · obtain ⟨n, hn⟩ := (p.exhausted.eventually (lt_mem_nhds hp)).exists
    have htrunc : 0 < p.trunc n := hn
    have hm : 0 < (1 + l * (n : ℝ)) * (E - l * Q) := htrunc.trans_le (p.cut n)
    have hgap : 0 < E - l * Q := by
      by_contra! hbad
      exact hm.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbad)
    left
    apply (lt_div_iff₀ hl).mpr
    rw [mul_comm]
    exact sub_pos.mp hgap

/-- Push forward ω^(4c)|v̂|² dσ by x = ω². Its mass at zero vanishes.
The two measured moments identify D_v and A_w / λ, respectively. -/
structure MultiplierMoments (c h M D A : ℝ) where
  μ : Measure ℝ
  support : ∀ᵐ x ∂μ, 0 < x
  mass : μ univ = ENNReal.ofReal M
  low : (∫⁻ x, ENNReal.ofReal (x ^ (1 - c)) ∂μ) = ENNReal.ofReal D
  high : (∫⁻ x, ENNReal.ofReal (heatWeight c h * x) ∂μ) =
    ENNReal.ofReal (A / heatWeight c h)

theorem MultiplierMoments.bound {M A : ℝ} (p : MultiplierMoments c h M D A)
    (hc : 1 < c) (hh : 0 < h) (hD : 0 ≤ D) (hA : 0 ≤ A) :
    heatRate c h * M ≤ D + A / heatWeight c h := by
  have hl := heatWeight_pos hc hh
  have hu := div_nonneg hA hl.le
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (heatWeight c h * x)) :=
    (measurable_const.mul measurable_id).ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hD hu)).mp
  rw [ENNReal.ofReal_mul (heatRate_pos hc hh).le, ← p.mass,
    ENNReal.ofReal_add hD hu, ← p.low, ← p.high,
    ← lintegral_add_right _ hm, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [p.support] with x hx
  change ENNReal.ofReal (heatRate c h) ≤
    ENNReal.ofReal (x ^ (1 - c)) + ENNReal.ofReal (heatWeight c h * x)
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hx.le _) (mul_nonneg hl.le hx.le)]
  exact ENNReal.ofReal_le_ofReal (Weighted.weight_cost hc hh hx)

/-- Signed self transport, the tensor norm of the product and the
intermediate charge. The same estimate applies to u and to v. -/
structure SelfPair (K C D R flux : ℝ) where
  tensor : ℝ
  nonnegC : 0 ≤ C
  nonnegD : 0 ≤ D
  interpolate : R ^ 2 ≤ C * D
  pairing : |flux| ≤ tensor * Real.sqrt D
  product : tensor ≤ K * R

theorem SelfPair.bound {flux : ℝ} (s : SelfPair K C D R flux) (hk : 0 < K) :
    |flux| ≤ K * Real.sqrt C * D := by
  have hr : R ≤ Real.sqrt C * Real.sqrt D := by
    rw [← Real.sqrt_mul s.nonnegC]
    exact (le_abs_self R).trans ((Real.sqrt_sq_eq_abs R).symm.le.trans
      (Real.sqrt_le_sqrt s.interpolate))
  calc
    |flux| ≤ s.tensor * Real.sqrt D := s.pairing
    _ ≤ K * (Real.sqrt C * Real.sqrt D) * Real.sqrt D :=
      mul_le_mul_of_nonneg_right
        (s.product.trans (mul_le_mul_of_nonneg_left hr hk.le)) (Real.sqrt_nonneg _)
    _ = K * Real.sqrt C * D := by
      rw [← mul_assoc K, mul_assoc (K * Real.sqrt C), ← pow_two, Real.sq_sqrt s.nonnegD]

/-- Low flux already includes the factor 1/λ from testing against
Λ^(2c)v. Cross flux is the signed pairing with w before division by λ. -/
structure WeightedSample (ν K c h Q rate : ℝ) where
  Cv : ℝ
  Dv : ℝ
  Rv : ℝ
  Aw : ℝ
  massW : ℝ
  moment : ℝ
  lowFlux : ℝ
  crossFlux : ℝ
  crossTensor : ℝ
  posA : 0 ≤ Aw
  posW : 0 ≤ massW
  decomposition : Q = Cv + massW / heatWeight c h
  low : SelfPair K Cv Dv Rv lowFlux
  mixedPair : |crossFlux| ≤ crossTensor * Real.sqrt Aw
  mixedNorm : crossTensor ≤ K * Real.sqrt Cv * Real.sqrt Aw
  moments : MultiplierMoments c h moment Dv Aw
  identity : rate = 2 * lowFlux + 2 * crossFlux / heatWeight c h
    - 2 * ν * Dv - 2 * ν * Aw / heatWeight c h + ν * heatRate c h * moment

def WeightedSample.balance (p : WeightedSample ν K c h Q rate)
    (hv : 0 < ν) (hk : 0 < K) (hc : 1 < c) (hh : 0 < h) :
    Weighted.Balance ν K Q rate where
  a := Real.sqrt p.Cv
  D := p.Dv
  A := p.Aw / heatWeight c h
  low := p.lowFlux
  mixed := p.crossFlux / heatWeight c h
  cost := ν * heatRate c h * p.moment
  control := by
    refine le_trans ?_ p.decomposition.ge
    rw [Real.sq_sqrt p.low.nonnegC]
    exact le_add_of_nonneg_right (div_nonneg p.posW (heatWeight_pos hc hh).le)
  D_nonneg := p.low.nonnegD
  A_nonneg := div_nonneg p.posA (heatWeight_pos hc hh).le
  low_bound := p.low.bound hk
  mixed_bound := by
    have hl := heatWeight_pos hc hh
    have hm := p.mixedPair.trans
      (mul_le_mul_of_nonneg_right p.mixedNorm (Real.sqrt_nonneg _))
    rw [mul_assoc (K * Real.sqrt p.Cv), ← pow_two, Real.sq_sqrt p.posA] at hm
    rw [abs_div, abs_of_pos hl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hm hl.le
  cost_bound := by
    rw [mul_assoc ν]
    exact mul_le_mul_of_nonneg_left (p.moments.bound hc hh p.low.nonnegD p.posA) hv.le
  evolution := by
    refine p.identity.trans ?_
    ring

/-- The moving energy is a separate trace for each terminal T. -/
structure MovingTrace (ν K c E T C : ℝ) where
  value : ℝ → ℝ
  derivative : ℝ → ℝ
  continuous : ContinuousOn value (Icc 0 T)
  diff : ∀ r ∈ Ioo 0 T, HasDerivAt value (derivative r) r
  initial : InitialSpectrum (heatWeight c (ν * T)) E (value 0)
  terminal : value T = C
  sample : ∀ r ∈ Ioo 0 T,
    WeightedSample ν K c (ν * (T - r)) (value r) (derivative r)

def MovingTrace.window (w : MovingTrace ν K c E T C)
    (hv : 0 < ν) (hk : 0 < K) (hc : 1 < c) (he : 0 ≤ E) (ht : 0 < T) :
    Weighted.Window ν K T C (Weighted.majorant ν c E T) where
  q := w.value
  dq := w.derivative
  continuous := w.continuous
  differentiable := w.diff
  initial := w.initial.entry hv hc ht he
  terminal := w.terminal
  balance := fun r hr => (w.sample r hr).balance hv hk hc (mul_pos hv (sub_pos.mpr hr.2))

/-- Original-time accumulation. The integration lower limit is zero
even if a segment is parametrized starting at some positive T. -/
def accrued (ν : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  (ν ^ 3)⁻¹ * ∫ s in (0 : ℝ)..t, r s ^ 2

theorem accrued_nonneg (hv : 0 < ν) (r : ℝ → ℝ) (ht : 0 ≤ T) :
    0 ≤ accrued ν r T := by
  rw [accrued, intervalIntegral.integral_of_le ht]
  exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg (r x))

theorem accrued_deriv {r : ℝ → ℝ} (hr : Continuous r) (ν t : ℝ) :
    HasDerivAt (accrued ν r) (r t ^ 2 / ν ^ 3) t := by
  have hf : Continuous (fun x => r x ^ 2) := hr.pow 2
  have h := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (0 : ℝ) t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  rw [div_eq_mul_inv, mul_comm (r t ^ 2)]
  exact h.const_mul ((ν ^ 3)⁻¹)

/-- Convert precisely the half-open native window to an ordinary integral.
The trace is required to agree with the charge only on the active interval. -/
theorem accrued_eq_cost {r : ℝ → ℝ} (hr : Continuous r)
    (hv : 0 < ν) (ht : 0 ≤ T) (ha : ENNReal.ofReal T < τ)
    (hq : ∀ t ∈ Ico 0 T, q t = ENNReal.ofReal (r t ^ 2)) :
    ENNReal.ofReal (accrued ν r T) = cost ν τ q T := by
  classical
  have hden : density τ q T =
      (Ico 0 T).indicator (fun t => ENNReal.ofReal (r t ^ 2)) := by
    funext t
    unfold density
    by_cases h : t ∈ Ico 0 T
    · have hτ := (ENNReal.ofReal_le_ofReal h.2.le).trans_lt ha
      rw [if_pos (show 0 ≤ t ∧ t < T ∧ ENNReal.ofReal t < τ from ⟨h.1, h.2, hτ⟩),
        Set.indicator_of_mem h]
      exact hq t h
    · rw [if_neg (show ¬ (0 ≤ t ∧ t < T ∧ ENNReal.ofReal t < τ) from
        fun x => h ⟨x.1, x.2.1⟩), Set.indicator_of_notMem h]
  have hf : Continuous (fun x => r x ^ 2) := hr.pow 2
  have hi : IntegrableOn (fun x => r x ^ 2) (Ico 0 T) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hp : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ico 0 T)] (fun x => r x ^ 2) :=
    Eventually.of_forall fun x => sq_nonneg (r x)
  rw [cost, hden, lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal hi hp, accrued,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (ν ^ 3)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : 0 < ν ^ 3), ENNReal.ofReal_pow hv.le,
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico]

/-- These are the physical hypotheses for the alternative in (72).
In particular no bound on total action or on a singular endpoint
appears in this structure. The unweighted identity uses signed flux. -/
structure EnergyData (ν K c E : ℝ) (τ : ℝ≥0∞) (q : ℝ → ℝ≥0∞) where
  energy : 0 ≤ E
  C : ℝ → ℝ
  D : ℝ → ℝ
  R : ℝ → ℝ
  flux : ℝ → ℝ
  continuous : ∀ u, 0 < u → ENNReal.ofReal u < τ → ContinuousOn R (Icc 0 u)
  read : ∀ t, 0 ≤ t → ENNReal.ofReal t < τ → q t = ENNReal.ofReal (R t ^ 2)
  test : ∀ t, 0 < t → ENNReal.ofReal t < τ → SelfPair K (C t) (D t) (R t) (flux t)
  diff : ∀ t, 0 < t → ENNReal.ofReal t < τ →
    HasDerivAt C (2 * flux t - 2 * ν * D t) t
  moving : ∀ t, 0 < t → ENNReal.ofReal t < τ → MovingTrace ν K c E t (C t)

namespace EnergyData

/-- Clip at the active right endpoint to use the ordinary FTC without
an extension assumption or a global integrability requirement. -/
def clipped (p : EnergyData ν K c E τ q) (u r : ℝ) : ℝ :=
  p.R (min u (max 0 r))

theorem clipped_eq (p : EnergyData ν K c E τ q) {t : ℝ} (ht : t ∈ Icc 0 U) :
    p.clipped U t = p.R t := by
  rw [clipped, max_eq_right ht.1, min_eq_right ht.2]

theorem clipped_continuous (p : EnergyData ν K c E τ q) (hu : 0 < U)
    (ha : ENNReal.ofReal U < τ) : Continuous (p.clipped U) := by
  have f : Continuous (fun r : ℝ => min U (max 0 r)) := by fun_prop
  exact (p.continuous U hu ha).comp_continuous f
    (fun r => ⟨le_min hu.le (le_max_left _ _), min_le_left _ _⟩)

theorem read_accrued (p : EnergyData ν K c E τ q) (hv : 0 < ν)
    (hu : 0 < U) (ha : ENNReal.ofReal U < τ) (ht : T ∈ Icc 0 U) :
    ENNReal.ofReal (accrued ν (p.clipped U) T) = cost ν τ q T := by
  apply accrued_eq_cost (p.clipped_continuous hu ha) hv ht.1
    ((ENNReal.ofReal_le_ofReal ht.2).trans_lt ha)
  intro r hr
  have hru := hr.2.le.trans ht.2
  rw [p.clipped_eq (show r ∈ Icc 0 U from ⟨hr.1, hru⟩)]
  exact p.read r hr.1 ((ENNReal.ofReal_le_ofReal hru).trans_lt ha)

theorem shift_deriv {f : ℝ → ℝ} {a s v : ℝ} (h : HasDerivAt f v (a + s)) :
    HasDerivAt (fun z => f (a + z)) v s := by
  have g : HasDerivAt (fun z : ℝ => a + z) 1 s := (hasDerivAt_id' s).const_add a
  simpa only [Function.comp_def, mul_one] using h.comp s g

def segment (p : EnergyData ν K c E τ q) (hv : 0 < ν) (hk : 0 < K)
    (ht : 0 < T) (htu : T < U) (ha : ENNReal.ofReal U < τ) :
    Weighted.Segment ν K (U - T) (p.C T) (cost ν τ q T) (cost ν τ q U) := by
  have hu := ht.trans htu
  have hdu := p.clipped_continuous hu ha
  have hshift (s : ℝ) (hs : s ∈ Icc 0 (U - T)) :
      0 < T + s ∧ T + s ≤ U :=
    ⟨add_pos_of_pos_of_nonneg ht hs.1, by linarith only [hs.2]⟩
  have hactive (s : ℝ) (hs : s ∈ Icc 0 (U - T)) :
      ENNReal.ofReal (T + s) < τ :=
    (ENNReal.ofReal_le_ofReal (hshift s hs).2).trans_lt ha
  have hdC (s : ℝ) (hs : s ∈ Icc 0 (U - T)) :=
    shift_deriv (p.diff (T + s) (hshift s hs).1 (hactive s hs))
  have hdA (s : ℝ) (hs : s ∈ Icc 0 (U - T)) :
      HasDerivAt (fun z => accrued ν (p.clipped U) (T + z))
        (p.R (T + s) ^ 2 / ν ^ 3) s := by
    have hh := shift_deriv (accrued_deriv hdu ν (T + s))
    rw [p.clipped_eq (show T + s ∈ Icc 0 U from
      ⟨(hshift s hs).1.le, (hshift s hs).2⟩)] at hh
    exact hh
  have pair (s : ℝ) (hs : s ∈ Ioo 0 (U - T)) :=
    p.test (T + s) (hshift s ⟨hs.1.le, hs.2.le⟩).1 (hactive s ⟨hs.1.le, hs.2.le⟩)
  refine {
    C := fun s => p.C (T + s)
    A := fun s => accrued ν (p.clipped U) (T + s)
    D := fun s => p.D (T + s)
    F := fun s => p.R (T + s) ^ 2
    rate := fun s => 2 * p.flux (T + s) - 2 * ν * p.D (T + s)
    initial := by simp only [add_zero]
    atStart := ?_
    atEnd := ?_
    nonneg := ?_
    conC := fun s hs => (hdC s hs).continuousAt.continuousWithinAt
    conA := fun s hs => (hdA s hs).continuousAt.continuousWithinAt
    derC := fun s hs => hdC s ⟨hs.1.le, hs.2.le⟩
    derA := fun s hs => hdA s ⟨hs.1.le, hs.2.le⟩
    signs := fun s hs => ⟨(pair s hs).nonnegC, (pair s hs).nonnegD⟩
    interpolate := fun s hs => (pair s hs).interpolate
    estimate := ?_
  }
  · simpa only [add_zero] using p.read_accrued (T := T) hv hu ha ⟨ht.le, htu.le⟩
  · simpa only [show T + (U - T) = U by ring] using
      p.read_accrued (T := U) hv hu ha ⟨hu.le, le_rfl⟩
  · simpa only [add_zero] using accrued_nonneg hv (p.clipped U) ht.le
  · intro s hs
    change 2 * p.flux (T + s) - 2 * ν * p.D (T + s) + 2 * ν * p.D (T + s) ≤
      2 * K * Real.sqrt (p.C (T + s)) * p.D (T + s)
    have hm := (le_abs_self (p.flux (T + s))).trans ((pair s hs).bound hk)
    linarith only [hm]

/-- Constructor for the full weighted path on every active strip. -/
def path (p : EnergyData ν K c E τ q) (hv : 0 < ν) (hk : 0 < K) (hc : 1 < c) :
    Weighted.Path ν K c E τ q where
  energy := p.energy
  C := p.C
  nonneg := fun t ht ha => (p.test t ht ha).nonnegC
  compact := by
    intro t ht ha
    exact (p.read_accrued (T := t) hv ht ha ⟨ht.le, le_rfl⟩).symm.le.trans_lt
      ENNReal.ofReal_lt_top
  weighted := fun t ht ha => (p.moving t ht ha).window hv hk hc p.energy ht
  segment := fun _ _ ht htu ha => p.segment hv hk ht htu ha

end EnergyData
end MMSMPhysical.TotalAction.Realize
end
