import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # O5 weighted spectral volume by dyadic shells

Independent of the other O5 candidates. A measurable radius with
polynomial volume growth supplies the inverse-power integral needed
in the low-frequency Fourier estimate. Only positive frequencies
are integrated, so the zero mode cannot contribute a spurious
inverse weight.

The integer weight m covers both applications m=1 and m=d-1.
The Euclidean growth bound uses the actual normalized 2*pi radius.
The integer lattice growth estimate is a separate specialization.

Source candidate only; no native compilation receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

def lowFrequency {A : Type*} (ρ : A → ℝ) (R : ℝ) : Set A :=
  {x | 0 < ρ x ∧ ρ x ≤ R}

def dyadicRadius (R : ℝ) (n : ℕ) : ℝ :=
  R * (1/2 : ℝ)^n

def frequencyShell {A : Type*} (ρ : A → ℝ) (R : ℝ) (n : ℕ) : Set A :=
  {x | dyadicRadius R (n+1) < ρ x ∧ ρ x ≤ dyadicRadius R n}

theorem dyadicRadius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < dyadicRadius R n := by
  unfold dyadicRadius
  positivity

theorem dyadicRadius_tendsto (R : ℝ) :
    Tendsto (dyadicRadius R) atTop (𝓝 0) := by
  simpa only [dyadicRadius,mul_zero] using
    (tendsto_const_nhds (x:=R)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1))

theorem lowFrequency_shell_cover {A : Type*} (ρ : A → ℝ) {R : ℝ}
    (x : A) (hx : x ∈ lowFrequency ρ R) :
    ∃ n : ℕ,x ∈ frequencyShell ρ R n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((dyadicRadius_tendsto R).eventually (Iio_mem_nhds hx.1))
  have H : ∀ n : ℕ,dyadicRadius R (n+1) < ρ x →
      ∃ j : ℕ,x ∈ frequencyShell ρ R j := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨0,hn,?_⟩
      simpa only [dyadicRadius,pow_zero,mul_one] using hx.2
    | succ n ih =>
      intro hn
      by_cases h : dyadicRadius R (n+1) < ρ x
      · exact ih h
      · exact ⟨n+1,hn,le_of_not_gt h⟩
  exact H N (hN (N+1) (Nat.le_succ N))

theorem frequencyShell_measurable {A : Type*} [MeasurableSpace A]
    (ρ : A → ℝ) (hρ : Measurable ρ) (R : ℝ) (n : ℕ) :
    MeasurableSet (frequencyShell ρ R n) :=
  (measurableSet_lt measurable_const hρ).inter
    (measurableSet_le hρ measurable_const)

private theorem dyadicRadius_succ (R : ℝ) (n : ℕ) :
    dyadicRadius R (n+1) = dyadicRadius R n / 2 := by
  simp only [dyadicRadius,pow_succ]
  ring

/-- Exact geometric ratio for the integer inverse weight m. -/
theorem dyadic_weight_product {d m : ℕ} (hm : m < d)
    {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ((dyadicRadius R (n+1))^m)⁻¹ * (dyadicRadius R n)^d =
      ((2:ℝ)^m * R^(d-m)) * (((1/2:ℝ)^(d-m))^n) := by
  have hn := (dyadicRadius_pos hR n).ne'
  have he : (dyadicRadius R n)^d =
      (dyadicRadius R n)^m * (dyadicRadius R n)^(d-m) := by
    rw [← pow_add,Nat.add_sub_of_le hm.le]
  rw [dyadicRadius_succ,div_pow,he]
  calc
    _ = (2:ℝ)^m * (dyadicRadius R n)^(d-m) := by
      field_simp [pow_ne_zero _ hn]
      <;> ring
    _ = _ := by
      have hh : ((1/2:ℝ)^n)^(d-m) = ((1/2:ℝ)^(d-m))^n := by
        rw [← pow_mul,Nat.mul_comm n (d-m),pow_mul]
      unfold dyadicRadius
      rw [mul_pow,hh]

/-- Polynomial low-frequency volume growth implies the exact
homogeneous inverse-weight power R^(d-m). No finiteness of the
ambient measure, and no global integrability of the inverse weight,
is assumed. -/
theorem weighted_lowFrequency_bound {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (ρ : A → ℝ) (hρ : Measurable ρ)
    (d m : ℕ) (hm : m < d) (V : ℝ≥0∞)
    (hvol : ∀ r > 0, μ (lowFrequency ρ r) ≤ V * (ENNReal.ofReal r)^d)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ x in lowFrequency ρ R, ENNReal.ofReal (((ρ x)^m)⁻¹) ∂μ) ≤
      V * ENNReal.ofReal ((2:ℝ)^m * R^(d-m)) *
        (1 - ENNReal.ofReal ((1/2:ℝ)^(d-m)))⁻¹ := by
  let c (n : ℕ) := ENNReal.ofReal (((dyadicRadius R (n+1))^m)⁻¹)
  let shells (n : ℕ) := frequencyShell ρ R n
  let f (n : ℕ) := (shells n).indicator (fun _ : A => c n)
  have hA (n : ℕ) : MeasurableSet (shells n) :=
    frequencyShell_measurable ρ hρ R n
  have hL : MeasurableSet (lowFrequency ρ R) :=
    (measurableSet_lt measurable_const hρ).inter
      (measurableSet_le hρ measurable_const)
  have hmajor (x : A) :
      (lowFrequency ρ R).indicator (fun y => ENNReal.ofReal (((ρ y)^m)⁻¹)) x ≤
        ∑' n,f n x := by
    by_cases hx : x ∈ lowFrequency ρ R
    · obtain ⟨n,hn⟩ := lowFrequency_shell_cover ρ x hx
      have hpos := dyadicRadius_pos hR (n+1)
      have hpow : (dyadicRadius R (n+1))^m ≤ (ρ x)^m :=
        pow_le_pow_left₀ hpos.le hn.1.le m
      have hw : ENNReal.ofReal (((ρ x)^m)⁻¹) ≤ c n :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hpos m) hpow)
      rw [Set.indicator_of_mem hx]
      exact hw.trans ((show c n = f n x by
        simp only [f,Set.indicator_of_mem hn]).le.trans (ENNReal.le_tsum n))
    · simpa only [Set.indicator_of_notMem hx] using
        (zero_le (∑' n,f n x))
  have hterm (n : ℕ) : (∫⁻ x,f n x ∂μ) ≤
      (V * ENNReal.ofReal ((2:ℝ)^m * R^(d-m))) *
        (ENNReal.ofReal ((1/2:ℝ)^(d-m)))^n := by
    have hs : shells n ⊆ lowFrequency ρ (dyadicRadius R n) :=
      fun x hx => ⟨(dyadicRadius_pos hR (n+1)).trans hx.1,hx.2⟩
    have hv := (measure_mono hs).trans (hvol _ (dyadicRadius_pos hR n))
    calc
      _ = c n * μ (shells n) := lintegral_indicator_const (hA n) _
      _ ≤ c n * (V * (ENNReal.ofReal (dyadicRadius R n))^d) :=
        mul_le_mul_left' hv _
      _ = _ := by
        rw [show c n * (V * (ENNReal.ofReal (dyadicRadius R n))^d) =
          V * (c n * (ENNReal.ofReal (dyadicRadius R n))^d) by ac_rfl]
        dsimp [c]
        rw [← ENNReal.ofReal_pow (dyadicRadius_pos hR n).le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg
            (dyadicRadius_pos hR (n+1)).le m)),dyadic_weight_product hm hR,
          ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
        ac_rfl
  calc
    _ = ∫⁻ x,(lowFrequency ρ R).indicator
        (fun y => ENNReal.ofReal (((ρ y)^m)⁻¹)) x ∂μ :=
      (lintegral_indicator hL _).symm
    _ ≤ ∫⁻ x,∑' n,f n x ∂μ := lintegral_mono hmajor
    _ = ∑' n,∫⁻ x,f n x ∂μ :=
      lintegral_tsum (fun n => (measurable_const.indicator (hA n)).aemeasurable)
    _ ≤ ∑' n,(V * ENNReal.ofReal ((2:ℝ)^m * R^(d-m))) *
        (ENNReal.ofReal ((1/2:ℝ)^(d-m)))^n :=
      ENNReal.tsum_le_tsum hterm
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

/-- Finiteness of the weighted low-frequency volume is derived
from m<d, not imposed separately. -/
theorem weighted_lowFrequency_lt_top {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (ρ : A → ℝ) (hρ : Measurable ρ)
    (d m : ℕ) (hm : m < d) (V : ℝ≥0∞) (hV : V < ⊤)
    (hvol : ∀ r > 0, μ (lowFrequency ρ r) ≤ V * (ENNReal.ofReal r)^d)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ x in lowFrequency ρ R, ENNReal.ofReal (((ρ x)^m)⁻¹) ∂μ) < ⊤ := by
  have hq : (1/2:ℝ)^(d-m) < 1 := by
    cases he : d-m with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      have h := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
      linarith
  have hq' : ENNReal.ofReal ((1/2:ℝ)^(d-m)) < 1 := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).2 hq
  exact (weighted_lowFrequency_bound μ ρ hρ d m hm V hvol hR).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hV ENNReal.ofReal_lt_top)
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq')))

/-- Concrete Euclidean volume constant for the native 2*pi
normalization, in the original full-volume measure. -/
theorem euclidean_lowFrequency_growth (d : ℕ) (hd : 0 < d) :
    ∀ R > 0,
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (lowFrequency (fun x : EuclideanSpace ℝ (Fin d) => 2*Real.pi*‖x‖) R)
      ≤ (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall 0 (1/(2*Real.pi))) * (ENNReal.ofReal R)^d := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro R hR
  have hπ : 0 < 2*Real.pi := by positivity
  have hs : lowFrequency (fun x : EuclideanSpace ℝ (Fin d) => 2*Real.pi*‖x‖) R
      ⊆ Metric.closedBall 0 (R/(2*Real.pi)) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (le_div_iff₀ hπ).2
    simpa only [mul_comm] using hx.2
  calc
    _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (R/(2*Real.pi))) := measure_mono hs
    _ = _ := by
      simp only [EuclideanSpace.volume_closedBall,Fintype.card_fin]
      rw [div_eq_mul_inv,ENNReal.ofReal_mul hR.le,mul_pow,one_div]
      ac_rfl

#check @weighted_lowFrequency_bound
#check @weighted_lowFrequency_lt_top
#check @euclidean_lowFrequency_growth

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
