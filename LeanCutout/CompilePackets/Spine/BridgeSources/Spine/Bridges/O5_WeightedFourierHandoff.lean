import Spine.Bridges.O5_DyadicSpectralVolume
import Spine.Bridges.O5_LayerCakeTransfer
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # O5 common strong Fourier--Sobolev handoff

The low-frequency L¹ integral is controlled by weighted Cauchy--Schwarz
and the inverse-weight volume estimate. A finite polynomial-volume
constant gives a single positive real bound L, independent of the
field and cutoff. The actual low/high split can then be passed to
the strong layer-cake theorem.

All energy comparisons remain in ENNReal. The zero-energy case uses
the tail estimate with any positive amplitude upper bound, so no
division by zero and no separate zero-frequency reconstruction is
needed. The conclusion is a strong physical moment, not a weak-Lp
bound.

Native inverse transforms are supplied separately. This module is
an uncompiled source candidate.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

def FourierMoment {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ b : Z → ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ z,ENNReal.ofReal ((b z)^2)*ENNReal.ofReal ((ρ z)^m) ∂μ

def lowAmplitude {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ b : Z → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in lowFrequency ρ R,ENNReal.ofReal (b z) ∂μ

def inverseWeightVolume {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ : Z → ℝ) (m : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in lowFrequency ρ R,ENNReal.ofReal (((ρ z)^m)⁻¹) ∂μ

private theorem ofReal_sq_half (x : ℝ) (hx : 0 ≤ x) :
    (ENNReal.ofReal (x^2))^(1/2:ℝ) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_pow hx,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- Weighted Cauchy--Schwarz on the punctured low-frequency set.
The inverse weight is only evaluated in the proof at positive
frequencies. This is the actual L¹ amplitude, not an L² bound. -/
theorem lowAmplitude_le_weightedCS {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ b : Z → ℝ)
    (hρ : Measurable ρ) (hb : AEMeasurable b μ)
    (hb0 : ∀ z,0 ≤ b z) (m : ℕ) (R : ℝ) :
    lowAmplitude μ ρ b R ≤
      (FourierMoment μ ρ b m)^(1/2:ℝ) *
        (inverseWeightVolume μ ρ m R)^(1/2:ℝ) := by
  let S := lowFrequency ρ R
  let ν := μ.restrict S
  let F (z : Z) := ENNReal.ofReal ((b z)^2)*ENNReal.ofReal ((ρ z)^m)
  let G (z : Z) := ENNReal.ofReal (((ρ z)^m)⁻¹)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hρ).inter
      (measurableSet_le hρ measurable_const)
  have hF : AEMeasurable F ν :=
    ((hb.pow_const 2).ennreal_ofReal.mul
      (hρ.pow_const m).ennreal_ofReal.aemeasurable).mono_measure
        Measure.restrict_le_self
  have hG : AEMeasurable G ν := by
    have H : Measurable G := by unfold G; fun_prop
    exact H.aemeasurable
  have he : (∫⁻ z,ENNReal.ofReal (b z) ∂ν) =
      ∫⁻ z,(F z)^(1/2:ℝ)*(G z)^(1/2:ℝ) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    have hpos : 0 < (ρ z)^m := pow_pos hz.1 m
    have hprod : F z*G z = ENNReal.ofReal ((b z)^2) := by
      unfold F G
      rw [mul_assoc,← ENNReal.ofReal_mul hpos.le,mul_inv_cancel₀ hpos.ne',
        ENNReal.ofReal_one,mul_one]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      hprod,ofReal_sq_half _ (hb0 z)]
  unfold lowAmplitude inverseWeightVolume FourierMoment
  change (∫⁻ z,ENNReal.ofReal (b z) ∂ν) ≤
    (∫⁻ z,F z ∂μ)^(1/2:ℝ)*(∫⁻ z,G z ∂ν)^(1/2:ℝ)
  rw [he]
  exact (ENNReal.lintegral_mul_norm_pow_le hF hG
    (p:=1/2) (q:=1/2) (by norm_num) (by norm_num) (by norm_num)).trans
    (mul_le_mul_right'
      ((ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (1/2:ℝ))).2
        (setLIntegral_le_lintegral S F)) _)

/-- Turn the dyadic formula into a single positive real constant
for all radii. Its finiteness is proved before using toReal. -/
theorem inverseWeightVolume_uniform {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ : Z → ℝ) (hρ : Measurable ρ)
    (d m : ℕ) (hm : m < d) (V : ℝ≥0∞) (hV : V < ⊤)
    (hvol : ∀ R > 0,μ (lowFrequency ρ R) ≤ V*(ENNReal.ofReal R)^d) :
    ∃ L : ℝ,0 < L ∧ ∀ R > 0,
      inverseWeightVolume μ ρ m R ≤
        ENNReal.ofReal ((L * R^(((d-m:ℕ):ℝ)/2))^2) := by
  let q := ENNReal.ofReal ((1/2:ℝ)^(d-m))
  let C := V*ENNReal.ofReal ((2:ℝ)^m)*(1-q)⁻¹
  have hqR : (1/2:ℝ)^(d-m) < 1 := by
    cases he : d-m with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      have h := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
      linarith
  have hq : q < 1 := by
    simpa only [q,ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).2 hqR
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hV ENNReal.ofReal_lt_top)
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))
  let L := Real.sqrt (C.toReal+1)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hCL : C ≤ ENNReal.ofReal (L^2) := by
    calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC.ne).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [L]
        rw [Real.sq_sqrt (by positivity)]
        linarith
  refine ⟨L,hL,fun R hR => ?_⟩
  have H := weighted_lowFrequency_bound μ ρ hρ d m hm V hvol hR
  change inverseWeightVolume μ ρ m R ≤
    V*ENNReal.ofReal ((2:ℝ)^m*R^(d-m))*(1-q)⁻¹ at H
  have he :
      V*ENNReal.ofReal ((2:ℝ)^m*R^(d-m))*(1-q)⁻¹ =
        C*ENNReal.ofReal (R^(d-m)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    unfold C
    ac_rfl
  rw [he] at H
  calc
    _ ≤ C*ENNReal.ofReal (R^(d-m)) := H
    _ ≤ ENNReal.ofReal (L^2)*ENNReal.ofReal (R^(d-m)) :=
      mul_le_mul_right' hCL _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg L),mul_pow]
      congr 2
      rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
      congr 1
      ring

/-- A positive amplitude upper bound A and a fixed volume constant L
give the low-frequency bound at every cutoff. The conversion to Real
is justified by the finite right-hand side. -/
theorem lowAmplitude_toReal_le {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ b : Z → ℝ)
    (hρ : Measurable ρ) (hb : AEMeasurable b μ)
    (hb0 : ∀ z,0 ≤ b z) (m : ℕ)
    {A L R α : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : FourierMoment μ ρ b m ≤ ENNReal.ofReal (A^2))
    (hW : inverseWeightVolume μ ρ m R ≤ ENNReal.ofReal ((L*R^α)^2)) :
    lowAmplitude μ ρ b R < ⊤ ∧
      (lowAmplitude μ ρ b R).toReal ≤ A*L*R^α := by
  have H := lowAmplitude_le_weightedCS μ ρ b hρ hb hb0 m R
  have hLR : 0 ≤ L*R^α := mul_nonneg hL (Real.rpow_nonneg hR.le _)
  have hB : lowAmplitude μ ρ b R ≤ ENNReal.ofReal (A*L*R^α) := by
    calc
      _ ≤ (FourierMoment μ ρ b m)^(1/2:ℝ)*
        (inverseWeightVolume μ ρ m R)^(1/2:ℝ) := H
      _ ≤ (ENNReal.ofReal (A^2))^(1/2:ℝ)*
          (ENNReal.ofReal ((L*R^α)^2))^(1/2:ℝ) :=
        mul_le_mul'
          ((ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (1/2:ℝ))).2 hE)
          ((ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (1/2:ℝ))).2 hW)
      _ = _ := by
        rw [ofReal_sq_half A hA,ofReal_sq_half _ hLR,
          ← ENNReal.ofReal_mul hA,mul_assoc]
  refine ⟨hB.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hA hL)
    (Real.rpow_nonneg hR.le _))] using H'

/-- The receiving relation for an actual low/high decomposition.
The high energy is the complement of the physical frequency ball.
The scalar high part may be the norm of the inverse Fourier high
field. No pointwise Fourier series or joint-in-cutoff selection
is required. -/
def PhysicalFourierSplit {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (mμ : Measure Z) (f : X → ℝ) (ρ b : Z → ℝ) : Prop :=
  ∀ R > 0,∃ g : X → ℝ,
    (∀ᵐ x ∂μ,f x ≤ (lowAmplitude mμ ρ b R).toReal+g x) ∧
    (∫⁻ x,ENNReal.ofReal ((g x)^2) ∂μ) =
      ∫⁻ z in {z | R < ρ z},ENNReal.ofReal ((b z)^2) ∂mμ

private theorem weightedTail_of_ae_lowHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : AEMeasurable f μ)
    {t : ℝ} (ht : 0 < t)
    (h : ∀ᵐ x ∂μ,t < f x → t/2 ≤ g x) :
    μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
      4*(∫⁻ x,ENNReal.ofReal ((g x)^2) ∂μ) := by
  let F := hf.mk f
  have he : {x | t < f x} =ᵐ[μ] {x | t < F x} := by
    filter_upwards [hf.ae_eq_mk] with x hx
    change (t < f x) = (t < F x)
    rw [hx]
  rw [measure_congr he]
  apply weightedTail_of_lowHigh μ F g hf.measurable_mk ht
  filter_upwards [h,hf.ae_eq_mk] with x hx heq
  simpa only [← heq] using hx

/-- A fixed amplitude upper bound supplies the entire strong
Sobolev moment. Only the actual low/high split is assumed here;
the low-frequency weighted L¹ estimate is derived above. -/
theorem strongMoment_of_physicalFourierSplit_bound
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (mμ : Measure Z) (f : X → ℝ) (ρ b : Z → ℝ)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hρ : Measurable ρ) (hρ0 : ∀ z,0 ≤ ρ z)
    (hb : AEMeasurable b mμ) (hb0 : ∀ z,0 ≤ b z)
    (m : ℕ) {α p L A : ℝ} (hα : 0 < α) (hp : 2 < p)
    (hL : 0 < L) (hA : 0 < A) (hexp : α*(p-2) = (m:ℝ))
    (hE : FourierMoment mμ ρ b m ≤ ENNReal.ofReal (A^2))
    (hW : ∀ R > 0,inverseWeightVolume mμ ρ m R ≤
      ENNReal.ofReal ((L*R^α)^2))
    (hsplit : PhysicalFourierSplit μ mμ f ρ b) :
    (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) ≤
      ((4*ENNReal.ofReal p)*(ENNReal.ofReal ((2*L*A)^(p-2))*
        FourierMoment mμ ρ b m))/ENNReal.ofReal (p-2) := by
  let C := 2*L*A
  have hC : 0 < C := by dsimp [C]; positivity
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | t < f x} * ENNReal.ofReal (t^2) ≤
        4*(∫⁻ z in {z | t < C*(ρ z)^α},ENNReal.ofReal ((b z)^2) ∂mμ) := by
    let R := (t/C)^(1/α)
    have hR : 0 < R := Real.rpow_pos_of_pos (div_pos ht hC) _
    have hpow : R^α = t/C := by
      dsimp [R]
      rw [← Real.rpow_mul (by positivity : 0 ≤ t/C),
        show 1/α*α = 1 by field_simp [hα.ne'],Real.rpow_one]
    have hCR : C*R^α = t := by
      rw [hpow]
      field_simp [hC.ne']
    have hlow := (lowAmplitude_toReal_le mμ ρ b hρ hb hb0 m
      hA.le hL.le hR hE (hW R hR)).2
    have hl : (lowAmplitude mμ ρ b R).toReal ≤ t/2 := by
      have he : A*L*R^α = t/2 := by
        dsimp [C] at hCR
        linarith only [hCR,show 2*L*A*R^α = 2*(A*L*R^α) by ring]
      exact hlow.trans_eq he
    obtain ⟨g,hg,hhi⟩ := hsplit R hR
    have ht' : ∀ᵐ x ∂μ,t < f x → t/2 ≤ g x := by
      filter_upwards [hg] with x hx htx
      linarith only [hx,htx,hl]
    have H := weightedTail_of_ae_lowHigh μ f g hf ht ht'
    rw [hhi] at H
    have he : {z | R < ρ z} = {z | t < C*(ρ z)^α} := by
      ext z
      simp only [mem_setOf_eq]
      rw [← hCR,mul_lt_mul_left₀ hC,
        Real.rpow_lt_rpow_iff hR.le (hρ0 z) hα]
    rwa [he] at H
  exact strongMoment_of_fourierSplit μ mμ
    (fun z => ENNReal.ofReal ((b z)^2))
    (hb.pow_const 2).ennreal_ofReal f hf hf0 ρ hρ hρ0
    hC.le hα hp m hexp htail

/-- Strong physical p-moment with the exact finite spectral energy.
If the energy is zero, using A=1 first proves the moment is zero.
Otherwise choose A=sqrt(E). This retains the homogeneous scaling
and never divides by a zero amplitude. -/
theorem strongMoment_of_physicalFourierSplit
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (mμ : Measure Z) (f : X → ℝ) (ρ b : Z → ℝ)
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hρ : Measurable ρ) (hρ0 : ∀ z,0 ≤ ρ z)
    (hb : AEMeasurable b mμ) (hb0 : ∀ z,0 ≤ b z)
    (m : ℕ) {α p L : ℝ} (hα : 0 < α) (hp : 2 < p)
    (hL : 0 < L) (hexp : α*(p-2) = (m:ℝ))
    (hfin : FourierMoment mμ ρ b m < ⊤)
    (hW : ∀ R > 0,inverseWeightVolume mμ ρ m R ≤
      ENNReal.ofReal ((L*R^α)^2))
    (hsplit : PhysicalFourierSplit μ mμ f ρ b) :
    (∫⁻ x,ENNReal.ofReal ((f x)^p) ∂μ) ≤
      ((4*ENNReal.ofReal p)*
        (ENNReal.ofReal ((2*L*Real.sqrt (FourierMoment mμ ρ b m).toReal)^(p-2))*
          FourierMoment mμ ρ b m))/ENNReal.ofReal (p-2) := by
  let E := FourierMoment mμ ρ b m
  by_cases hzero : E = 0
  · have H := strongMoment_of_physicalFourierSplit_bound μ mμ f ρ b
      hf hf0 hρ hρ0 hb hb0 m hα hp hL (A:=1) zero_lt_one hexp
      (by change E ≤ _; rw [hzero]; exact zero_le) hW hsplit
    change _ ≤ ((4*ENNReal.ofReal p)*
      (ENNReal.ofReal ((2*L*1)^(p-2))*E))/ENNReal.ofReal (p-2) at H
    rw [hzero,mul_zero,mul_zero,ENNReal.zero_div] at H
    change _ ≤ ((4*ENNReal.ofReal p)*
      (ENNReal.ofReal ((2*L*Real.sqrt E.toReal)^(p-2))*E))/ENNReal.ofReal (p-2)
    simpa only [hzero,mul_zero,ENNReal.zero_div] using H
  · have hA : 0 < Real.sqrt E.toReal :=
      Real.sqrt_pos.2 (ENNReal.toReal_pos hzero hfin.ne)
    have hE : E ≤ ENNReal.ofReal ((Real.sqrt E.toReal)^2) := by
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hfin.ne]
    exact strongMoment_of_physicalFourierSplit_bound μ mμ f ρ b
      hf hf0 hρ hρ0 hb hb0 m hα hp hL hA hexp hE hW hsplit

#check @lowAmplitude_le_weightedCS
#check @inverseWeightVolume_uniform
#check @lowAmplitude_toReal_le
#check @strongMoment_of_physicalFourierSplit

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
