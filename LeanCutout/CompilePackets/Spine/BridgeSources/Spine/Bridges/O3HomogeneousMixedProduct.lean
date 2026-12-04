import Spine.Bridges.O3RadialMoments
import Spine.Bridges.HomogeneousTensor

/-!
# O3.4: mixed homogeneous Fourier product

For p,q>0 and p+q=d, the L² convolution energy is bounded by the
product of the p/2 and q/2 homogeneous input energies. Split according
to the larger INPUT frequency and apply FourierProduct.boundAtInput
to both pieces. This avoids the divergent unsplit output kernel.

The concrete instances use p=1 and q=d-1, the exact orders needed
for the relative convection estimate. This file establishes the
spectral estimate, not the physical product readout or weak-strong
identity. Candidate source; native compilation is pending.
-/
namespace AttackOnStokes.Bridges.O3HomogeneousMixedProduct

open MeasureTheory Set Filter FourierProduct SobolevProduct
open O3RadialMoments
open scoped ENNReal
noncomputable section
set_option autoImplicit false

private theorem factor_sq (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    factor p r ^ 2 = ENNReal.ofReal (r^p) := by
  rw [factor,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg hr _)]

private theorem factor_cancel (p : ℕ) {r : ℝ} (hr : 0 < r) :
    factor p r * factor p r⁻¹ = 1 := by
  simp only [factor,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (pow_nonneg hr.le _),inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),Real.sqrt_one,ENNReal.ofReal_one]

private theorem pair_square (x y : ℝ≥0∞) :
    (x+y)^2 ≤ 4*(x^2+y^2) := by
  let m := max x y
  have hx : x ≤ m := le_max_left _ _
  have hy : y ≤ m := le_max_right _ _
  have hm : m^2 ≤ x^2+y^2 := by
    rcases le_total x y with h|h
    · rw [show m=y from max_eq_right h]
      exact le_add_left le_rfl
    · rw [show m=x from max_eq_left h]
      exact le_add_right le_rfl
  calc
    _ ≤ (m+m)^2 := pow_le_pow_left' (add_le_add hx hy) 2
    _ = 4*m^2 := by ring
    _ ≤ _ := mul_le_mul_left hm _

section General
variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (mu : Measure X) [SFinite mu]
    [mu.IsAddRightInvariant] [mu.IsAddLeftInvariant] [mu.IsNegInvariant]
    (rho : X → ℝ)

private def kernel (p q : ℕ) (z x : X) : ℝ≥0∞ :=
  factor p (rho x)⁻¹ * factor q (rho (z-x))⁻¹

/-- The first argument is the larger input frequency. -/
private def part (p q : ℕ) (z x : X) : ℝ≥0∞ :=
  if rho (z-x) ≤ rho x then kernel rho p q z x else 0

private theorem part_meas (hrho : Measurable rho) (p q : ℕ) :
    Measurable (Function.uncurry (part rho p q)) := by
  have hl := hrho.comp measurable_snd
  have hr := hrho.comp (measurable_fst.sub measurable_snd)
  have hk : Measurable (Function.uncurry (kernel rho p q)) := by
    unfold kernel factor Function.uncurry
    fun_prop (disch := assumption)
  exact Measurable.ite (measurableSet_le hr hl) hk measurable_const

private theorem cover (p q : ℕ) (z x : X) :
    kernel rho p q z x ≤ part rho p q z x + part rho q p z (z-x) := by
  by_cases h : rho (z-x) ≤ rho x
  · rw [part,if_pos h]
    exact le_add_right le_rfl
  · have h' : rho (z-(z-x)) ≤ rho (z-x) := by
      rw [sub_sub_cancel]
      exact le_of_not_ge h
    have e : kernel rho q p z (z-x) = kernel rho p q z x := by
      simp only [kernel,sub_sub_cancel,mul_comm]
    rw [part,if_neg h,zero_add,part,if_pos h',e]

/-- At fixed large input x, integrate the small input y=z-x.
The inverse q-moment grows only like |x|^p and cancels the other
weight exactly. No output-frequency row estimate is required. -/
private theorem column {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrho : Measurable rho) (hpos : ∀ x, 0 ≤ rho x)
    (C : ℝ≥0∞) (growth : Growth mu rho (p+q) C) (x : X) :
    (∫⁻ z, part rho p q z x ^2 ∂mu) ≤ C*ENNReal.ofReal ((2:ℝ)^(q+1)) := by
  by_cases hx : rho x=0
  · have e (z : X) : part rho p q z x=0 := by
      unfold part kernel
      rw [hx]
      split
      · simp [factor,zero_pow hp.ne']
      · rfl
    simp only [e,zero_pow (by decide : (2:ℕ) ≠ 0),lintegral_zero,zero_le]
  have hxpos : 0 < rho x := lt_of_le_of_ne (hpos x) (Ne.symm hx)
  let B := positiveBall rho (rho x)
  let f := fun y : X => ENNReal.ofReal ((rho y)⁻¹^q)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const hrho).inter (measurableSet_le hrho measurable_const)
  have e (z : X) : part rho p q z x ^2 =
      ENNReal.ofReal ((rho x)⁻¹^p) * B.indicator f (z-x) := by
    by_cases h : rho (z-x) ≤ rho x
    · by_cases hy : rho (z-x)=0
      · have hb : z-x ∉ B := by simp [B,positiveBall,hy]
        rw [part,if_pos h,indicator_of_notMem hb]
        simp [kernel,hy,factor,zero_pow hq.ne']
      · have hb : z-x ∈ B := ⟨lt_of_le_of_ne (hpos _) (Ne.symm hy),h⟩
        rw [part,if_pos h,indicator_of_mem hb,kernel,mul_pow,
          factor_sq _ (inv_nonneg.mpr (hpos _)),
          factor_sq _ (inv_nonneg.mpr (hpos _))]
    · have hb : z-x ∉ B := fun hy => h hy.2
      rw [part,if_neg h,indicator_of_notMem hb]
      simp
  have moment := inverse_moment_bound mu rho hp hrho C growth hxpos
  calc
    _ = ENNReal.ofReal ((rho x)⁻¹^p) * inverseMoment mu rho q (rho x) := by
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_right_eq_self (B.indicator f) x,lintegral_indicator hB] <;> rfl
    _ ≤ ENNReal.ofReal ((rho x)⁻¹^p) *
        ((C*ENNReal.ofReal ((2:ℝ)^(q+1)))*ENNReal.ofReal ((rho x)^p)) :=
      mul_le_mul_left moment _
    _ = _ := by
      calc
        _ = (C*ENNReal.ofReal ((2:ℝ)^(q+1))) *
            (ENNReal.ofReal ((rho x)⁻¹^p)*ENNReal.ofReal ((rho x)^p)) := by ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (hpos x)) _),
            inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hx),ENNReal.ofReal_one,mul_one]

private theorem part_integral_meas {p q : ℕ} (hrho : Measurable rho)
    {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    Measurable (convolutionPart mu (part rho p q) a b) :=
  (((ha.comp measurable_snd).mul (hb.comp (measurable_fst.sub measurable_snd))).mul
    (part_meas rho hrho p q)).lintegral_prod_right'

private theorem total_kernel_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrho : Measurable rho) (hpos : ∀ x, 0 ≤ rho x)
    (C : ℝ≥0∞) (growth : Growth mu rho (p+q) C)
    (a b : X → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ z, (convolutionPart mu (kernel rho p q) a b z)^2 ∂mu) ≤
      (4*(C*ENNReal.ofReal ((2:ℝ)^(q+1))+
          C*ENNReal.ofReal ((2:ℝ)^(p+1))))*
      (∫⁻ x,a x^2 ∂mu)*(∫⁻ y,b y^2 ∂mu) := by
  let P := convolutionPart mu (part rho p q) a b
  let Q := convolutionPart mu (part rho q p) b a
  have hP := part_meas rho hrho p q
  have hQ := part_meas rho hrho q p
  have hsw : Growth mu rho (q+p) C := by simpa only [Nat.add_comm q p] using growth
  have bound (z : X) : convolutionPart mu (kernel rho p q) a b z ≤ P z+Q z := by
    have flip : (∫⁻ x, a x*b (z-x)*part rho q p z (z-x) ∂mu) = Q z := by
      simpa only [Q,convolutionPart,sub_sub_cancel,mul_comm (b _) (a _)] using
        (lintegral_sub_left_eq_self (μ:=mu)
          (fun y => b y*a (z-y)*part rho q p z y) z)
    have hfirst : Measurable (fun x => a x*b (z-x)*part rho p q z x) :=
      (ha.mul (hb.comp (measurable_const.sub measurable_id))).mul
        (hP.comp (measurable_const.prodMk measurable_id))
    calc
      _ ≤ ∫⁻ x, a x*b (z-x)*(part rho p q z x+part rho q p z (z-x)) ∂mu :=
        lintegral_mono (fun x => mul_le_mul_right (cover rho p q z x) _)
      _ = _ := by
        simp_rw [mul_add]
        rw [lintegral_add_left hfirst,flip] <;> rfl
  have pMeas : Measurable P := part_integral_meas mu rho hrho ha hb
  have qMeas : Measurable Q := part_integral_meas mu rho hrho hb ha
  have pBound := boundAtInput (μ:=mu) (part rho p q) a b _ hP ha hb
    (column mu rho hp hq hrho hpos C growth)
  have qBound := boundAtInput (μ:=mu) (part rho q p) b a _ hQ hb ha
    (column mu rho hq hp hrho hpos C hsw)
  calc
    _ ≤ ∫⁻ z, 4*(P z^2+Q z^2) ∂mu :=
      lintegral_mono (fun z => (pow_le_pow_left' (bound z) 2).trans (pair_square ..))
    _ = 4*((∫⁻ z,P z^2 ∂mu)+(∫⁻ z,Q z^2 ∂mu)) := by
      rw [lintegral_const_mul 4 ((pMeas.pow_const _).add (qMeas.pow_const _)),
        lintegral_add_left (pMeas.pow_const _)]
    _ ≤ 4*((_)+(_)) := mul_le_mul_right (add_le_add pBound qBound) _
    _ = _ := by ring

/-- The mixed homogeneous product theorem, with complementary orders
and a finite constant whenever the physical frequency volume is finite
on bounded balls. The measure-zero origin, or the prescribed zero
lattice coefficient, is handled explicitly. -/
theorem calibrated {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hrho : Measurable rho) (hpos : ∀ x, 0 ≤ rho x)
    (C : ℝ≥0∞) (growth : Growth mu rho (p+q) C)
    (a b : X → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b)
    (za : ∀ᵐ x ∂mu, rho x=0 → a x=0)
    (zb : ∀ᵐ x ∂mu, rho x=0 → b x=0) :
    energy mu rho 0 (envelope mu a b) ≤
      (4*(C*ENNReal.ofReal ((2:ℝ)^(q+1))+
          C*ENNReal.ofReal ((2:ℝ)^(p+1))))*
      energy mu rho p a*energy mu rho q b := by
  let A (x : X) := factor p (rho x)*a x
  let B (x : X) := factor q (rho x)*b x
  have hA : Measurable A := by unfold A factor; fun_prop (disch := assumption)
  have hB : Measurable B := by unfold B factor; fun_prop (disch := assumption)
  have h := total_kernel_bound mu rho hp hq hrho hpos C growth A B hA hB
  have restore (k : ℕ) (v : ℝ≥0∞) (x : X) (hz : rho x=0 → v=0) :
      factor k (rho x)*v*factor k (rho x)⁻¹ = v := by
    by_cases hx : rho x=0
    · simp [hz hx]
    · rw [mul_right_comm,factor_cancel _ (lt_of_le_of_ne (hpos x) (Ne.symm hx)),one_mul]
  have read (z : X) : convolutionPart mu (kernel rho p q) A B z = envelope mu a b z := by
    unfold convolutionPart envelope
    apply lintegral_congr_ae
    have mp : MeasurePreserving (fun x => z-x) mu mu := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        (measurePreserving_add_left mu z).comp (Measure.measurePreserving_neg mu)
    filter_upwards [za,mp.quasiMeasurePreserving.ae zb] with x hx hy
    calc
      A x*B (z-x)*kernel rho p q z x =
        (A x*factor p (rho x)⁻¹)*(B (z-x)*factor q (rho (z-x))⁻¹) := by
          unfold kernel
          ac_rfl
      _ = _ := by
        rw [show A x*factor p (rho x)⁻¹=a x from restore p _ _ hx,
          show B (z-x)*factor q (rho (z-x))⁻¹=b (z-x) from restore q _ _ hy]
  simp only [read] at h
  simpa only [energy,factor,pow_zero,Real.sqrt_one,ENNReal.ofReal_one,one_mul,A,B]
    using h

end General

open FourierTrace

/-- Full physical frequency Lebesgue measure, with the exact angular
frequency radius and both low and high frequencies retained. -/
theorem euclidean (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ a b : Euclidean (n+2) → ℝ≥0∞, Measurable a → Measurable b →
        energy volume CriticalKernel.length 0 (envelope volume a b) ≤
          K*energy volume CriticalKernel.length 1 a*
            energy volume CriticalKernel.length (n+1) b := by
  obtain ⟨C,hC,hgrowth⟩ := O3RadialMoments.euclidean_growth (n+2) (by omega)
  let K := 4*(C*ENNReal.ofReal ((2:ℝ)^(n+2))+C*ENNReal.ofReal ((2:ℝ)^2))
  refine ⟨K,by dsimp [K]; finiteness,?_⟩
  intro a b ha hb
  let rho := @CriticalKernel.length (n+2)
  have hrho : Measurable rho := measurable_const.mul measurable_norm
  have hpos (x : Euclidean (n+2)) : 0 ≤ rho x := by
    dsimp [rho,CriticalKernel.length]; positivity
  have growth : Growth volume rho (1+(n+1)) C := by
    simpa only [show 1+(n+1)=n+2 by omega] using hgrowth
  have nz : ∀ᵐ x : Euclidean (n+2) ∂volume, rho x ≠ 0 := by
    filter_upwards [show ∀ᵐ x : Euclidean (n+2) ∂volume,x≠0 by rw [ae_iff]; simp] with x hx
    exact (show 0<rho x by dsimp [rho,CriticalKernel.length]; positivity).ne'
  exact calibrated volume rho (p:=1) (q:=n+1) (by omega) (by omega)
    hrho hpos C growth a b ha hb
    (nz.mono fun _ hx h => (hx h).elim)
    (nz.mono fun _ hx h => (hx h).elim)

/-- Counting measure on the actual mean-zero lattice; the origin is
not filled by an inhomogeneous low-frequency weight. -/
theorem periodic (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ a b : (Fin (n+2) → ℤ) → ℝ≥0∞, a 0=0 → b 0=0 →
        energy Measure.count latticeRadius 0 (envelope Measure.count a b) ≤
          K*energy Measure.count latticeRadius 1 a*
            energy Measure.count latticeRadius (n+1) b := by
  obtain ⟨C,hC,hgrowth⟩ := O3RadialMoments.periodic_growth n
  let K := 4*(C*ENNReal.ofReal ((2:ℝ)^(n+2))+C*ENNReal.ofReal ((2:ℝ)^2))
  refine ⟨K,by dsimp [K]; finiteness,?_⟩
  intro a b ha hb
  let rho := @latticeRadius (n+2)
  have hpos (x : Fin (n+2) → ℤ) : 0 ≤ rho x := by
    dsimp [rho,latticeRadius,CriticalKernel.length]; positivity
  have growth : Growth Measure.count rho (1+(n+1)) C := by
    simpa only [show 1+(n+1)=n+2 by omega] using hgrowth
  have nz (x : Fin (n+2) → ℤ) (hx : rho x=0) : x=0 := by
    have he : LatticeCriticalKernel.point x=0 := by
      simpa [rho,latticeRadius,CriticalKernel.length,Real.pi_ne_zero] using hx
    ext i
    have h := congrArg (fun v : Euclidean (n+2) => v i) he
    simpa [LatticeCriticalKernel.point] using h
  exact calibrated Measure.count rho (p:=1) (q:=n+1) (by omega) (by omega)
    (measurable_of_countable _) hpos C growth a b (measurable_of_countable _)
    (measurable_of_countable _) (.of_forall fun x hx => nz x hx ▸ ha)
    (.of_forall fun x hx => nz x hx ▸ hb)

#check @calibrated
#check @euclidean
#check @periodic
end
end AttackOnStokes.Bridges.O3HomogeneousMixedProduct
