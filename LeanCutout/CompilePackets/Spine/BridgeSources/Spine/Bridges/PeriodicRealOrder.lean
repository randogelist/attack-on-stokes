import Spine.Bridges.D2_TORUS
import Spine.Bridges.WR05C_L5_TRACE_Native
import Spine.Bridges.WR05C_L1
import Spine.Bridges.FourierProjection

/-! The real periodic Sobolev scale in every finite dimension and every real
order. The physical fields are distributions on ordinary smooth torus tests.
Counting measure omits the zero frequency, and the Bool selects either
the homogeneous or the inhomogeneous Laplacian weight. -/

namespace AttackOnStokes.Bridges.PeriodicDistributions
noncomputable section
open D2_TORUS FourierTrace ModifiedNSE UnitAddTorus Filter MeasureTheory
open scoped ENNReal BigOperators Topology ContDiff ComplexConjugate
variable {d : ℕ}

private theorem weight_nonneg (m : ℕ) (k : Frequency d) : 0 ≤ Primes.weight m k :=
  LatticeMoments.weight_nonneg _ _

/-- Scalar periodic smooth tests in Haar Fourier coordinates. -/
def testSpace (d : ℕ) : Submodule ℂ (Frequency d → ℂ) where
  carrier := {c | ∀ m : ℕ, Summable (fun k => Primes.weight m k * ‖c k‖)}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc m
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) _ ((hb m).add (hc m))
    intro k
    simp only [Pi.add_apply,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg _ _)
  smul_mem' := by
    intro z b hb m
    simpa only [Pi.smul_apply,norm_smul,mul_left_comm] using (hb m).mul_left ‖z‖

abbrev Test (d : ℕ) := ↥(testSpace d)

def testLevel (φ : Test d) (m : ℕ) : lp (fun _ : Frequency d => ℂ) 1 :=
  ⟨fun k => Primes.weight m k • φ.val k, memℓp_gen (by
    simp only [ENNReal.toReal_one,Real.rpow_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]
    exact φ.property m)⟩

@[instance_reducible] def testTopology (d : ℕ) : TopologicalSpace (Test d) :=
  TopologicalSpace.induced testLevel inferInstance

theorem norm_testLevel (φ : Test d) (m : ℕ) : ‖testLevel φ m‖ = ∑' k, Primes.weight m k * ‖φ.val k‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one,Real.rpow_one,one_div,inv_one]
  apply tsum_congr
  intro k
  change ‖Primes.weight m k • φ.val k‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]

theorem testLevel_sub (φ ψ : Test d) (m : ℕ) : testLevel (φ-ψ) m = testLevel φ m - testLevel ψ m := by
  ext k
  change (Primes.weight m k) • (φ.val k-ψ.val k) = (Primes.weight m k) • φ.val k-(Primes.weight m k) • ψ.val k
  rw [smul_sub]

def testValue (φ : Test d) : C(Torus d,ℂ) := wave φ.val

theorem absTest (φ : Test d) : Summable (fun k => ‖φ.val k‖) := by
  simpa only [Primes.weight,pow_zero,one_mul] using φ.property 0

@[simp] theorem test_coefficient (φ : Test d) (k : Frequency d) :
    mFourierCoeff (testValue φ) k = φ.val k := coefficient_wave (absTest φ) k

theorem test_smooth (φ : Test d) :
    ContDiff ℝ ∞ (fun x : Periodic.Space d => testValue φ (Periodic.quotientPoint x)) := by
  have he (x : Torus d) : testValue φ x = PhysicalFourierSynthesis.scalar φ.val x := wave_apply (absTest φ) x
  simp only [he]
  exact PhysicalFourierSynthesis.scalar_contDiff _ φ.property

/-- Every ordinary smooth test on the physical compact torus is represented,
and analysis uses the actual Haar coefficients. -/
theorem test_surjects {f : C(Torus d,ℂ)} (hf : ContDiff ℝ ∞ (fun x : Periodic.Space d => f (Periodic.quotientPoint x))) :
    ∃ φ : Test d, testValue φ = f := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hs : ContDiff ℝ ∞ (fun x : Fin d → ℝ => f (fun j => (x j : UnitAddCircle))) := hf.comp e.contDiff
  have rapid (m : ℕ) : Summable (fun k : Frequency d => Primes.weight m k * ‖mFourierCoeff f k‖) := by
    obtain ⟨C,H⟩ := DimensionInitial.scalar_coefficient_power_bound f hs (m+(d+1))
    exact LatticeMoments.moment_summable_of_power_bound _ _ C H
  let φ : Test d := ⟨mFourierCoeff f,rapid⟩
  refine ⟨φ,?_⟩
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  letI : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  have he : (testValue φ).toLp 2 volume ℂ = f.toLp 2 volume ℂ := by
    apply mFourierBasis.repr.injective
    apply Subtype.ext
    funext k
    simp only [mFourierBasis_repr,mFourierCoeff_toLp,test_coefficient]
    rfl
  exact ContinuousMap.toLp_injective (μ := volume) (p := 2) (𝕜 := ℂ) he

def monomial (k : Frequency d) : Test d :=
  ⟨Pi.single k 1, fun m => by
    classical
    apply summable_of_ne_finset_zero (s := {k})
    intro l hl
    simp [Pi.single_eq_of_ne (by simpa using hl : l ≠ k)]⟩

theorem monomial_value (k : Frequency d) : testValue (monomial k) = mFourier k := by
  classical
  unfold testValue wave
  rw [tsum_eq_single k]
  · simp [monomial]
  · intro l hl
    simp [monomial,Pi.single_eq_of_ne hl]
    exact zero_smul ℂ (mFourier l)

def partialTest (j : Fin d) (φ : Test d) : Test d :=
  ⟨fun k => PhysicalFourierSynthesis.derivativeSymbol j k * φ.val k,
    PhysicalFourierSynthesis.derivative_moments φ.val φ.property j⟩

/-- Each weak derivative uses the ordinary coordinate derivative on physical
real test values, including the real part of an arbitrary complex test. -/
theorem partialTest_real (j : Fin d) (φ : Test d) (x : Torus d) :
    (testValue (partialTest j φ) x).re = Periodic.coordinateDerivative (fun z => (testValue φ z).re) j x := by
  have he (ψ : Test d) (z : Torus d) : testValue ψ z = PhysicalFourierSynthesis.scalar ψ.val z := wave_apply (absTest ψ) z
  simp only [he]
  exact (PhysicalFourierSynthesis.coordinateDerivative_scalar φ.val φ.property j x).symm

def Polynomial (a : Frequency d → ℂ) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k, ‖a k‖ ≤ C * Primes.weight m k

@[simp] theorem weight_neg (m : ℕ) (k : Frequency d) : Primes.weight m (-k) = Primes.weight m k := by
  simp [Primes.weight]

def pairing (a : Frequency d → ℂ) (φ : Test d) := ∑' k, a (-k) * φ.val k

theorem pairing_summable {a : Frequency d → ℂ} (ha : Polynomial a) (φ : Test d) :
    Summable (fun k : Frequency d => a (-k)*φ.val k) := by
  obtain ⟨m,C,hC,h⟩ := ha
  apply Summable.of_norm_bounded ((φ.property m).mul_left C)
  intro k
  rw [norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [weight_neg] using h (-k)

theorem pairing_bound {a : Frequency d → ℂ} {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖a k‖ ≤ C * Primes.weight m k) (φ : Test d) :
    ‖pairing a φ‖ ≤ C * ‖testLevel φ m‖ := by
  have sm : Summable (fun k : Frequency d => ‖a (-k)*φ.val k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((φ.property m).mul_left C)
    intro k
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [weight_neg] using h (-k)) (norm_nonneg _)
  apply (norm_tsum_le_tsum_norm sm).trans
  rw [norm_testLevel,←tsum_mul_left]
  apply sm.tsum_le_tsum _ ((φ.property m).mul_left C)
  intro k
  rw [norm_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa only [weight_neg] using h (-k)) (norm_nonneg _)

def pairingLinear {a : Frequency d → ℂ} (ha : Polynomial a) : Test d →ₗ[ℂ] ℂ where
  toFun := pairing a
  map_add' φ ψ := by
    unfold pairing
    simp only [Submodule.coe_add,Pi.add_apply,mul_add,(pairing_summable ha φ).tsum_add (pairing_summable ha ψ)]
  map_smul' z φ := by
    unfold pairing
    simp [mul_left_comm _ z,tsum_mul_left]

abbrev Distribution (d : ℕ) :=
  letI : TopologicalSpace (Test d) := testTopology d
  Test d →L[ℂ] ℂ

def distribution {a : Frequency d → ℂ} (ha : Polynomial a) : Distribution d := by
  letI : TopologicalSpace (Test d) := testTopology d
  refine ⟨pairingLinear ha,?_⟩
  obtain ⟨m,C,hC,h⟩ := ha
  have hi : Topology.IsInducing (@testLevel d) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro φ
  have hu := tendsto_pi_nhds.mp (hi.tendsto_nhds_iff.mp (tendsto_id : Tendsto id (𝓝 φ) (𝓝 φ))) m
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hd.const_mul C)
  intro ψ
  change ‖pairingLinear _ ψ - pairingLinear _ φ‖ ≤ C * ‖testLevel ψ m-testLevel φ m‖
  rw [←map_sub,←testLevel_sub]
  exact pairing_bound hC h (ψ-φ)

@[simp] theorem distribution_apply {a : Frequency d → ℂ} (ha : Polynomial a) (φ : Test d) :
    distribution ha φ = pairing a φ := rfl

theorem distribution_monomial {a : Frequency d → ℂ} (ha : Polynomial a) (k : Frequency d) :
    distribution ha (monomial (-k)) = a k := by
  classical
  rw [distribution_apply,pairing,tsum_eq_single (-k)]
  · simp [monomial]
  · intro l hl
    simp [monomial,Pi.single_eq_of_ne hl]

def conjugateTest (φ : Test d) : Test d := ⟨fun k => conj (φ.val (-k)),fun m => by
  have h := (Equiv.neg (Frequency d)).summable_iff.mpr (φ.property m)
  simpa [Function.comp_def,Primes.weight] using h⟩

theorem conjugateTest_value (φ : Test d) (x : Torus d) : testValue (conjugateTest φ) x = conj (testValue φ x) := by
  rw [show testValue (conjugateTest φ) x = _ from wave_apply (absTest (conjugateTest φ)) x,
    show testValue φ x = _ from wave_apply (absTest φ) x,Complex.conj_tsum]
  rw [←tsum_comp_neg (fun k : Frequency d => conj (mFourier k x * φ.val k))]
  apply tsum_congr
  intro k
  simp [conjugateTest,mFourier_neg]

def RealDistribution (u : Distribution d) := ∀ φ : Test d, u (conjugateTest φ) = conj (u φ)

theorem distribution_real_iff {a : Frequency d → ℂ} (ha : Polynomial a) :
    RealDistribution (distribution ha) ↔ ∀ k, a (-k) = conj (a k) := by
  constructor
  · intro h k
    have H := h (monomial (-k))
    have hm : conjugateTest (monomial (-k)) = monomial k := by
      ext l
      by_cases hl : l=k
      · subst l; simp [conjugateTest,monomial]
      · simp [conjugateTest,monomial,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne (show -l ≠ -k from fun e => hl (neg_injective e))]
    rw [hm,distribution_monomial] at H
    have hc : distribution ha (monomial k) = a (-k) := by simpa only [neg_neg] using distribution_monomial ha (-k)
    exact hc.symm.trans H
  · intro h φ
    simp only [distribution_apply,pairing,Complex.conj_tsum]
    rw [←tsum_comp_neg (fun k : Frequency d => conj (a (-k)*φ.val k))]
    apply tsum_congr
    intro k
    simp [conjugateTest,h k]

def DivergenceFree (u : Fin d → Distribution d) := ∀ φ : Test d, ∑ i, u i (partialTest i φ) = 0

theorem divergence_iff {a : Fin d → Frequency d → ℂ} (ha : ∀ i, Polynomial (a i)) :
    DivergenceFree (fun i => distribution (ha i)) ↔ ∀ k, ∑ i, (k i : ℂ)*a i k = 0 := by
  have divFormula (φ : Test d) : (∑ i, distribution (ha i) (partialTest i φ)) =
      ∑' k : Frequency d, (2*(Real.pi : ℂ)*Complex.I)*φ.val k*(∑ i, (k i : ℂ)*a i (-k)) := by
    simp only [distribution_apply,pairing]
    rw [←Summable.tsum_finsetSum (fun i (_ : i ∈ Finset.univ) => pairing_summable (ha i) (partialTest i φ))]
    apply tsum_congr
    intro k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change a j (-k)*(PhysicalFourierSynthesis.derivativeSymbol j k*φ.val k) = _
    unfold PhysicalFourierSynthesis.derivativeSymbol; push_cast; ring
  constructor
  · intro h k
    have H := divFormula (monomial (-k))
    rw [h] at H
    rw [tsum_eq_single (-k)] at H
    · simp [monomial] at H
      simpa using H
    · intro l hl
      simp [monomial,Pi.single_eq_of_ne hl]
  · intro h φ
    rw [divFormula]
    have hz (k : Frequency d) : (∑ i, (k i : ℂ)*a i (-k)) = 0 := by
      simpa only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] using h (-k)
    simp only [hz,mul_zero,tsum_zero]

private def testLayerMap (m : ℕ) : Test d →ₗ[ℂ] lp (fun _ : Frequency d => ℂ) 1 where
  toFun φ := testLevel φ m
  map_add' φ ψ := by
    ext k
    change (Primes.weight m k) • (φ.val k+ψ.val k) = (Primes.weight m k) • φ.val k + (Primes.weight m k) • ψ.val k
    rw [smul_add]
  map_smul' z φ := by
    ext k
    change (Primes.weight m k) • (z * φ.val k) = z * ((Primes.weight m k) • φ.val k)
    simp [Complex.real_smul,mul_left_comm]

theorem test_fourier_expansion (φ : Test d) :
    letI : TopologicalSpace (Test d) := testTopology d
    HasSum (fun k : Frequency d => φ.val k • monomial k) φ := by
  letI : TopologicalSpace (Test d) := testTopology d
  have hi : Topology.IsInducing (@testLevel d) := ⟨rfl⟩
  apply hi.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds]
  intro m
  have h := lp.hasSum_single (p := (1 : ℝ≥0∞)) (by norm_num) (testLevel φ m)
  apply h.congr'
  filter_upwards with S
  change (∑ k ∈ S, lp.single 1 k (testLevel φ m k)) = testLayerMap m (∑ k ∈ S, φ.val k • monomial k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  ext l
  by_cases e : l=k
  · subst l
    simp [testLayerMap,testLevel,monomial,lp.single_apply,Complex.real_smul,mul_comm]
  · simp [testLayerMap,testLevel,monomial,lp.single_apply,Pi.single_eq_of_ne e,e]

abbrev H (d : ℕ) (hom : Bool) := Field (periodic d hom)

def scalarCoeff (h : Bool) (r : ℝ) (b : H d h) (i : Fin d) (k : Frequency d) : ℂ :=
  if hk : k = 0 then 0 else (((periodic d h).m ⟨k,hk⟩)^(-r/2) : ℝ) • b ⟨k,hk⟩ i

theorem pointNorm (h : Bool) (b : H d h) (k : Lattice d) : ‖b k‖ ≤ ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq b,L2.inner_def]
  have hi := (Lp.memLp b).integrable_norm_pow (p:=2) (by decide)
  have HH := setIntegral_le_integral (s:={k}) hi (.of_forall fun _ => sq_nonneg _)
  change (∫ ξ in {k}, ‖b ξ‖^2 ∂Measure.count) ≤ _ at HH
  simpa [real_inner_self_eq_norm_sq] using HH

private theorem weight_polynomial (h : Bool) (r : ℝ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : Lattice d, ((periodic d h).m k)^(-r/2) ≤ C*Primes.weight m k.val := by
  let N := ⌈-r/2⌉₊
  let B : ℝ := 1+4*Real.pi^2
  refine ⟨2*N,B^N,by dsimp [B]; positivity,?_⟩
  intro k
  let S := ∑ j : Fin d, |(k.val j : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsum : (∑ j, (k.val j : ℝ)^2) ≤ S^2 := by
    calc
      _ = ∑ j, |(k.val j : ℝ)| * |(k.val j : ℝ)| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←sq,sq_abs]
      _ ≤ ∑ j, |(k.val j : ℝ)| * S := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => abs_nonneg (k.val l : ℝ)) (Finset.mem_univ j)) (abs_nonneg _))
      _ = _ := by rw [←Finset.sum_mul]; ring
  have hm : (periodic d h).m k ≤ B*(1+S)^2 := by
    change (if h then (0 : ℝ) else 1)+4*Real.pi^2*(∑ j, (k.val j : ℝ)^2) ≤ B*(1+S)^2
    have hh := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 4*Real.pi^2 by positivity)
    dsimp [B]
    cases h <;> simp only [Bool.false_eq_true,if_false,if_true] <;> nlinarith [Real.pi_pos,sq_nonneg S]
  calc
    _ ≤ ((periodic d h).m k) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le ((periodic d h).one_le k) (Nat.le_ceil _)
    _ = ((periodic d h).m k)^N := Real.rpow_natCast _ _
    _ ≤ (B*(1+S)^2)^N := pow_le_pow_left₀ (zero_le_one.trans ((periodic d h).one_le k)) hm _
    _ = _ := by simp [Primes.weight,S,mul_pow,pow_mul]

theorem scalarCoeff_polynomial (h : Bool) (r : ℝ) (b : H d h) (i : Fin d) :
    Polynomial (scalarCoeff h r b i) := by
  obtain ⟨m,C,hC,hB⟩ := weight_polynomial (d:=d) h r
  refine ⟨m,C*‖b‖,mul_nonneg hC (norm_nonneg _),?_⟩
  intro k
  by_cases hk : k=0
  · subst k; simp [scalarCoeff,Primes.weight,mul_nonneg hC (norm_nonneg _)]
  · let l : Lattice d := ⟨k,hk⟩
    rw [scalarCoeff,dif_neg hk,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ((periodic d h).one_le _)) _)]
    calc
      _ ≤ (C*Primes.weight m k)*‖b‖ :=
        mul_le_mul (hB l) ((PiLp.norm_apply_le (b l) i).trans (pointNorm h b l)) (norm_nonneg _) (mul_nonneg hC (LatticeMoments.weight_nonneg _ _))
      _ = _ := by ring

def inversePhysical (h : Bool) (r : ℝ) (b : H d h) : Fin d → Distribution d :=
  fun i => distribution (scalarCoeff_polynomial h r b i)

theorem physical_coefficient (h : Bool) (r : ℝ) (b : H d h) (i : Fin d) (k : Frequency d) :
    inversePhysical h r b i (monomial (-k)) = scalarCoeff h r b i k := distribution_monomial _ k

def hermitianSet (h : Bool) : Set (H d h) :=
  {b | ∀ k : Lattice d, ∀ i, b ((periodic d h).reflect k) i = conj (b k i)}
def transverseSet (h : Bool) : Set (H d h) :=
  {b | ∀ k : Lattice d, ∑ i, (k.val i : ℂ)*b k i = 0}

theorem distribution_reality (h : Bool) (r : ℝ) (b : H d h) :
    (∀ i, RealDistribution (inversePhysical h r b i)) ↔ b ∈ hermitianSet h := by
  simp only [inversePhysical,distribution_real_iff]
  constructor
  · intro H k i
    have hv := H i k.val
    have hn : -k.val ≠ 0 := neg_ne_zero.mpr k.property
    simp only [scalarCoeff,dif_neg hn,dif_neg k.property,Complex.real_smul,map_mul,Complex.conj_ofReal] at hv
    let l := (periodic d h).reflect k
    change (((periodic d h).m l ^ (-r/2) : ℝ) : ℂ) * b l i =
      (((periodic d h).m k ^ (-r/2) : ℝ) : ℂ) * conj (b k i) at hv
    rw [(periodic d h).even k] at hv
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le ((periodic d h).one_le k)) (-r/2)).ne') hv
  · intro H i k
    by_cases hk : k=0
    · subst k; simp [scalarCoeff]
    · let l : Lattice d := ⟨k,hk⟩
      change scalarCoeff h r b i (-l.val) = conj (scalarCoeff h r b i l.val)
      simp only [scalarCoeff,dif_neg l.property,dif_neg (neg_ne_zero.mpr l.property),Complex.real_smul,map_mul,Complex.conj_ofReal]
      change (((periodic d h).m ((periodic d h).reflect l) ^ (-r/2) : ℝ) : ℂ) * b ((periodic d h).reflect l) i = _
      rw [(periodic d h).even,H l i]

theorem distribution_divergence (h : Bool) (r : ℝ) (b : H d h) :
    DivergenceFree (inversePhysical h r b) ↔ b ∈ transverseSet h := by
  rw [show DivergenceFree (inversePhysical h r b) ↔ _ from divergence_iff (fun i => scalarCoeff_polynomial h r b i)]
  constructor
  · intro H k
    have hv := H k.val
    simp only [scalarCoeff,dif_neg k.property,Complex.real_smul,mul_left_comm (↑(k.val _) : ℂ),←Finset.mul_sum] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans_le ((periodic d h).one_le k)) (-r/2)).ne')
  · intro H k
    by_cases hk : k=0
    · subst k; simp
    · let l : Lattice d := ⟨k,hk⟩
      simp only [scalarCoeff,dif_neg hk,Complex.real_smul,mul_left_comm (↑(k _) : ℂ),←Finset.mul_sum]
      rw [H l,mul_zero]

theorem distribution_ext {u v : Distribution d} (h : ∀ k : Frequency d, u (monomial (-k)) = v (monomial (-k))) :
    u = v := by
  letI : TopologicalSpace (Test d) := testTopology d
  ext1 φ
  have sm := test_fourier_expansion φ
  have hu := (u.continuous.tendsto φ).comp sm
  have hv := (v.continuous.tendsto φ).comp sm
  apply tendsto_nhds_unique hu
  apply hv.congr
  intro S
  change v (∑ k ∈ S, φ.val k • monomial k) = u (∑ k ∈ S, φ.val k • monomial k)
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [show v (monomial k) = u (monomial k) from by simpa only [neg_neg] using (h (-k)).symm]

def fourierAmplitude (u : Fin d → Distribution d) (k : Frequency d) : Velocity d :=
  WithLp.toLp 2 (fun i => u i (monomial (-k)))

def normalized (h : Bool) (s : ℝ) (u : Fin d → Distribution d) (k : Lattice d) : Velocity d :=
  ((periodic d h).m k ^ (s/2) : ℝ) • fourierAmplitude u k.val

abbrev normFinite (h : Bool) (s : ℝ) (u : Fin d → Distribution d) := MemLp (normalized h s u) 2 (periodic d h).μ

def fourier (h : Bool) (s : ℝ) (u : Fin d → Distribution d) : H d h := by
  classical
  exact if hf : normFinite h s u then hf.toLp _ else 0

def physical (h : Bool) (s : ℝ) : Set (Fin d → Distribution d) := {u |
  normFinite h s u ∧ fourierAmplitude u 0 = 0 ∧ (∀ i, RealDistribution (u i)) ∧ DivergenceFree u}

theorem fourier_at {h : Bool} {s : ℝ} {u : Fin d → Distribution d}
    (hu : normFinite h s u) (k : Lattice d) : fourier h s u k = normalized h s u k := by
  classical
  have he : fourier h s u = hu.toLp (normalized h s u) := dif_pos hu
  rw [he]
  exact Measure.ae_count_iff.mp hu.coeFn_toLp k

private theorem scale_cancel (h : Bool) (s : ℝ) (k : Lattice d) :
    (periodic d h).m k ^ (s/2) * (periodic d h).m k ^ (-s/2) = 1 := by
  rw [←Real.rpow_add (zero_lt_one.trans_le ((periodic d h).one_le _))]
  rw [show s/2 + -s/2 = 0 by ring,Real.rpow_zero]

theorem normalized_inverse (h : Bool) (s : ℝ) (b : H d h) (k : Lattice d) :
    normalized h s (inversePhysical h s b) k = b k := by
  ext i
  simp only [normalized,PiLp.smul_apply,fourierAmplitude,WithLp.ofLp_toLp,physical_coefficient,
    scalarCoeff,dif_neg k.property,smul_smul,scale_cancel,one_smul]

theorem inverse_normFinite (h : Bool) (s : ℝ) (b : H d h) : normFinite h s (inversePhysical h s b) := by
  change MemLp (normalized h s (inversePhysical h s b)) 2 Measure.count
  rw [funext (normalized_inverse h s b)]
  exact Lp.memLp b

theorem right_inverse (h : Bool) (s : ℝ) (b : H d h) : fourier h s (inversePhysical h s b) = b := by
  apply Lp.ext
  exact .of_forall (fun k => (fourier_at (inverse_normFinite _ _ _) k).trans (normalized_inverse _ _ _ k))

theorem left_inverse {h : Bool} {s : ℝ} {u : Fin d → Distribution d} (hu : normFinite h s u)
    (hz : fourierAmplitude u 0 = 0) : inversePhysical h s (fourier h s u) = u := by
  funext i
  apply distribution_ext
  intro k
  rw [physical_coefficient]
  by_cases hk : k=0
  · subst k
    simpa [scalarCoeff,fourierAmplitude] using (congrArg (fun z : Velocity d => z i) hz).symm
  · let l : Lattice d := ⟨k,hk⟩
    rw [scalarCoeff,dif_neg hk,fourier_at hu]
    change ((periodic d h).m l ^ (-s/2) : ℝ) • (((periodic d h).m l ^ (s/2) : ℝ) • u i (monomial (-k))) = _
    rw [smul_smul,mul_comm,scale_cancel,one_smul]

private def point (h : Bool) (k : Lattice d) : H d h →L[ℝ] Velocity d :=
  let L : H d h →ₗ[ℝ] Velocity d := {
    toFun b := b k
    map_add' x y := Measure.ae_count_iff.mp (Lp.coeFn_add x y) k
    map_smul' c x := Measure.ae_count_iff.mp (Lp.coeFn_smul c x) k }
  L.mkContinuous 1 (fun b => by change ‖b k‖ ≤ 1*‖b‖; rw [one_mul]; exact pointNorm h b k)

theorem closed_hermitian (h : Bool) : IsClosed (hermitianSet (d:=d) h) := by
  change IsClosed {b : H d h | ∀ k : Lattice d, ∀ i, b ((periodic d h).reflect k) i = conj (b k i)}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_eq ((PiLp.continuous_apply 2 _ i).comp (point h _).continuous)
    (Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i).comp (point h _).continuous))

theorem closed_transverse (h : Bool) : IsClosed (transverseSet (d:=d) h) := by
  change IsClosed {b : H d h | ∀ k : Lattice d, ∑ i, (k.val i : ℂ)*b k i = 0}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  have c (i : Fin d) : Continuous (fun b : H d h => (k.val i : ℂ)*(b k i)) :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp (point h _).continuous)
  exact isClosed_eq (continuous_finsetSum _ (fun i _ => c i)) continuous_const

def retained (d : ℕ) (n : ℕ) := {k : Lattice d | latticeEigen k ≤ (n : ℝ)}
def cutoff (h : Bool) (n : ℕ) (b : H d h) : H d h :=
  ((Lp.memLp b).indicator (s := retained d n) ((Set.to_countable _).measurableSet)).toLp _

theorem cutoff_at (h : Bool) (n : ℕ) (b : H d h) (k : Lattice d) :
    cutoff h n b k = if latticeEigen k ≤ (n : ℝ) then b k else 0 := by
  rw [cutoff]
  exact Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) k

theorem cutoff_admissible (h : Bool) (n : ℕ) {b : H d h} (hb : b ∈ hermitianSet h ∩ transverseSet h) :
    cutoff h n b ∈ hermitianSet h ∩ transverseSet h := by
  constructor
  · intro k i
    rw [cutoff_at,cutoff_at]
    have he : latticeEigen ((periodic d h).reflect k) = latticeEigen k := by simp [periodic,latticeEigen]
    rw [he]; split <;> simp [hb.1 k i]
  · intro k
    rw [cutoff_at]; split <;> simp [hb.2 k]

theorem cutoff_strong (h : Bool) {b : H d h} (hb : b ∈ hermitianSet h ∩ transverseSet h) :
    Tendsto (fun n => cutoff h n b) atTop (𝓝 b) := by
  let M := periodic d h
  have had : admissible M b := Measure.ae_count_iff.mpr (fun k => ⟨hb.1 k,hb.2 k⟩)
  let x : solenoidal M := ⟨b,had⟩
  let j (n : ℕ) := n + (if h then 0 else 1)
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop_mono (f := id) (fun n => show n ≤ n + _ from Nat.le_add_right _ _)
    exact tendsto_id
  have H := (continuous_subtype_val.tendsto x).comp (((scale M).strong x).comp hj)
  apply H.congr
  intro n
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  change (multiplier M (cut M (j n)) x).val k = cutoff h n b k
  rw [Measure.ae_count_iff.mp (multiplier_ae M (cut M (j n)) x) k,cutoff_at]
  have hcut : M.m k ≤ (j n : ℝ) ↔ latticeEigen k ≤ n := by
    cases h <;> simp [M,periodic,j] <;> constructor <;> intro H <;> linarith
  by_cases he : latticeEigen k ≤ n <;> simp [cut,hcut,he,x]

def raw (h : Bool) (s : ℝ) (b : H d h) (k : Lattice d) : Velocity d :=
  ((periodic d h).m k ^ (-s/2) : ℝ) • b k

def energy (h : Bool) (r : ℝ) (v : Lattice d → Velocity d) := ∫ k, (periodic d h).m k ^ r * ‖v k‖^2 ∂Measure.count

theorem amplitude_inverse (h : Bool) (s : ℝ) (b : H d h) (k : Lattice d) :
    fourierAmplitude (inversePhysical h s b) k.val = raw h s b k := by
  ext i
  exact (physical_coefficient h s b i k.val).trans (by simp [scalarCoeff,k.property,raw])

theorem level_norm (h : Bool) (s : ℝ) (b : H d h) (hb : b ∈ hermitianSet h ∩ transverseSet h) :
    ‖b‖^2 = energy h s (raw h s b) :=
  weighted_norm (periodic d h) s ⟨b,Measure.ae_count_iff.mpr (fun k => ⟨hb.1 k,hb.2 k⟩)⟩

theorem physical_inverse (h : Bool) (s : ℝ) {b : H d h} (hb : b ∈ hermitianSet h ∩ transverseSet h) :
    inversePhysical h s b ∈ physical h s := by
  refine ⟨inverse_normFinite h s b,?_,(distribution_reality h s b).mpr hb.1,(distribution_divergence h s b).mpr hb.2⟩
  ext i
  change inversePhysical h s b i (monomial (-(0 : Frequency d))) = 0
  rw [physical_coefficient]
  simp [scalarCoeff]

theorem bijection (h : Bool) (s : ℝ) :
    Set.BijOn (fourier h s) (physical (d:=d) h s) (hermitianSet h ∩ transverseSet h) := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have H := left_inverse hu.1 hu.2.1
    refine ⟨(distribution_reality h s _).mp ?_,(distribution_divergence h s _).mp ?_⟩
    · rw [H]; exact hu.2.2.1
    · rw [H]; exact hu.2.2.2
  · intro u hu v hv he
    rw [←left_inverse hu.1 hu.2.1,←left_inverse hv.1 hv.2.1,he]
  · intro b hb
    exact ⟨inversePhysical h s b,physical_inverse _ _ hb,right_inverse _ _ _⟩

def physicalContext (d : ℕ) (h : Bool) (s : ℝ) : WR05C_L1.Context (Fin d → Distribution d) (H d h) where
  physical := physical h s
  realCoeffs := hermitianSet h
  transverse := transverseSet h
  fourier := fourier h s
  cutoff := cutoff h
  physicalNormSq r u := energy h r (fun k => fourierAmplitude u k.val)
  coefficientNormSq r b := energy h r (raw h s b)

theorem periodicConclusion (d : ℕ) (h : Bool) (s : ℝ) : WR05C_L1.conclusion (physicalContext d h s) := by
  refine ⟨⟨bijection h s,?_⟩,⟨closed_hermitian h,closed_transverse h,fun n _ => cutoff_admissible h n⟩,
    fun _ hb => cutoff_strong h hb⟩
  intro r u hu
  have H := left_inverse hu.1 hu.2.1
  change energy h r (fun k => fourierAmplitude u k.val) = energy h r (raw h s (fourier h s u))
  congr 1
  funext k
  rw [←amplitude_inverse,H]

theorem periodicDistributionRealization (d : ℕ) (h : Bool) (s : ℝ) : WR05C_L1.step3 (physicalContext d h s) :=
  (bijection h s).surjOn

theorem testValue_smul (z : ℂ) (φ : Test d) (x : Torus d) : testValue (z • φ) x = z*testValue φ x := by
  rw [show testValue (z • φ) x = _ from wave_apply (absTest (z • φ)) x,
    show testValue φ x = _ from wave_apply (absTest φ) x,←tsum_mul_left]
  apply tsum_congr
  intro k
  change mFourier k x * (z*φ.val k) = z*(mFourier k x*φ.val k)
  ring

theorem partialTest_imag (j : Fin d) (φ : Test d) (x : Torus d) :
    (testValue (partialTest j φ) x).im = Periodic.coordinateDerivative (fun z => (testValue φ z).im) j x := by
  have H := partialTest_real j ((-Complex.I) • φ) x
  have he : partialTest j ((-Complex.I) • φ) = (-Complex.I) • partialTest j φ := by
    ext k
    change (PhysicalFourierSynthesis.derivativeSymbol j k) * ((-Complex.I) * φ.val k) =
      (-Complex.I) * ((PhysicalFourierSynthesis.derivativeSymbol j k) * φ.val k)
    ring
  simpa only [he,testValue_smul,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg] using H

def testJets : List (Fin d) → Test d → Test d
  | [], φ => φ
  | j :: w, φ => partialTest j (testJets w φ)

def uniformJets (φ : Test d) (w : List (Fin d)) : C(Torus d,ℂ) := testValue (testJets w φ)

theorem physical_jets (φ : Test d) (w : List (Fin d)) (x : Torus d) :
    ((uniformJets φ w x).re = jets (fun z => (testValue φ z).re) w x) ∧
    ((uniformJets φ w x).im = jets (fun z => (testValue φ z).im) w x) := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons j w ih =>
    change (testValue (partialTest j (testJets w φ)) x).re = _ ∧ (testValue (partialTest j (testJets w φ)) x).im = _
    rw [partialTest_real,partialTest_imag]
    constructor
    · congr 1; funext z; exact (ih z).1
    · congr 1; funext z; exact (ih z).2

theorem testJets_coeff (φ : Test d) (w : List (Fin d)) (k : Frequency d) :
    (testJets w φ).val k = D2_TORUS.multiplier w k * φ.val k := by
  induction w with
  | nil => simp [testJets,D2_TORUS.multiplier]
  | cons j w ih =>
    change PhysicalFourierSynthesis.derivativeSymbol j k * (testJets w φ).val k = _
    simp [ih,D2_TORUS.multiplier,mul_assoc]

def testJetBudget (φ : Test d) : ℕ → List (Fin d) → ℝ
  | 0,w => ‖uniformJets φ w‖
  | n+1,w => testJetBudget φ n w + ∑ j : Fin d, testJetBudget φ n (j::w)

private theorem testJet_bound (φ : Test d) (n : ℕ) (w : List (Fin d)) (k : Frequency d) :
    Primes.weight n k * ‖(testJets w φ).val k‖ ≤ testJetBudget φ n w := by
  induction n generalizing w with
  | zero =>
    simpa [Primes.weight,testJetBudget,uniformJets] using D2_TORUS.haarCoefficient_bound (testValue (testJets w φ)) k
  | succ n ih =>
    let C := ‖(testJets w φ).val k‖
    have hn : 0 ≤ Primes.weight n k := LatticeMoments.weight_nonneg _ _
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have hterm (j : Fin d) : Primes.weight n k * (|(k j : ℝ)| * C) ≤ testJetBudget φ n (j::w) := by
      apply le_trans _ (ih (j::w))
      apply mul_le_mul_of_nonneg_left _ hn
      change |(k j : ℝ)| * C ≤ ‖PhysicalFourierSynthesis.derivativeSymbol j k * (testJets w φ).val k‖
      rw [norm_mul,D2_TORUS.norm_symbol]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (abs_nonneg (k j : ℝ))
    have h := add_le_add (ih w) (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j))
    refine le_trans (le_of_eq ?_) h
    change (1+∑ j, |(k j : ℝ)|)^(n+1)*C =
      Primes.weight n k * C + ∑ j, Primes.weight n k * (|(k j : ℝ)| * C)
    simp only [Primes.weight,pow_succ,←Finset.mul_sum,←Finset.sum_mul]
    ring

theorem testLevel_le_physical_jets (φ : Test d) (m : ℕ) :
    ‖testLevel φ m‖ ≤ testJetBudget φ (m+(d+1)) [] * inverseWeightMass d := by
  let B := testJetBudget φ (m+(d+1)) []
  rw [norm_testLevel,inverseWeightMass,←tsum_mul_left]
  apply (φ.property m).tsum_le_tsum _ ((D2_TORUS.inverse_weight_summable d).mul_left B)
  intro k
  have h := testJet_bound φ (m+(d+1)) [] k
  change Primes.weight (m+(d+1)) k * ‖φ.val k‖ ≤ B at h
  have hp : 0 < Primes.weight (d+1) k := by unfold Primes.weight; positivity
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  simpa [Primes.weight,pow_add,mul_assoc,mul_left_comm,mul_comm] using h

/-- Finite-order distribution bound by genuine uniform Cartesian derivatives
on the compact physical torus. This also applies at negative Sobolev orders. -/
theorem finite_physical_order {a : Frequency d → ℂ} (ha : Polynomial a) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : Test d, ‖distribution ha φ‖ ≤ C * testJetBudget φ n [] := by
  obtain ⟨m,C,hC,h⟩ := ha
  have hp : 0 ≤ inverseWeightMass d := tsum_nonneg (fun k => inv_nonneg.mpr (LatticeMoments.weight_nonneg _ _))
  refine ⟨m+(d+1),C*inverseWeightMass d,mul_nonneg hC hp,?_⟩
  intro φ
  exact (pairing_bound hC h φ).trans ((mul_le_mul_of_nonneg_left (testLevel_le_physical_jets φ m) hC).trans_eq (by ring))

/-- The nonnegative physical Laplacian acts on ordinary periodic tests. -/
def negativeLaplacian (φ : Test d) : Test d := -(∑ j : Fin d, partialTest j (partialTest j φ))

theorem negativeLaplacian_symbol (φ : Test d) (k : Frequency d) :
    (negativeLaplacian φ).val k = (4 * (Real.pi : ℂ)^2 * (Primes.squaredRadius k : ℂ)) * φ.val k := by
  simp only [negativeLaplacian,Submodule.coe_neg,Pi.neg_apply,Submodule.coe_sum,Finset.sum_apply]
  change -(∑ j : Fin d, PhysicalFourierSynthesis.derivativeSymbol j k *
    (PhysicalFourierSynthesis.derivativeSymbol j k * φ.val k)) = _
  simp only [←mul_assoc,←Finset.sum_mul,←neg_mul]
  congr 1
  unfold Primes.squaredRadius
  push_cast
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [PhysicalFourierSynthesis.derivativeSymbol]
  ring_nf
  simp

private def cutoffIndex (h : Bool) (n : ℕ) := n+(if h then 0 else 1)

theorem ambient_cutoff (h : Bool) (n : ℕ) (b : H d h) :
    FourierProjection.scalar (periodic d h) (cut (periodic d h) (cutoffIndex h n)) b = cutoff h n b := by
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  let M := periodic d h
  let g := cut M (cutoffIndex h n)
  have he : ∀ᵐ l ∂M.μ, FourierProjection.scalar M g b l = g.g l • b l := by
    have H := (ContinuousLinearMap.lsmul ℝ ℝ (E:=Velocity d)).coeFn_holder (r:=2) (g.mem.toLp g.g) b
    filter_upwards [H,g.mem.coeFn_toLp] with l H hl
    exact H.trans (by rw [hl]; rfl)
  rw [Measure.ae_count_iff.mp he k,cutoff_at]
  have hc : (periodic d h).m k ≤ (cutoffIndex h n : ℝ) ↔ latticeEigen k ≤ n := by
    cases h <;> simp [periodic,cutoffIndex] <;> constructor <;> intro H <;> linarith
  by_cases hk : latticeEigen k ≤ n <;> simp [g,M,cut,hc,hk]

theorem reflection_preserves_count (d : ℕ) (h : Bool) :
    MeasurePreserving (periodic d h).reflect (periodic d h).μ (periodic d h).μ := by
  let f := (periodic d h).reflect
  have hm : Measurable f := measurable_of_countable _
  have hi : Function.Involutive f := fun k => Subtype.ext (neg_neg k.val)
  refine ⟨hm,?_⟩
  ext s hs
  change Measure.map f Measure.count s = Measure.count s
  rw [Measure.map_apply hm hs,Measure.count_apply (hs.preimage hm),Measure.count_apply hs,← hi.injective.encard_image]
  rw [Set.image_preimage_eq _ hi.surjective]

/-- The same sharp truncation commutes with the bounded joint real and
transverse projection on the full weight-normalized Hilbert space. -/
theorem projection_cutoff (h : Bool) (n : ℕ) (b : H d h) :
    let M := periodic d h
    let P := FourierProjection.both M (fun _ => measurable_of_countable _) (reflection_preserves_count d h)
    P (cutoff h n b) = cutoff h n (P b) := by
  let M := periodic d h
  have H := FourierProjection.both_scalar M (fun _ => measurable_of_countable _) (reflection_preserves_count d h) (cut M (cutoffIndex h n)) b
  simpa only [M,ambient_cutoff] using H

theorem continuousField_polynomial (f : C(Torus d,ℂ)) : Polynomial (fun k => mFourierCoeff f k) := by
  refine ⟨0,‖f‖,norm_nonneg _,fun k => ?_⟩
  simpa only [Primes.weight,pow_zero,mul_one] using D2_TORUS.haarCoefficient_bound f k

/-- On a genuine continuous periodic field the distribution is precisely
integration against the physical field with normalized Haar probability. -/
theorem regular_distribution (f : C(Torus d,ℂ)) (φ : Test d) :
    distribution (continuousField_polynomial f) φ =
      ∫ x, f x * testValue φ x ∂haarVolume d := by
  have H := product_coefficient (absTest φ) f (0 : Frequency d)
  have he : mFourierCoeff (wave φ.val * f : C(Torus d,ℂ)) 0 = ∫ x, f x * testValue φ x ∂haarVolume d := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards with x
    simp [testValue,mul_comm,mFourier]
  rw [←he,H,distribution_apply,pairing]
  apply tsum_congr
  intro k
  simp [mul_comm]

end
end AttackOnStokes.Bridges.PeriodicDistributions
