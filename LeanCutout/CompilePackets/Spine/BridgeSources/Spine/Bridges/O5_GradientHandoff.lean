import Spine.Bridges.O5_DimensionalGradient
import Spine.Bridges.O5_CrossEnergy
import Spine.Bridges.O5_PrefixCapture
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # O5 common native gradient handoff

The full gradient is a single Hilbert-valued map on the original
energy field. Both coordinate constructions are reused. It is
totalized by zero off the finite full-gradient domain. The real
norm equality of the totalization is not used to assert finiteness:
finite extended dissipation is proved first on each physical prefix.

The capture adapter removes the separate gradient domination and
mean-finiteness hypotheses. The comparison adapter removes separate
gradient functions, their two energy calibration hypotheses, and
the integrability hypotheses for the two squared gradient norms
and their cross pairing.

Weak-path time measurability and the native cross-balance and
spatial estimate are still explicit at the comparison endpoint.
The source and its imports are not yet native-verified.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators Interval
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev NativeGradientHilbert (d : ℕ) (Ω : Domain) :=
  PiLp 2 (fun _ : Fin d => Field (model d Ω))

def nativeGradientAux (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) : NativeGradientHilbert d Ω := by
  cases Ω
  · exact WithLp.toLp 2 (fun j => torusGradientMap d j u)
  · exact WithLp.toLp 2 (fun j => wholeDerivativeReal d j u)

def nativeGradientMap (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) : NativeGradientHilbert d Ω := by
  classical
  exact if gradientSq d Ω u < ⊤ then nativeGradientAux d Ω u else 0

theorem nativeGradientMap_weakGradient (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) (h : gradientSq d Ω u < ⊤) :
    weakGradient (model d Ω) (fun x => u x)
      (fun j x => nativeGradientMap d Ω u j x) := by
  classical
  unfold nativeGradientMap
  rw [if_pos h]
  cases Ω
  · exact torusGradientMap_weakGradient d u h
  · exact wholeDerivativeReal_weakGradient d u h

/-- Exact energy before any conversion from ENNReal to Real. -/
theorem nativeGradientMap_energy (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) (h : gradientSq d Ω u < ⊤) :
    gradientSq d Ω u = ENNReal.ofReal (‖nativeGradientMap d Ω u‖^2) := by
  classical
  unfold nativeGradientMap
  rw [if_pos h, PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  cases Ω
  · exact torusGradientMap_energy d u h
  · exact wholeDerivativeReal_energy d u h

/-- This equality concerns the totalized map only. In particular it
must not be used to infer finite extended energy off its domain. -/
theorem nativeGradientMap_normSq (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) :
    ‖nativeGradientMap d Ω u‖^2 = (gradientSq d Ω u).toReal := by
  classical
  by_cases h : gradientSq d Ω u < ⊤
  · rw [nativeGradientMap_energy d Ω u h,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  · have he : gradientSq d Ω u = ⊤ := top_unique (le_of_not_gt h)
    unfold nativeGradientMap
    rw [if_neg h,he]
    simp

/-- Measurability is assembled from the real coordinate maps already
constructed by the closed spectral graph argument. The extra complex
energy space is only used for the whole-space coordinate adapter. -/
theorem nativeGradientMap_measurable (d : ℕ) (Ω : Domain)
    [MeasurableSpace (Field (model d Ω))]
    [BorelSpace (Field (model d Ω))]
    [SecondCountableTopology (Field (model d Ω))]
    [StandardBorelSpace (Field (model d Ω))]
    [MeasurableSpace.CountablySeparated (Field (model d Ω))]
    [MeasurableSpace (NativeGradientHilbert d Ω)]
    [BorelSpace (NativeGradientHilbert d Ω)]
    [MeasurableSpace (ComplexEnergy d)] [BorelSpace (ComplexEnergy d)]
    [SecondCountableTopology (ComplexEnergy d)] [StandardBorelSpace (ComplexEnergy d)]
    [MeasurableSpace.CountablySeparated (ComplexEnergy d)] :
    Measurable (nativeGradientMap d Ω) := by
  classical
  have haux : Measurable (nativeGradientAux d Ω) := by
    cases Ω
    · exact PiLp.continuous_toLp.measurable.comp
        (measurable_pi_lambda _ fun j => torusGradientMap_measurable d j)
    · exact PiLp.continuous_toLp.measurable.comp
        (measurable_pi_lambda _ fun j => wholeDerivativeReal_measurable d j)
  unfold nativeGradientMap
  exact Measurable.ite
    (measurableSet_lt (gradientSq_lowerSemicontinuous d Ω).measurable measurable_const)
    haux measurable_const

section Window

variable (d : ℕ) (Ω : Domain)

private theorem gradientWindow_nonneg (n : ℕ) : 0 ≤ horizon n := by
  unfold horizon
  positivity

theorem witness_dissipation_on_window {ν : ℝ} {a : Field (model d Ω)}
    (p : LHPath (model d Ω) ν a) (n : ℕ) :
    ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      gradientSq d Ω (p.1 r) =
        ENNReal.ofReal (dissip (model d Ω) p.2.grad r) :=
  (GGH_DIMENSIONAL_DISSIPATION d Ω p).filter_mono
    (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl))

theorem witness_nativeGradient_normSq {ν : ℝ} {a : Field (model d Ω)}
    (p : LHPath (model d Ω) ν a) (n : ℕ) :
    ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      ‖nativeGradientMap d Ω (p.1 r)‖^2 = dissip (model d Ω) p.2.grad r := by
  filter_upwards [witness_dissipation_on_window d Ω p n] with r hr
  rw [nativeGradientMap_normSq,hr]
  exact ENNReal.toReal_ofReal
    (integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The witness's own finite physical dissipation supplies the
integrability of the canonical gradient, without choosing a new
time-dependent weak gradient. -/
theorem witness_nativeGradient_integrable {ν : ℝ} {a : Field (model d Ω)}
    (p : LHPath (model d Ω) ν a) (n : ℕ) :
    IntegrableOn (fun r => ‖nativeGradientMap d Ω (p.1 r)‖^2)
      (Icc 0 (horizon n)) :=
  (p.2.finiteDissipation (horizon n) (gradientWindow_nonneg n)).congr
    (witness_nativeGradient_normSq d Ω p n).symm

/-- Capture with the physical gradient charge fixed to the exact
native one. The two former calibration arguments are derived. -/
theorem physicalPrefixGraph_of_native_witness
    {S : Type*} (datum : S → Field (model d Ω))
    {ν : ℝ} {a : S} {n : ℕ}
    (p : LHPath (model d Ω) ν (datum a)) (u : PrefixPath (model d Ω) n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))]
      extendPath (model d Ω) u)
    (hν : 0 < ν)
    (hmomentum : (a,u) ∈ momentumGraph (model d Ω) datum ν n) :
    (a,u) ∈ physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω) :=
  physicalPrefixGraph_of_witness (model d Ω) datum p u hae hν
    (native_mean_finite d Ω) (gradientSq d Ω)
    ((witness_dissipation_on_window d Ω p n).mono fun _ h => h.le) hmomentum

/-- The extended-valued gradient charge on a graph prefix is
integrable in the extended sense. This follows directly from the
original all-interval graph constraint. -/
theorem graph_gradient_lintegral_lt_top
    {S : Type*} (datum : S → Field (model d Ω))
    {ν : ℝ} {a : S} {n : ℕ} (u : PrefixPath (model d Ω) n)
    (hu : (a,u) ∈ physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω)) :
    (∫⁻ r in Icc 0 (horizon n), gradientSq d Ω (extendPath (model d Ω) u r)) < ⊤ := by
  have he : (a,u) ∈ energyGraph (S:=S) (model d Ω) ν n (gradientSq d Ω) :=
    hu.2.2.2
  have hH := gradientWindow_nonneg n
  have h0 : (0:ℝ) ∈ Icc 0 (horizon n) := ⟨le_rfl,hH⟩
  have ht : horizon n ∈ Icc 0 (horizon n) := ⟨hH,le_rfl⟩
  have H : u ∈ intervalEnergySet (model d Ω) n (gradientSq d Ω) ν 0 (horizon n) := by
    unfold energyGraph at he
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp he ⟨0,h0⟩)
      ⟨horizon n,ht⟩) hH
  exact H.2.trans_lt ENNReal.ofReal_lt_top

variable [MeasurableSpace (Field (model d Ω))]
    [BorelSpace (Field (model d Ω))]

theorem graph_gradientCharge_measurable {n : ℕ}
    (u : PrefixPath (model d Ω) n) :
    Measurable (fun r => gradientSq d Ω (extendPath (model d Ω) u r)) :=
  (gradientSq_lowerSemicontinuous d Ω).measurable.comp
    ((continuous_extendPath (model d Ω) n).comp
      (continuous_const.prodMk continuous_id)).measurable

theorem graph_nativeGradient_energy_ae
    {S : Type*} (datum : S → Field (model d Ω))
    {ν : ℝ} {a : S} {n : ℕ} (u : PrefixPath (model d Ω) n)
    (hu : (a,u) ∈ physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω)) :
    ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      gradientSq d Ω (extendPath (model d Ω) u r) =
        ENNReal.ofReal (‖nativeGradientMap d Ω (extendPath (model d Ω) u r)‖^2) := by
  have hf := graph_gradient_lintegral_lt_top d Ω datum u hu
  filter_upwards [ae_lt_top (graph_gradientCharge_measurable d Ω u) hf.ne] with r hr
  exact nativeGradientMap_energy d Ω _ hr

theorem graph_nativeGradient_integrable
    {S : Type*} (datum : S → Field (model d Ω))
    {ν : ℝ} {a : S} {n : ℕ} (u : PrefixPath (model d Ω) n)
    (hu : (a,u) ∈ physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω)) :
    IntegrableOn (fun r => ‖nativeGradientMap d Ω (extendPath (model d Ω) u r)‖^2)
      (Icc 0 (horizon n)) :=
  (integrable_toReal_of_lintegral_ne_top
    (graph_gradientCharge_measurable d Ω u).aemeasurable
    (graph_gradient_lintegral_lt_top d Ω datum u hu).ne).congr
      (Eventually.of_forall fun r => (nativeGradientMap_normSq d Ω _).symm)

variable [MeasurableSpace (NativeGradientHilbert d Ω)]
    [BorelSpace (NativeGradientHilbert d Ω)]
    [SecondCountableTopology (NativeGradientHilbert d Ω)]

/-- The canonical-gradient cross pairing is integrable once the
two time paths are measurable. The bound is the sum of their
already integrable squared gradient norms. -/
theorem graph_witness_gradient_cross_integrable
    {S : Type*} (datum : S → Field (model d Ω))
    {ν : ℝ} {a : S} {n : ℕ}
    (p : LHPath (model d Ω) ν (datum a)) (u : PrefixPath (model d Ω) n)
    (hu : (a,u) ∈ physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω))
    (hmap : Measurable (nativeGradientMap d Ω))
    (hvel : AEMeasurable p.1 (volume.restrict (Icc 0 (horizon n)))) :
    IntegrableOn (fun r =>
      ⟪nativeGradientMap d Ω (extendPath (model d Ω) u r),
        nativeGradientMap d Ω (p.1 r)⟫_ℝ) (Icc 0 (horizon n)) := by
  let gu := fun r => nativeGradientMap d Ω (extendPath (model d Ω) u r)
  let gv := fun r => nativeGradientMap d Ω (p.1 r)
  have hiu := graph_nativeGradient_integrable d Ω datum u hu
  have hiv := witness_nativeGradient_integrable d Ω p n
  have hgu : Measurable gu := hmap.comp
    ((continuous_extendPath (model d Ω) n).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hgv : AEMeasurable gv (volume.restrict (Icc 0 (horizon n))) :=
    hmap.comp_aemeasurable hvel
  change Integrable (fun r => ⟪gu r,gv r⟫_ℝ)
    (volume.restrict (Icc 0 (horizon n)))
  apply (hiu.add hiv).mono'
    (hgu.aestronglyMeasurable.inner hgv.aestronglyMeasurable)
  exact Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      nlinarith only [sq_nonneg (‖gu r‖-‖gv r‖),
        sq_nonneg ‖gu r‖,sq_nonneg ‖gv r‖])

/-- Direct comparison on the original native graph. Both gradient
calibrations and all gradient-energy integrability arguments are
supplied by the common dimensional realization. The remaining
hypotheses are the actual cross balance, the integrated convection
rate and spatial estimate, and time measurability of the weak path. -/
theorem GGH_DIMENSIONAL_PREFIX_COMPARE_OF_CROSS_BALANCE
    {S : Type*} (datum : S → Field (model d Ω))
    {ν K : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) {a : S} {n : ℕ}
    (p : LHPath (model d Ω) ν (datum a)) (u : PrefixPath (model d Ω) n)
    (hu : (a,u) ∈ finitePrefixGraph (model d Ω) (midpoint d Ω) ν n
      (physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω)))
    (hmap : Measurable (nativeGradientMap d Ω))
    (hvel : AEMeasurable p.1 (volume.restrict (Icc 0 (horizon n))))
    (N : ℝ → ℝ) (hin : IntegrableOn N (Icc 0 (horizon n)))
    (hcross : ∀ t ∈ Icc 0 (horizon n),
      ⟪extendPath (model d Ω) u t,p.1 t⟫_ℝ-
        ⟪extendPath (model d Ω) u 0,p.1 0⟫_ℝ =
      -2*ν*(∫ r in (0:ℝ)..t,
        ⟪nativeGradientMap d Ω (extendPath (model d Ω) u r),
          nativeGradientMap d Ω (p.1 r)⟫_ℝ)-∫ r in (0:ℝ)..t,N r)
    (hspatial : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      2*N r ≤ 2*K*Real.sqrt ((midpoint d Ω (extendPath (model d Ω) u r)).toReal)*
        ‖nativeGradientMap d Ω (extendPath (model d Ω) u r)-nativeGradientMap d Ω (p.1 r)‖*
        Real.sqrt (‖extendPath (model d Ω) u r-p.1 r‖*
          ‖nativeGradientMap d Ω (extendPath (model d Ω) u r)-nativeGradientMap d Ω (p.1 r)‖)) :
    ∀ t ∈ Icc 0 (horizon n),p.1 t = extendPath (model d Ω) u t := by
  have hm := (dimensional_charges_measurable d Ω).2
  exact GGH_PHYSICAL_PREFIX_COMPARE_OF_CROSS_BALANCE (model d Ω)
    datum (midpoint d Ω) (gradientSq d Ω) hm hν hK p u hu
    (fun r => nativeGradientMap d Ω (extendPath (model d Ω) u r))
    (fun r => nativeGradientMap d Ω (p.1 r)) N
    (graph_nativeGradient_integrable d Ω datum u hu.1)
    (witness_nativeGradient_integrable d Ω p n)
    (graph_witness_gradient_cross_integrable d Ω datum p u hu.1 hmap hvel)
    hin (graph_nativeGradient_energy_ae d Ω datum u hu.1)
    (witness_nativeGradient_normSq d Ω p n) hcross hspatial

end Window

#check @nativeGradientMap_weakGradient
#check @nativeGradientMap_measurable
#check @physicalPrefixGraph_of_native_witness
#check @graph_nativeGradient_energy_ae
#check @GGH_DIMENSIONAL_PREFIX_COMPARE_OF_CROSS_BALANCE

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
