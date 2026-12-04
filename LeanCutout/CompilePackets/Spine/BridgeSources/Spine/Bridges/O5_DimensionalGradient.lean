import Spine.Bridges.O5_PeriodicWeakGradient
import Spine.Bridges.O5_RealComplexGradient

/-! # O5 dimensional gradient and Borel periodic realization

Assemble the two native order-one Fourier characterizations. The
conclusions concern the original weakGradient, original Field and
original Witness.grad, rather than a new energy-space model.

On the periodic side the graph of each directional derivative is
closed by continuity of all Fourier coefficients. Its first projection
is injective. On the finite full-gradient domain this supplies a Borel
real gradient, totalized by zero outside that domain.

All imported results are source candidates until native verification.
No O5 closure or final admission is asserted by this module.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

/-- The periodic graph is a genuine relation on two real L² fields,
with no additional pressure, gradient representatives or test choices. -/
def periodicGradientGraph (d : ℕ) (j : Fin d) :
    Set (Field (periodic d) × Field (periodic d)) :=
  {z | ∀ k,torusFourier d z.2 k =
    derivativeSymbol d j (latticeVector d k) • torusFourier d z.1 k}

theorem periodicGradientGraph_closed (d : ℕ) (j : Fin d) :
    IsClosed (periodicGradientGraph d j) := by
  have he : periodicGradientGraph d j =
      ⋂ k : TorusMode d,
        {z : Field (periodic d) × Field (periodic d) |
          torusFourier d z.2 k =
            derivativeSymbol d j (latticeVector d k) • torusFourier d z.1 k} := by
    ext z
    simp [periodicGradientGraph]
  rw [he]
  exact isClosed_iInter fun k =>
    isClosed_eq ((torusFourier_continuous d k).comp continuous_snd)
      (continuous_const.smul ((torusFourier_continuous d k).comp continuous_fst))

theorem periodicGradientGraph_trace_inj (d : ℕ) (j : Fin d) :
    Set.InjOn (Prod.fst : Field (periodic d) × Field (periodic d) → Field (periodic d))
      (periodicGradientGraph d j) := by
  rintro ⟨u,g⟩ hu ⟨v,f⟩ hv he
  change u = v at he
  subst v
  apply Prod.ext rfl
  apply torusFourier_injective d
  funext k
  exact (hu k).trans (hv k).symm

/-- Totalization on the exact finite full-gradient domain. This
does not identify the zero totalization with a derivative off-domain. -/
def torusGradientMap (d : ℕ) (j : Fin d) (u : Field (periodic d)) :
    Field (periodic d) := by
  classical
  exact if h : torusSq d 2 u < ⊤ then periodicDerivativeReal d j u h else 0

theorem torusGradientMap_spec (d : ℕ) (j : Fin d)
    (u : Field (periodic d)) (h : torusSq d 2 u < ⊤) :
    (u,torusGradientMap d j u) ∈ periodicGradientGraph d j := by
  classical
  unfold torusGradientMap
  rw [dif_pos h]
  exact periodicDerivativeReal_spec d j u h

/-- Borel measurability on the original real periodic Hilbert space.
The finite full-gradient condition is retained explicitly: one finite
coordinate derivative need not imply finiteness of the entire charge. -/
theorem torusGradientMap_measurable (d : ℕ) (j : Fin d)
    [MeasurableSpace (Field (periodic d))] [BorelSpace (Field (periodic d))]
    [SecondCountableTopology (Field (periodic d))]
    [StandardBorelSpace (Field (periodic d))]
    [MeasurableSpace.CountablySeparated (Field (periodic d))] :
    Measurable (torusGradientMap d j) := by
  classical
  intro s hs
  let D : Set (Field (periodic d)) := {u | torusSq d 2 u < ⊤}
  let T : Set (Field (periodic d)) :=
    Prod.fst '' (periodicGradientGraph d j ∩ Prod.snd ⁻¹' s)
  have hD : MeasurableSet D :=
    measurableSet_lt (torusSq_measurable d 2) measurable_const
  have hT : MeasurableSet T :=
    ((periodicGradientGraph_closed d j).measurableSet.inter
      (measurable_snd hs)).image_of_measurable_injOn measurable_fst
        ((periodicGradientGraph_trace_inj d j).mono inter_subset_left)
  have hmem (u : Field (periodic d)) (hu : u ∈ D) :
      u ∈ T ↔ torusGradientMap d j u ∈ s := by
    constructor
    · rintro ⟨⟨v,g⟩,hg,rfl⟩
      have H := periodicGradientGraph_trace_inj d j hg.1
        (torusGradientMap_spec d j v hu) rfl
      have he := congrArg Prod.snd H
      exact he ▸ hg.2
    · intro hu'
      exact ⟨(u,torusGradientMap d j u),
        ⟨torusGradientMap_spec d j u hu,hu'⟩,rfl⟩
  have hoff (u : Field (periodic d)) (hu : u ∉ D) :
      torusGradientMap d j u = 0 := by
    unfold torusGradientMap
    exact dif_neg hu
  by_cases hz : (0 : Field (periodic d)) ∈ s
  · have he : torusGradientMap d j ⁻¹' s = (D ∩ T) ∪ Dᶜ := by
      ext u
      by_cases hu : u ∈ D
      · simp [hu,hmem u hu]
      · simp [hu,hoff u hu,hz]
    rw [he]
    exact (hD.inter hT).union hD.compl
  · have he : torusGradientMap d j ⁻¹' s = D ∩ T := by
      ext u
      by_cases hu : u ∈ D
      · simp [hu,hmem u hu]
      · simp [hu,hoff u hu,hz]
    rw [he]
    exact hD.inter hT

theorem torusGradientMap_weakGradient (d : ℕ) (u : Field (periodic d))
    (h : torusSq d 2 u < ⊤) :
    weakGradient (periodic d) (fun x => u x) (fun j x => torusGradientMap d j u x) :=
  periodicWeakGradient_of_fourier d u (fun j => torusGradientMap d j u)
    (fun j => torusGradientMap_spec d j u h)

theorem torusGradientMap_energy (d : ℕ) (u : Field (periodic d))
    (h : torusSq d 2 u < ⊤) :
    torusSq d 2 u = ∑ j : Fin d,ENNReal.ofReal (‖torusGradientMap d j u‖^2) :=
  torusSq_eq_gradient_energy d u (fun j => torusGradientMap d j u)
    (fun j => torusGradientMap_spec d j u h)

/-- Both domains, all finite dimensions, and the original physical
weak derivative relation. No solenoidality is needed for this
order-one characterization. -/
theorem GGH_DIMENSIONAL_GRADIENT_REALISATION
    (d : ℕ) (Ω : Domain) (u : Field (model d Ω)) :
    gradientSq d Ω u < ⊤ ↔
      ∃! g : Fin d → Field (model d Ω),
        weakGradient (model d Ω) (fun x => u x) (fun j x => g j x) := by
  cases Ω
  · exact GGH_PERIODIC_GRADIENT_REALISATION d u
  · exact GGH_EUCLIDEAN_GRADIENT_REALISATION d u

/-- Exact native energy of any realized weak gradient, also for
arbitrary raw representatives of the original velocity. -/
theorem GGH_DIMENSIONAL_GRADIENT_ENERGY
    (d : ℕ) (Ω : Domain) (u : Field (model d Ω))
    (raw : Carrier d Ω → Vec d) (g : Fin d → Carrier d Ω → Vec d)
    (hu : (fun x => u x) =ᵐ[(model d Ω).μ] raw)
    (hg : ∀ j,MemLp (g j) 2 (model d Ω).μ)
    (hw : weakGradient (model d Ω) raw g) :
    gradientSq d Ω u = ∑ j,ENNReal.ofReal (‖(hg j).toLp (g j)‖^2) := by
  cases Ω
  · exact torusSq_eq_native_weakGradient d u raw g hu hg hw
  · exact wholeSq_eq_native_weakGradient d u raw g hu hg hw

/-- This is the precise a.e. equality needed by O5-Capture and
O5-Comparison, for every original native LH witness. -/
theorem GGH_DIMENSIONAL_DISSIPATION
    (d : ℕ) (Ω : Domain) {ν : ℝ} {a : Field (model d Ω)}
    (p : LHPath (model d Ω) ν a) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      gradientSq d Ω (p.1 t) =
        ENNReal.ofReal (dissip (model d Ω) p.2.grad t) := by
  cases Ω
  · exact torusSq_eq_native_dissipation d p
  · exact wholeSq_eq_native_dissipation d p

#check @torusGradientMap_measurable
#check @torusGradientMap_weakGradient
#check @GGH_DIMENSIONAL_GRADIENT_REALISATION
#check @GGH_DIMENSIONAL_GRADIENT_ENERGY
#check @GGH_DIMENSIONAL_DISSIPATION

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
