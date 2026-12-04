import Spine.Bridges.O5_UniquePrefixGraph
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Semicontinuity.Basic

/-! # O5: native finite-window test graph

The momentum residual is the time integral of the actual spatial
L² pairings with the test function, its Laplacian and its Jacobian.
No pressure variable or arbitrary gradient witness enters this graph.
Dissipation uses the extended-valued physical Fourier H¹ charge.

All test equations and all interval energy inequalities are closed,
not merely countable-coordinate restrictions. The graph is therefore
Borel in the continuous energy-prefix topology.

The test records retain the physical compact-smooth and solenoidal
requirements and explicitly record the integrability/boundedness
facts needed to form their L² pairings. Their completeness as a weak
test family, integration-by-parts/Plancherel calibration, finite-action
continuation, weak--strong uniqueness and global weak extension are
still to be identified with the original Witness. In particular this
file does not prove PrefixCalibration or universal regularity.

Source preparation, not compiler or admission evidence.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

section Multiplier

variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (B : A → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B μ)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ x ∂μ, ‖B x‖ ≤ K)

private theorem multiplier_memLp (u : Lp E 2 μ) :
    MemLp (fun x => B x (u x)) 2 μ := by
  have hc : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (u.memLp.norm.const_mul K).mono'
    (hc.comp_aestronglyMeasurable (hB.prodMk u.aestronglyMeasurable))
  filter_upwards [hbound] with x hx
  exact ((B x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The actual multiplication by a bounded operator-valued field on L². -/
def boundedMultiplier (u : Lp E 2 μ) : Lp E 2 μ :=
  (multiplier_memLp μ B hB K hbound u).toLp (fun x => B x (u x))

theorem boundedMultiplier_ae (u : Lp E 2 μ) :
    (fun x => boundedMultiplier μ B hB K hbound u x) =ᵐ[μ]
      fun x => B x (u x) := MemLp.coeFn_toLp _

theorem boundedMultiplier_sub (u v : Lp E 2 μ) :
    boundedMultiplier μ B hB K hbound u - boundedMultiplier μ B hB K hbound v =
      boundedMultiplier μ B hB K hbound (u-v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub
    (boundedMultiplier μ B hB K hbound u)
    (boundedMultiplier μ B hB K hbound v),
    boundedMultiplier_ae μ B hB K hbound u,
    boundedMultiplier_ae μ B hB K hbound v,
    boundedMultiplier_ae μ B hB K hbound (u-v), Lp.coeFn_sub u v]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, map_sub]

theorem boundedMultiplier_norm (u : Lp E 2 μ) :
    ‖boundedMultiplier μ B hB K hbound u‖ ≤ K * ‖u‖ := by
  have hm : eLpNorm (fun x => B x (u x)) 2 μ ≤
      eLpNorm (fun x => K * ‖u x‖) 2 μ := by
    apply eLpNorm_mono_ae_real
    filter_upwards [hbound] with x hx
    exact ((B x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have he : eLpNorm (fun x => K * ‖u x‖) 2 μ =
      ENNReal.ofReal K * eLpNorm u 2 μ := by
    change eLpNorm (K • (fun x => ‖u x‖)) 2 μ = _
    rw [eLpNorm_const_smul, eLpNorm_norm, ← ofReal_norm,
      Real.norm_of_nonneg hK]
  rw [he] at hm
  unfold boundedMultiplier
  rw [Lp.norm_toLp, Lp.norm_def]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK])

theorem boundedMultiplier_continuous :
    Continuous (boundedMultiplier μ B hB K hbound) := by
  have hL : LipschitzWith (⟨K,hK⟩ : ℝ≥0)
      (boundedMultiplier μ B hB K hbound) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [dist_eq_norm, dist_eq_norm, boundedMultiplier_sub]
    exact boundedMultiplier_norm μ B hB K hK hbound (u-v)
  exact hL.continuous

end Multiplier

section NativeTests

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

def testJacobian (φ : Ω → Vec d) (x : Ω) : Vec d →L[ℝ] Vec d :=
  ∑ i : Fin d, (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).smulRight (dx M φ i x)

theorem testJacobian_apply (φ : Ω → Vec d) (x : Ω) (v : Vec d) :
    testJacobian M φ x v = ∑ i : Fin d, v i • dx M φ i x := by
  simp [testJacobian, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]

def testLaplacian (φ : Ω → Vec d) (x : Ω) : Vec d :=
  ∑ i : Fin d, dx M (dx M φ i) i x

def testGradient (φ : Ω → ℝ) (x : Ω) : Vec d :=
  ∑ i : Fin d, dx M φ i x • EuclideanSpace.single i 1

structure MomentumTest where
  φ : Ω → Vec d
  smoothCompact : test M φ
  solenoidal : ∀ x, ∑ i : Fin d, dx M φ i x i = 0
  l2 : MemLp φ 2 M.μ
  lapL2 : MemLp (testLaplacian M φ) 2 M.μ
  jacMeasurable : AEStronglyMeasurable (testJacobian M φ) M.μ
  cap : ℝ
  capNonneg : 0 ≤ cap
  jacBound : ∀ᵐ x ∂M.μ, ‖testJacobian M φ x‖ ≤ cap

structure DivergenceTest where
  φ : Ω → ℝ
  smoothCompact : test M φ
  gradL2 : MemLp (testGradient M φ) 2 M.μ

def momentumPairing (P : MomentumTest M) (ν : ℝ) (u : Field M) : ℝ :=
  ν * ⟪u, P.lapL2.toLp (testLaplacian M P.φ)⟫_ℝ +
    ⟪u, boundedMultiplier M.μ (testJacobian M P.φ)
      P.jacMeasurable P.cap P.jacBound u⟫_ℝ

/-- Exact physical convection pairing, rather than a free quadratic form. -/
theorem convectionPairing_eq (P : MomentumTest M) (u : Field M) :
    ⟪u, boundedMultiplier M.μ (testJacobian M P.φ)
      P.jacMeasurable P.cap P.jacBound u⟫_ℝ =
      ∫ x, ⟪u x, ∑ i : Fin d, (u x i) • dx M P.φ i x⟫_ℝ ∂M.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_ae M.μ (testJacobian M P.φ)
    P.jacMeasurable P.cap P.jacBound u] with x hx
  rw [hx, testJacobian_apply]

theorem momentumPairing_continuous (P : MomentumTest M) (ν : ℝ) :
    Continuous (momentumPairing M P ν) := by
  unfold momentumPairing
  exact (continuous_const.mul (continuous_id.inner continuous_const)).add
    (continuous_id.inner (boundedMultiplier_continuous M.μ (testJacobian M P.φ)
      P.jacMeasurable P.cap P.capNonneg P.jacBound))

end NativeTests

section Graph

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

private theorem horizon_nonneg' (n : ℕ) : 0 ≤ horizon n := by
  unfold horizon
  positivity

local instance horizonCompact' (n : ℕ) : CompactSpace (Icc (0 : ℝ) (horizon n)) :=
  isCompact_iff_compactSpace.mp isCompact_Icc
local instance prefixMeasurable' (n : ℕ) : MeasurableSpace (PrefixPath M n) := borel _
local instance prefixBorel' (n : ℕ) : BorelSpace (PrefixPath M n) := ⟨rfl⟩

/-- A fixed finite-window scalar integral of a continuous energy observable
is continuous in the uniform energy-prefix topology. -/
theorem continuous_windowIntegral (n : ℕ) (g : Field M → ℝ)
    (hg : Continuous g) (t : ℝ) :
    Continuous (fun u : PrefixPath M n => ∫ r in Icc 0 t, g (extendPath M u r)) := by
  let I := Icc (0 : ℝ) (horizon n)
  let c : ℝ → I := projIcc 0 (horizon n) (horizon_nonneg' n)
  let μ₀ := volume.restrict (Icc (0 : ℝ) t)
  letI : IsFiniteMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let μ := μ₀.map c
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μ₀ c
  let F (u : PrefixPath M n) : C(I,ℝ) := ⟨fun r => g (u r), hg.comp u.continuous⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hg.comp continuous_eval
  have hcont : Continuous (fun u : PrefixPath M n =>
      ∫ r, (ContinuousMap.toLp 1 μ ℝ (F u)) r ∂μ) :=
    continuous_integral.comp ((ContinuousMap.toLp 1 μ ℝ).continuous.comp hF)
  apply hcont.congr
  intro u
  calc
    (∫ r, (ContinuousMap.toLp 1 μ ℝ (F u)) r ∂μ) = ∫ r, F u r ∂μ :=
      integral_congr_ae (ContinuousMap.coeFn_toLp 1 μ ℝ (F u))
    _ = ∫ r, F u (c r) ∂μ₀ :=
      integral_map_of_stronglyMeasurable continuous_projIcc.measurable
        (F u).continuous.stronglyMeasurable
    _ = ∫ r in Icc 0 t, g (extendPath M u r) := rfl

variable {S : Type*} [TopologicalSpace S] (datum : S → Field M)
    (hd : Continuous datum) (ν : ℝ) (n : ℕ)

def momentumResidual (P : MomentumTest M) (t : ℝ)
    (z : S × PrefixPath M n) : ℝ :=
  ⟪extendPath M z.2 t, P.l2.toLp P.φ⟫_ℝ -
    ⟪datum z.1, P.l2.toLp P.φ⟫_ℝ -
    ∫ r in Icc 0 t, momentumPairing M P ν (extendPath M z.2 r)

theorem momentumResidual_continuous (P : MomentumTest M) (t : ℝ) :
    Continuous (momentumResidual M datum ν n P t) := by
  have he : Continuous (fun z : S × PrefixPath M n => extendPath M z.2 t) :=
    (continuous_extendPath M n).comp (continuous_snd.prodMk continuous_const)
  exact ((he.inner continuous_const).sub
    ((hd.comp continuous_fst).inner continuous_const)).sub
    ((continuous_windowIntegral M n _ (momentumPairing_continuous M P ν) t).comp
      continuous_snd)

def momentumGraph : Set (S × PrefixPath M n) :=
  ⋂ t : Icc (0 : ℝ) (horizon n), ⋂ P : MomentumTest M,
    {z | momentumResidual M datum ν n P t.1 z = 0}

theorem momentumGraph_closed : IsClosed (momentumGraph M datum ν n) := by
  unfold momentumGraph
  exact isClosed_iInter fun t => isClosed_iInter fun P =>
    isClosed_eq (momentumResidual_continuous M datum hd ν n P t.1) continuous_const

def divergenceGraph : Set (S × PrefixPath M n) :=
  ⋂ t : Icc (0 : ℝ) (horizon n), ⋂ P : DivergenceTest M,
    {z | ⟪extendPath M z.2 t.1, P.gradL2.toLp (testGradient M P.φ)⟫_ℝ = 0}

theorem divergenceGraph_closed : IsClosed (divergenceGraph (S:=S) M n) := by
  unfold divergenceGraph
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro P
  exact isClosed_eq
    (((continuous_extendPath M n).comp
      (continuous_snd.prodMk continuous_const)).inner continuous_const)
    continuous_const

def meanGraph : Set (S × PrefixPath M n) :=
  ⋂ (_ : M.zeroMean = true), ⋂ t : Icc (0 : ℝ) (horizon n),
    ⋂ b : Vec d, ⋂ hb : MemLp (fun _ : Ω => b) 2 M.μ,
      {z | ⟪extendPath M z.2 t.1, hb.toLp (fun _ => b)⟫_ℝ = 0}

theorem meanGraph_closed : IsClosed (meanGraph (S:=S) M n) := by
  unfold meanGraph
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro b
  apply isClosed_iInter
  intro hb
  exact isClosed_eq
    (((continuous_extendPath M n).comp
      (continuous_snd.prodMk continuous_const)).inner continuous_const)
    continuous_const

/-- The periodic extended spectral moment is lower semicontinuous,
including its infinite values. -/
theorem torusSq_lowerSemicontinuous (d m : ℕ) :
    LowerSemicontinuous (torusSq d m) := by
  unfold torusSq
  apply lowerSemicontinuous_tsum
  intro k
  by_cases hk : k = 0
  · simp only [hk, if_true]
    exact continuous_const.lowerSemicontinuous
  · simp only [hk, if_false]
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((torusFourier_continuous d k).norm.pow 2))).lowerSemicontinuous

variable [MeasurableSpace (Field M)] [BorelSpace (Field M)]

def windowDissipation (G : Field M → ℝ≥0∞) (s t : ℝ) (u : PrefixPath M n) :
    ℝ≥0∞ := ∫⁻ r in Icc s t, G (extendPath M u r)

/-- Fatou gives lower semicontinuity of the exact full dissipation,
not a cutoff or a toReal relaxation. -/
theorem windowDissipation_lsc (G : Field M → ℝ≥0∞)
    (hG : LowerSemicontinuous G) (s t : ℝ) :
    LowerSemicontinuous (windowDissipation M n G s t) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro C
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu hv
  let μ := volume.restrict (Icc s t)
  let f (j : ℕ) (r : ℝ) := G (extendPath M (u j) r)
  have hm (j : ℕ) : Measurable (f j) :=
    hG.measurable.comp ((continuous_extendPath M n).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hpt (r : ℝ) : G (extendPath M v r) ≤ liminf (fun j => f j r) atTop := by
    have hc : Continuous (fun w : PrefixPath M n => extendPath M w r) :=
      (continuous_extendPath M n).comp (continuous_id.prodMk continuous_const)
    have ht := (hc.continuousAt.tendsto.comp hv)
    exact (hG.le_liminf (extendPath M v r)).trans ht.liminf_le_liminf_comp
  change windowDissipation M n G s t v ≤ C
  calc
    _ ≤ ∫⁻ r, liminf (fun j => f j r) atTop ∂μ := lintegral_mono hpt
    _ ≤ liminf (fun j => ∫⁻ r, f j r ∂μ) atTop := lintegral_liminf_le hm
    _ ≤ C := liminf_le_of_frequently_le (Frequently.of_forall fun j => hu j)

def intervalEnergySet (G : Field M → ℝ≥0∞) (ν s t : ℝ) : Set (PrefixPath M n) :=
  {u | ‖extendPath M u t‖^2 ≤ ‖extendPath M u s‖^2} ∩
    {u | windowDissipation M n G s t u ≤
      ENNReal.ofReal ((‖extendPath M u s‖^2 - ‖extendPath M u t‖^2)/(2*ν))}

/-- For positive viscosity the two inequalities above are precisely the
usual kinetic-energy inequality with extended-valued dissipation.
The separate kinetic inequality prevents truncation of negative budgets. -/
theorem intervalEnergySet_closed (G : Field M → ℝ≥0∞)
    (hG : LowerSemicontinuous G) (ν s t : ℝ) :
    IsClosed (intervalEnergySet M n G ν s t) := by
  have hc (r : ℝ) : Continuous (fun u : PrefixPath M n => ‖extendPath M u r‖^2) :=
    (((continuous_extendPath M n).comp (continuous_id.prodMk continuous_const)).norm).pow 2
  have hcap : Continuous (fun u : PrefixPath M n =>
      ENNReal.ofReal ((‖extendPath M u s‖^2 - ‖extendPath M u t‖^2)/(2*ν))) :=
    ENNReal.continuous_ofReal.comp (((hc s).sub (hc t)).div_const _)
  have hepi := (windowDissipation_lsc M n G hG s t).isClosed_epigraph
  exact (isClosed_le (hc t) (hc s)).inter
    (hepi.preimage (continuous_id.prodMk hcap))

/-- All closed-interval energy inequalities, including the initial
inequality at zero. No countability restriction on observation times. -/
def energyGraph (G : Field M → ℝ≥0∞) : Set (S × PrefixPath M n) :=
  ⋂ s : Icc (0 : ℝ) (horizon n), ⋂ t : Icc (0 : ℝ) (horizon n),
    ⋂ (_ : s.1 ≤ t.1), Prod.snd ⁻¹' intervalEnergySet M n G ν s.1 t.1

theorem energyGraph_closed (G : Field M → ℝ≥0∞) (hG : LowerSemicontinuous G) :
    IsClosed (energyGraph (S:=S) M ν n G) := by
  unfold energyGraph
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_iInter fun _ =>
      (intervalEnergySet_closed M n G hG ν s.1 t.1).preimage continuous_snd

/-- The candidate physical weak-test relation has no additional free
velocity, pressure or gradient coordinates. -/
def physicalPrefixGraph (G : Field M → ℝ≥0∞) : Set (S × PrefixPath M n) :=
  ({z | extendPath M z.2 0 = datum z.1} ∩ momentumGraph M datum ν n) ∩
    (divergenceGraph M n ∩ (meanGraph M n ∩ energyGraph M ν n G))

theorem physicalPrefixGraph_closed (G : Field M → ℝ≥0∞) (hG : LowerSemicontinuous G) :
    IsClosed (physicalPrefixGraph M datum ν n G) := by
  have ht : Continuous (fun z : S × PrefixPath M n => extendPath M z.2 0) :=
    (continuous_extendPath M n).comp (continuous_snd.prodMk continuous_const)
  exact ((isClosed_eq ht (hd.comp continuous_fst)).inter
    (momentumGraph_closed M datum hd ν n)).inter
    ((divergenceGraph_closed (S:=S) M n).inter
      ((meanGraph_closed (S:=S) M n).inter (energyGraph_closed (S:=S) M ν n G hG)))

variable [MeasurableSpace S] [OpensMeasurableSpace S]
    [SecondCountableTopology (Field M)]

theorem physicalPrefixGraph_borel (G : Field M → ℝ≥0∞)
    (hG : LowerSemicontinuous G) :
    MeasurableSet (physicalPrefixGraph M datum ν n G) :=
  (physicalPrefixGraph_closed M datum hd ν n G hG).measurableSet

end Graph

/-- The full physical Fourier H¹ charge on either native domain. -/
def gradientSq (d : ℕ) (Ω : Domain) : Field (model d Ω) → ℝ≥0∞ := by
  cases Ω
  · exact torusSq d 2
  · exact wholeSq d 2

theorem gradientSq_lowerSemicontinuous (d : ℕ) (Ω : Domain) :
    LowerSemicontinuous (gradientSq d Ω) := by
  cases Ω
  · exact torusSq_lowerSemicontinuous d 2
  · exact wholeSq_lowerSemicontinuous d 2

/-- Weak existence at the original datum and prefix comparison already
supply realization. No choice or gluing of a global future is needed. -/
theorem prefixCalibration_of_weakExistence
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω) {S : Type*} [MeasurableSpace S]
    (datum : S → Field M) (mid : Field M → ℝ≥0∞) (ν : ℝ) (n : ℕ)
    (R : Set (S × PrefixPath M n))
    (hex : WeakExistence M ν)
    (hadm : ∀ a : S, Admissible M (datum a))
    (compare : ∀ a u, (a,u) ∈ finitePrefixGraph M mid ν n R →
      ∀ (p : LHPath M ν (datum a)) (t : ℝ), t ∈ Icc 0 (horizon n) →
        p.1 t = extendPath M u t)
    (capture : ∀ a (p : LHPath M ν (datum a)),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤ →
        ∃ u : PrefixPath M n, (a,u) ∈ R ∧
          ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t) :
    PrefixCalibration M datum mid ν n R := by
  refine ⟨?_, compare, capture⟩
  intro a u hu
  obtain ⟨p⟩ := hex (datum a) (hadm a)
  exact ⟨p, compare a u hu p⟩

/-- Exact O5 handoff with the concrete native weak-test graph.
The graph's Borel property is proved above. Only its physical
identification with finite-action LH prefixes remains as calibration. -/
theorem GGH_SECTION_MEASURABILITY_OF_PHYSICAL_TEST_GRAPH
    (d : ℕ) (Ω : Domain) {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace.CountablySeparated S]
    [MeasurableSpace (Field (model d Ω))] [BorelSpace (Field (model d Ω))]
    [SecondCountableTopology (Field (model d Ω))]
    (datum : S → Field (model d Ω)) (hd : Continuous datum)
    (D ν : ℝ) (n k : ℕ)
    (N : PrefixCalibration (model d Ω) datum (midpoint d Ω) ν n
      (physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω))) :
    MeasurableSet (sectionSet (model d Ω) datum (charge d Ω)
      (midpoint d Ω) D ν n k) := by
  obtain ⟨hc,hm⟩ := dimensional_charges_measurable d Ω
  exact GGH_SECTION_MEASURABILITY_OF_UNIQUE_PREFIX_GRAPH
    (model d Ω) datum (midpoint d Ω) ν n N (charge d Ω) hc hm
    (physicalPrefixGraph_borel (model d Ω) datum hd ν n
      (gradientSq d Ω) (gradientSq_lowerSemicontinuous d Ω)) D k

#check @prefixCalibration_of_weakExistence
#check @GGH_SECTION_MEASURABILITY_OF_PHYSICAL_TEST_GRAPH
#check @convectionPairing_eq
#check @momentumGraph_closed
#check @windowDissipation_lsc
#check @physicalPrefixGraph_borel

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
