import MMSMPhysical.LocalNative.Spine.Graph
import Mathlib.Analysis.Normed.Operator.Banach

/-!
LA-BX07. Compose a spatial projected divergence with the linear Stokes
evolution. The two time exponents 4,4 give exactly the stored L² force.
The cut acts on every input, including inputs that satisfy no equation.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

namespace MMSMPhysical.LocalNative

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

/-- Linear analytic inputs. The carrier V is the real, transverse L²
Fourier carrier. J lowers the upper coordinate by one order, M by half
an order. The evolution uses the unscaled force on the entire real line
but depends only on the past. -/
structure LinearEvolution (ν : MMSM.RealViscosity) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] where
  J : V →L[ℝ] V
  J_inj : Function.Injective J
  M : V →L[ℝ] V
  pairing : ∀ z, ‖M z‖ ^ 2 = ⟪J z,z⟫_ℝ
  evolve : V → (ℝ → V) → ℝ → V
  origin : ∀ a f, evolve a f 0 = a
  local_eq : ∀ a f g t, 0 ≤ t → f =ᵐ[volume.restrict (Icc 0 t)] g →
    evolve a f t = evolve a g t
  upper : ∀ h, GraphState V h →L[ℝ] Forcing V h
  lower_eq : ∀ h (x : GraphState V h), ∀ᵐ t ∂slabMeasure h,
    evolve x.fst (GraphState.raw ν x) t = J (upper h x t)
  ac : ∀ h (x : GraphState V h), AbsolutelyContinuousOnInterval
    (fun t => ‖evolve x.fst (GraphState.raw ν x) t‖ ^ 2) 0 (slabLength h)
  balance : ∀ h (x : GraphState V h), ∀ᵐ t ∂slabMeasure h,
    deriv (fun s => ‖evolve x.fst (GraphState.raw ν x) s‖ ^ 2) t +
      2 * ν.val * (‖upper h x t‖ ^ 2 - ‖evolve x.fst (GraphState.raw ν x) t‖ ^ 2) =
      2 * ⟪upper h x t, GraphState.raw ν x t⟫_ℝ

/-- Spatial input and the classical projected equation. The latter is a
variation-of-constants identity in the common lower coordinate, before
any trajectory in the graph data space has been constructed. -/
structure PhysicalGraph (i : MMSM.Case) (ν : MMSM.RealViscosity) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    extends LinearEvolution ν V where
  datum : Data i →L[ℝ] V
  flux : V →L[ℝ] V →L[ℝ] V
  decode : V → SpaceField i × ScalarField i
  charge_le : ∀ z, charge i (decode (J z)).1 ≤ ENNReal.ofReal (‖M z‖ ^ 2)
  smooth : SpaceField i → V
  regular : ∀ a u p H, Solves i ν a u p H → ∀ h, 0 < h → h < H →
    MemLp (fun t => M (smooth (u t))) 4 (slabMeasure h)
  projected : ∀ a u p H, Solves i ν a u p H → ∀ t ∈ Ico (0 : ℝ) H,
    evolve (datum a) (fun s => -(flux (M (smooth (u s))) (M (smooth (u s))))) t =
      J (smooth (u t))
  reconstruction : ∀ a u p H, Solves i ν a u p H → CXCore.Gauge i p H →
    ∀ t ∈ Ico (0 : ℝ) H, decode (J (smooth (u t))) = (u t, p t)

namespace PhysicalGraph

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (G : PhysicalGraph i ν V)
variable {h r : ℝ}

def lower (x : GraphState V h) (t : ℝ) : V :=
  G.evolve x.fst (GraphState.raw ν x) t

theorem lower_zero (x : GraphState V h) : G.lower x 0 = x.fst :=
  G.origin _ _

/- The half-order lift has closed graph. Multiplication by the constant
one realizes the continuous inclusion into L² on this finite interval. -/
private def ones (h : ℝ) : Lp ℝ 4 (slabMeasure h) :=
  (show MemLp (fun _ : ℝ => (1 : ℝ)) 4 (slabMeasure h) from memLp_const _).toLp _

private def includeFour (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : ℝ) : Lp V 4 (slabMeasure h) →L[ℝ] Forcing V h :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).holderL (slabMeasure h) 4 4 2 (ones h)

omit [CompleteSpace V] in
private theorem includeFour_ae (y : Lp V 4 (slabMeasure h)) :
    (includeFour V h y : ℝ → V) =ᵐ[slabMeasure h] y := by
  have ho : (ones h : ℝ → ℝ) =ᵐ[slabMeasure h] fun _ => (1 : ℝ) :=
    (show MemLp (fun _ : ℝ => (1 : ℝ)) 4 (slabMeasure h) from memLp_const _).coeFn_toLp
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder
    (r := 2) (ones h) y, ho] with t ht ht'
  exact ht.trans (show ones h t • y t = y t by rw [ht', one_smul])

omit [CompleteSpace V] in
private theorem includeFour_inj (h : ℝ) : Function.Injective (includeFour V h) := by
  intro y z e
  apply Lp.ext
  have h₁ := includeFour_ae y
  rw [e] at h₁
  exact h₁.symm.trans (includeFour_ae z)

theorem mid_mem (x : GraphState V h) :
    MemLp (fun t => G.M (G.upper h x t)) 4 (slabMeasure h) := by
  have hc : ContinuousOn (fun t => ‖G.lower x t‖ ^ 2) (Icc 0 (slabLength h)) := by
    rw [← uIcc_of_le (length_pos h).le]
    exact (G.ac h x).continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (slabLength h))).bddAbove_image hc
  have hm : AEStronglyMeasurable (fun t => G.M (G.upper h x t)) (slabMeasure h) :=
    (G.M.comp_memLp (G.upper h x)).1
  have hi := ((Lp.memLp (G.upper h x)).integrable_norm_pow (p := 2) (by decide)).const_mul C
  have hi' : Integrable (fun t => ‖G.M (G.upper h x t)‖ ^ 4) (slabMeasure h) := by
    have hm4 : AEStronglyMeasurable (fun t => ‖G.M (G.upper h x t)‖ ^ 4) (slabMeasure h) :=
      hm.norm.pow 4
    refine hi.mono' hm4 ?_
    filter_upwards [G.lower_eq h x,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := slabLength h))]
      with t hl ht
    have hbound : ‖G.J (G.upper h x t)‖ ^ 2 ≤ C := by
      rw [← hl]
      exact hC ⟨t, ht, rfl⟩
    change ‖‖G.M (G.upper h x t)‖ ^ 4‖ ≤ C * ‖G.upper h x t‖ ^ 2
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖G.M (G.upper h x t)‖ ^ 4)]
    calc
      _ = (‖G.M (G.upper h x t)‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖G.J (G.upper h x t)‖ * ‖G.upper h x t‖) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) ((G.pairing _).le.trans (real_inner_le_norm _ _)) 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  apply (integrable_norm_rpow_iff hm (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hi'

private def middleValue (x : GraphState V h) : Lp V 4 (slabMeasure h) :=
  (G.mid_mem x).toLp _

private def middleTwo (h : ℝ) : GraphState V h →L[ℝ] Forcing V h :=
  (G.M.compLpL 2 (slabMeasure h)).comp (G.upper h)

private theorem include_middle (x : GraphState V h) :
    includeFour V h (G.middleValue x) = G.middleTwo h x := by
  apply Lp.ext
  exact (includeFour_ae (G.middleValue x)).trans ((G.mid_mem x).coeFn_toLp.trans
    (G.M.coeFn_compLp' (G.upper h x)).symm)

private def middleLinear (h : ℝ) : GraphState V h →ₗ[ℝ] Lp V 4 (slabMeasure h) where
  toFun := G.middleValue
  map_add' x y := by
    apply includeFour_inj h
    rw [map_add, G.include_middle, G.include_middle, G.include_middle, map_add]
  map_smul' c x := by
    apply includeFour_inj h
    change includeFour V h (G.middleValue (c • x)) = includeFour V h (c • G.middleValue x)
    rw [map_smul, G.include_middle, G.include_middle, map_smul]

def middle (h : ℝ) : GraphState V h →L[ℝ] Lp V 4 (slabMeasure h) where
  toLinearMap := G.middleLinear h
  cont := by
    apply (G.middleLinear h).continuous_of_seq_closed_graph
    intro u x y hx hy
    apply includeFour_inj h
    have H := ((includeFour V h).continuous.tendsto y).comp hy
    have he : includeFour V h ∘ (G.middleLinear h ∘ u) = G.middleTwo h ∘ u :=
      funext fun n => G.include_middle (u n)
    rw [he] at H
    exact (tendsto_nhds_unique H (((G.middleTwo h).continuous.tendsto x).comp hx)).trans
      (G.include_middle x).symm

theorem middle_eq (h : ℝ) (x : GraphState V h) :
    ∀ᵐ t ∂slabMeasure h, G.middle h x t = G.M (G.upper h x t) :=
  (G.mid_mem x).coeFn_toLp

def launch (h : ℝ) : Data i →L[ℝ] GraphState V h :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V (Forcing V h)).symm.toContinuousLinearMap.comp
    (G.datum.prod (0 : Data i →L[ℝ] Forcing V h))

def source (h : ℝ) : GraphState V h →L[ℝ] GraphState V h →L[ℝ] Forcing V h :=
  ((signedFlux ν G.flux).holderL (slabMeasure h) 4 4 2).bilinearComp
    (G.middle h) (G.middle h)

def response (h : ℝ) : GraphState V h →L[ℝ] GraphState V h →L[ℝ] GraphState V h :=
  let inject : Forcing V h →L[ℝ] GraphState V h :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V (Forcing V h)).symm.toContinuousLinearMap.comp
      ((0 : Forcing V h →L[ℝ] V).prod (ContinuousLinearMap.id ℝ (Forcing V h)))
  (inject.postcomp (GraphState V h)).comp (G.source h)

theorem source_ae (x y : GraphState V h) :
    ∀ᵐ t ∂slabMeasure h, (G.response h x y).snd t =
      signedFlux ν G.flux (G.middle h x t) (G.middle h y t) :=
  (signedFlux ν G.flux).coeFn_holder (r := 2) (G.middle h x) (G.middle h y)

theorem tensor (x y : GraphState V h) :
    ∀ᵐ t ∂slabMeasure h,
      ‖GraphState.raw ν (G.response h x y + G.response h y x) t‖ ^ 2 ≤
        4 * (‖G.flux‖ + 1) ^ 2 * ‖G.middle h x t‖ ^ 2 * ‖G.middle h y t‖ ^ 2 := by
  filter_upwards [G.source_ae x y, G.source_ae y x,
    Lp.coeFn_add (G.response h x y).snd (G.response h y x).snd] with t hx hy ha
  change ‖Real.sqrt ν.val • (((G.response h x y).snd + (G.response h y x).snd) t)‖ ^ 2 ≤ _
  rw [ha, Pi.add_apply, hx, hy, signed_pair]
  exact pair_bound _ _ _

theorem interpolation (x : GraphState V h) :
    ∀ᵐ t ∂slabMeasure h, ‖G.middle h x t‖ ^ 2 ≤ ‖G.lower x t‖ * ‖G.upper h x t‖ := by
  filter_upwards [G.lower_eq h x, G.middle_eq h x] with t hl hm
  rw [lower, hl, hm, G.pairing]
  exact real_inner_le_norm _ _

def energy (h : ℝ) : CXCore.StokesEnergy i where
  B := GraphState.space V h
  E := G.launch h
  Q := G.response h
  read x t := G.decode (G.lower x t.val)
  h := slabLength h
  ν := ν.val
  D := ‖G.flux‖ + 1
  h_pos := length_pos h
  ν_pos := ν.property
  D_pos := by positivity
  lo x t := ‖G.lower x t‖
  mid x t := ‖G.middle h x t‖
  hi x t := ‖G.upper h x t‖
  force x t := ‖GraphState.raw ν x t‖
  trace_ac := G.ac h
  fourth x := (intervalIntegrable_iff_integrableOn_Icc_of_le (length_pos h).le).mpr
    ((Lp.memLp (G.middle h x)).integrable_norm_pow (p := 4) (by norm_num))
  forcing := GraphState.raw_integrable ν
  norm_sq x := by
    rw [G.lower_zero]
    exact GraphState.state_norm ν x
  differential x := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [G.balance h x] with t ht
    exact trace_bound ν _ _ _ _ ht
  interpolation x := (ae_restrict_iff' measurableSet_Icc).mp (G.interpolation x)
  tensor x y := (ae_restrict_iff' measurableSet_Icc).mp (G.tensor x y)
  zero_trace x y := by
    rw [G.lower_zero]
    change ‖(0 : V) + 0‖ = 0
    simp

theorem domination (x : GraphState V h) :
    ∀ᵐ t ∂slabMeasure h,
      charge i (G.decode (G.lower x t)).1 ^ 2 ≤ ENNReal.ofReal (‖G.middle h x t‖ ^ 4) := by
  filter_upwards [G.lower_eq h x, G.middle_eq h x] with t hl hm
  rw [lower, hl, hm]
  apply (pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ _) (G.charge_le (G.upper h x t)) 2).trans_eq
  rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]

/- Project the explicit output pair. Direct reflexivity on the first
projection can force a comparison of the two different slab measures. -/
omit [CompleteSpace V] in
private theorem cut_initial (hr : 0 < r) (le : r ≤ h) (x : GraphState V h) :
    (restrictState hr le x).fst = x.fst :=
  WithLp.toLp_fst (p := 2) (x.fst, restrictForce hr le x.snd)

omit [CompleteSpace V] in
private theorem cut_force (hr : 0 < r) (le : r ≤ h) (x : GraphState V h) :
    (restrictState hr le x).snd = restrictForce hr le x.snd :=
  WithLp.toLp_snd (p := 2) (x.fst, restrictForce hr le x.snd)

omit [CompleteSpace V] in
private theorem cut_raw (ν : MMSM.RealViscosity) (hr : 0 < r) (le : r ≤ h)
    (x : GraphState V h) :
    GraphState.raw ν (restrictState hr le x) =ᵐ[slabMeasure r] GraphState.raw ν x := by
  filter_upwards [restrictForce_ae hr le x.snd] with s hs
  simp only [GraphState.raw, cut_force hr le x, hs]

theorem lower_restrict (hr : 0 < r) (le : r ≤ h) (x : GraphState V h)
    (t : ℝ) (ht : t ∈ Icc 0 r) : G.lower (restrictState hr le x) t = G.lower x t := by
  have H : volume.restrict (Icc 0 t) ≤ slabMeasure r :=
    Measure.restrict_mono (Icc_subset_Icc_right (ht.2.trans_eq (length_eq hr).symm)) le_rfl
  unfold lower
  rw [cut_initial hr le x]
  exact G.local_eq x.fst (GraphState.raw ν (restrictState hr le x)) (GraphState.raw ν x)
    t ht.1 (ae_mono H (cut_raw ν hr le x))

theorem middle_restrict (hr : 0 < r) (le : r ≤ h) (x : GraphState V h) :
    ∀ᵐ t ∂slabMeasure r, G.middle r (restrictState hr le x) t = G.middle h x t := by
  filter_upwards [G.middle_eq r (restrictState hr le x), G.lower_eq r (restrictState hr le x),
    ae_mono (measure_le hr le) (G.middle_eq h x),
    ae_mono (measure_le hr le) (G.lower_eq h x),
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := slabLength r))]
    with t hm hl hm' hl' ht
  rw [length_eq hr] at ht
  rw [hm, hm']
  apply congrArg G.M
  exact G.J_inj (hl.symm.trans ((G.lower_restrict hr le x t ht).trans hl'))

theorem restrict_launch (hr : 0 < r) (le : r ≤ h) (a : Data i) :
    restrictState hr le (G.launch h a) = G.launch r a :=
  WithLp.ofLp_injective 2 (congrArg₂ Prod.mk (rfl : G.datum a = G.datum a)
    (map_zero (restrictForceL (V := V) hr le)))

theorem restrict_response (hr : 0 < r) (le : r ≤ h) (x y : GraphState V h) :
    restrictState hr le (G.response h x y) =
      G.response r (restrictState hr le x) (restrictState hr le y) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · change restrictForce hr le (G.response h x y).snd =
      (G.response r (restrictState hr le x) (restrictState hr le y)).snd
    apply Lp.ext
    filter_upwards [restrictForce_ae hr le (G.response h x y).snd,
      ae_mono (measure_le hr le) (G.source_ae x y),
      G.source_ae (restrictState hr le x) (restrictState hr le y),
      G.middle_restrict hr le x, G.middle_restrict hr le y] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, h₅]

/-- A projected classical competitor supplies the initial coordinate and
a concrete L² force. Linear causality identifies the trace at both ends.
Injectivity of J then identifies the two middle fields almost everywhere. -/
theorem prefixHit (a : Data i) (u : ℝ → SpaceField i) (p : ℝ → ScalarField i) (H : ℝ)
    (sol : Solves i ν a u p H) (gauge : CXCore.Gauge i p H) (hh : 0 < h) (hhH : h < H) :
    ∃ x : GraphState V h, x = G.launch h a + G.response h x x ∧
      ∀ t : Time, t.val ≤ h → G.decode (G.lower x t.val) = (u t.val, p t.val) := by
  let w := fun t => G.M (G.smooth (u t))
  let f := fun t => signedFlux ν G.flux (w t) (w t)
  have hw : MemLp w 4 (slabMeasure h) := G.regular a u p H sol h hh hhH
  have hf : MemLp f 2 (slabMeasure h) :=
    (signedFlux ν G.flux).memLp_of_bilin 2 hw hw
  let x : GraphState V h := WithLp.toLp 2 (G.datum a, hf.toLp f)
  have force_eq : (x.snd : ℝ → V) =ᵐ[slabMeasure h] f := hf.coeFn_toLp
  have low (t : ℝ) (ht : t ∈ Icc 0 h) : G.lower x t = G.J (G.smooth (u t)) := by
    refine Eq.trans ?_ (G.projected a u p H sol t ⟨ht.1, ht.2.trans_lt hhH⟩)
    refine G.local_eq (G.datum a) (GraphState.raw ν x) _ t ht.1 ?_
    have Ht : volume.restrict (Icc 0 t) ≤ slabMeasure h :=
      Measure.restrict_mono (Icc_subset_Icc_right (ht.2.trans_eq (length_eq hh).symm)) le_rfl
    filter_upwards [ae_mono Ht force_eq] with s hs
    rw [GraphState.raw, hs]
    exact signed_diag ν G.flux (w s)
  have middle_eq : ∀ᵐ t ∂slabMeasure h, G.middle h x t = w t := by
    filter_upwards [G.middle_eq h x, G.lower_eq h x,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := slabLength h))]
      with t hm hl ht
    rw [length_eq hh] at ht
    exact hm.trans (congrArg G.M (G.J_inj (hl.symm.trans (low t ht))))
  refine ⟨x, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (add_zero (G.datum a)).symm
    · change x.snd = (0 : Forcing V h) + (G.response h x x).snd
      rw [zero_add]
      apply Lp.ext
      filter_upwards [force_eq, G.source_ae x x, middle_eq] with t hf' hq hm
      rw [hf', hq, hm]
  · intro t ht
    rw [low t.val ⟨t.property, ht⟩]
    exact G.reconstruction a u p H sol gauge t.val ⟨t.property, ht.trans_lt hhH⟩

def coordinates : CXCore.Coordinates i ν where
  A := G.energy
  horizon _ hh := length_eq hh
  viscosity _ _ := rfl
  domination h hh x := by
    have H := (ae_restrict_iff' measurableSet_Icc).mp (G.domination (h := h) x)
    filter_upwards [H] with t ht
    intro hs
    exact ht ⟨hs.1, by rw [length_eq hh]; exact hs.2.le⟩
  cut _ _ hr le := restrictState hr le
  heat _ _ hr le a := G.restrict_launch hr le a
  product _ _ hr le x y := G.restrict_response hr le x y
  trace _ _ hr le x t ht := congrArg G.decode (G.lower_restrict hr le x t.val ⟨t.property, ht⟩)
  prefix_eq a u p H sol gauge _ hh hH := G.prefixHit a u p H sol gauge hh hH

end PhysicalGraph

structure GraphInputs (i : MMSM.Case) (ν : MMSM.RealViscosity) where
  V : Type
  [add : NormedAddCommGroup V]
  [hilbert : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  physical : PhysicalGraph i ν V

attribute [instance] GraphInputs.add GraphInputs.hilbert GraphInputs.complete

def GraphInputs.coordinates {i : MMSM.Case} {ν : MMSM.RealViscosity}
    (G : GraphInputs i ν) : CXCore.Coordinates i ν := G.physical.coordinates

end MMSMPhysical.LocalNative
end
