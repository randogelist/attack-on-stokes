import Spine.Bridges.O4PeriodicHalfLine
import Spine.Bridges.SobolevChart

/-! O4 periodic global graph, in the actual native trace and normalized
forcing coordinates. No new analytic compatibility premise is introduced.
The half-line quadratic product and inverse are determined by their
physical finite-window restrictions. This is a work candidate.
-/
namespace AttackOnStokes.Bridges.O4PeriodicGraph
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open O4PeriodicHalfLine
open scoped ENNReal Interval InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

variable (q : ℕ)

private theorem c_nonneg (ν : ℝ) :
    0 ≤ CriticalDuhamel.Periodic.constant true ν := by
  unfold CriticalDuhamel.Periodic.constant; positivity

def windowProduct {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :
    Window q T →L[ℝ] Window q T →L[ℝ] Window q T :=
  M4_2.signedDuhamel (ResponseCoordinates.coordinates (model q) hν)
    (NormalizedResponse.force (model q)
      (CriticalDuhamel.Periodic.embedding q true hT hν)
      (c_nonneg ν) (CriticalDuhamel.Periodic.convection q true))

theorem windowProduct_eq {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u v : Window q T) :
    windowProduct q hT hν u v = (ctx q hT hν).duhamel u v := by
  let M := model q
  let E := CriticalDuhamel.Periodic.embedding q true hT hν
  let B := CriticalDuhamel.Periodic.convection q true
  let c := c_nonneg ν
  change -(ResponseCoordinates.coordinates M hν).symm
    (0,NormalizedResponse.force M E c B u v) =
      NormalizedResponse.duhamel M E c B u v
  exact (congrArg Neg.neg (DomainResponse.calibrated M E c B u v).symm).trans
    (NormalizedResponse.sign M E c B u v).symm

theorem windowProduct_symm {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u v : Window q T) :
    windowProduct q hT hν u v = windowProduct q hT hν v u := by
  let M := model q
  let E := CriticalDuhamel.Periodic.embedding q true hT hν
  let B := CriticalDuhamel.Periodic.convection q true
  let c := c_nonneg ν
  change -(ResponseCoordinates.coordinates M hν).symm
    (0,NormalizedResponse.force M E c B u v) =
    -(ResponseCoordinates.coordinates M hν).symm
      (0,NormalizedResponse.force M E c B v u)
  rw [NormalizedResponse.force_symm M E c B
    (NormalizedResponse.symm (SpatialFlux.Periodic.B q true)) u v]

def kappa (ν : ℝ) :=
  NormalizedResponse.kappa ν (CriticalDuhamel.Periodic.productConstant q true)
    (CriticalDuhamel.Periodic.constant true ν)

theorem windowProduct_bound {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u v : Window q T) :
    ‖windowProduct q hT hν u v‖ ≤ kappa q ν * ‖u‖ * ‖v‖ := by
  rw [windowProduct_eq]
  exact ((CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.1.1.1 u v).2

private theorem product_exists {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) :
    ∃! z : Coordinate q,
      (∀ n : ℕ, restriction q (horizon n) z =
        windowProduct q (horizon_pos n) hν
          (restriction q (horizon n) u) (restriction q (horizon n) v)) ∧
      ‖z‖ ≤ 2*(|kappa q ν|*‖u‖*‖v‖) := by
  let w : Family q := fun n => windowProduct q (horizon_pos n) hν
    (restriction q (horizon n) u) (restriction q (horizon n) v)
  have hc : Coherent q w := by
    intro i j hij
    change cut q (horizon_mono hij)
      (windowProduct q (horizon_pos j) hν
        (restriction q (horizon j) u) (restriction q (horizon j) v)) =
      windowProduct q (horizon_pos i) hν
        (restriction q (horizon i) u) (restriction q (horizon i) v)
    simp only [windowProduct_eq]
    rw [cut_duhamel q (horizon_pos i) (horizon_mono hij) hν,
      cut_restriction q,cut_restriction q]
  have hb (n : ℕ) : ‖w n‖ ≤ |kappa q ν|*‖u‖*‖v‖ := by
    have hu := restriction_bound q (horizon n) u
    have hv := restriction_bound q (horizon n) v
    calc
      ‖w n‖ ≤ kappa q ν*‖restriction q (horizon n) u‖*
          ‖restriction q (horizon n) v‖ :=
        windowProduct_bound q (horizon_pos n) hν _ _
      _ ≤ |kappa q ν|*‖restriction q (horizon n) u‖*
          ‖restriction q (horizon n) v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ |kappa q ν|*‖u‖*‖v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hv
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  exact glueWindows q w hc hb

private def productValue {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) : Coordinate q :=
  (product_exists q hν u v).choose

private theorem productValue_restrict {ν : ℝ} (hν : 0 < ν)
    (u v : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (productValue q hν u v) =
      windowProduct q (horizon_pos n) hν
        (restriction q (horizon n) u) (restriction q (horizon n) v) :=
  (product_exists q hν u v).choose_spec.1.1 n

private def productLinear {ν : ℝ} (hν : 0 < ν) :
    Coordinate q →ₗ[ℝ] Coordinate q →ₗ[ℝ] Coordinate q where
  toFun u := {
    toFun := productValue q hν u
    map_add' v w := by
      apply separated q
      intro n
      change restriction q (horizon n) (productValue q hν u (v+w)) =
        restriction q (horizon n) (productValue q hν u v + productValue q hν u w)
      simp only [productValue_restrict,map_add]
    map_smul' r v := by
      apply separated q
      intro n
      change restriction q (horizon n) (productValue q hν u (r • v)) =
        restriction q (horizon n) (r • productValue q hν u v)
      simp only [productValue_restrict,map_smul] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    apply separated q
    intro n
    change restriction q (horizon n) (productValue q hν (u+v) w) =
      restriction q (horizon n) (productValue q hν u w + productValue q hν v w)
    simp only [productValue_restrict,map_add,ContinuousLinearMap.add_apply]
  map_smul' r u := by
    apply LinearMap.ext
    intro w
    apply separated q
    intro n
    change restriction q (horizon n) (productValue q hν (r • u) w) =
      restriction q (horizon n) (r • productValue q hν u w)
    simp only [productValue_restrict,map_smul,ContinuousLinearMap.smul_apply]

/-- Global signed retarded convection, as an actual bounded symmetric
bilinear map on the native Hilbert half-line coordinates. -/
def product {ν : ℝ} (hν : 0 < ν) :
    Coordinate q →L[ℝ] Coordinate q →L[ℝ] Coordinate q :=
  (productLinear q hν).mkContinuous₂ (2*|kappa q ν|) (fun u v => by
    change ‖productValue q hν u v‖ ≤ (2*|kappa q ν|)*‖u‖*‖v‖
    exact (product_exists q hν u v).choose_spec.1.2.trans_eq (by ring))

theorem product_restrict {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (product q hν u v) =
      windowProduct q (horizon_pos n) hν
        (restriction q (horizon n) u) (restriction q (horizon n) v) :=
  productValue_restrict q hν u v n

theorem product_symm {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) :
    product q hν u v = product q hν v u := by
  apply separated q
  intro n
  rw [product_restrict,product_restrict]
  exact windowProduct_symm q (horizon_pos n) hν _ _

theorem linear_restrict {ν : ℝ} (hν : 0 < ν) (u e : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (gghLinearized (product q hν) u e) =
      (ctx q (horizon_pos n) hν).linear
        (restriction q (horizon n) u) (restriction q (horizon n) e) := by
  let U := restriction q (horizon n) u
  let E := restriction q (horizon n) e
  have law := (CriticalDuhamel.Periodic.native_conclusion q true
    (horizon_pos n) hν).2.2.1.1 U E
  rw [gghLinearized,map_sub,map_add,product_restrict,product_restrict]
  change E - (windowProduct q (horizon_pos n) hν U E +
    windowProduct q (horizon_pos n) hν E U) = _
  rw [windowProduct_symm q (horizon_pos n) hν E U,← two_smul ℝ,windowProduct_eq]
  exact law.symm

/-- Two-sided inverse on the half-line, at EVERY reference coordinate.
No assumption of a global unforced nonlinear solution is used. -/
theorem GGH_PERIODIC_HALF_LINE_INVERSE {ν : ℝ} (hν : 0 < ν) (u : Coordinate q) :
    (∀ e, gghLinearized (product q hν) u (response q hν u e) = e) ∧
    (∀ e, response q hν u (gghLinearized (product q hν) u e) = e) := by
  constructor
  · intro e
    apply separated q
    intro n
    rw [linear_restrict,response_restrict]
    exact (window_inverse_laws q (horizon_pos n) hν _ _).1
  · intro e
    apply separated q
    intro n
    rw [response_restrict,linear_restrict]
    exact (window_inverse_laws q (horizon_pos n) hν _ _).2

private abbrev Force := StrongMeasureman.GlobalForcing.HalfLine (V q)

def trace : Coordinate q →L[ℝ] V q :=
  (ContinuousLinearMap.fst ℝ (V q) (Force q)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (V q) (Force q)).toContinuousLinearMap

def heat : V q →L[ℝ] Coordinate q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (V q) (Force q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (V q) (Force q))

/-- The isometric Stokes graph is represented by its weighted coordinate
space itself. Its finite-window physical interpretation is the native
GraphData.solve, not an arbitrary Hilbert equivalence. -/
def stokesData {ν : ℝ} (hν : 0 < ν) :
    CriticalStokesData (V q) (Coordinate q) (Coordinate q) where
  stokes := ContinuousLinearEquiv.refl ℝ (Coordinate q)
  stokes_norm _ := rfl
  trace := trace q
  heat := heat q
  trace_heat _ := rfl
  heat_norm a := by
    have h := WithLp.prod_norm_sq_eq_of_L2 (heat q a)
    change ‖heat q a‖^2 = ‖a‖^2 + ‖(0 : Force q)‖^2 at h
    simp only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at h
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) h.le)
      (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) h.ge)
  heat_orthogonal a w hw := by
    rw [WithLp.prod_inner_apply]
    change ⟪a,w.fst⟫_ℝ + ⟪(0 : Force q),w.snd⟫_ℝ = 0
    change w.fst = 0 at hw
    simp [hw]
  circle := product q hν
  circle_symm := product_symm q hν
  circle_trace u v := by
    have h := congrArg (fun z : Window q (horizon 0) => z.fst)
      (product_restrict q hν u v 0)
    change (product q hν u v).fst =
      (windowProduct q (horizon_pos 0) hν
        (restriction q (horizon 0) u) (restriction q (horizon 0) v)).fst at h
    change (product q hν u v).fst = 0
    rw [h, windowProduct_eq]
    exact RetardedResponse.initial (model q)
      (CriticalDuhamel.Periodic.embedding q true (horizon_pos 0) hν)
      (c_nonneg ν) (CriticalDuhamel.Periodic.convection q true)
      (-NormalizedResponse.scale ν) _ _

/-- Global graph injectivity by the native midpoint identity. This is
not nonlinear surjectivity: the admitted trace domain may be proper. -/
theorem graph_injective {ν : ℝ} (hν : 0 < ν) :
    Function.Injective (criticalDuhamelGraph (product q hν)) := by
  apply PhysicalGraph.graphInjective
  intro u v w h
  have hh : gghLinearized (product q hν) u v =
      gghLinearized (product q hν) u w := h
  exact ((GGH_PERIODIC_HALF_LINE_INVERSE q hν u).2 v).symm.trans
    ((congrArg (response q hν u) hh).trans
      ((GGH_PERIODIC_HALF_LINE_INVERSE q hν u).2 w))

/-- A receiving package for the original M07 strict-chart machinery.
Remaining native smooth reference and physical weak-path lift hypotheses
are deliberately NOT included as conclusions of this package. -/
theorem GGH_PERIODIC_HALF_LINE_GRAPH_CALIBRATION {ν : ℝ} (hν : 0 < ν) :
    Function.Injective (criticalDuhamelGraph (stokesData q hν).circle) ∧
    ∀ u : Coordinate q, ∃ R : Coordinate q →L[ℝ] Coordinate q,
      (∀ e, gghLinearized (stokesData q hν).circle u (R e) = e) ∧
      (∀ e, R (gghLinearized (stokesData q hν).circle u e) = e) :=
  ⟨graph_injective q hν,fun u => ⟨response q hν u,
    (GGH_PERIODIC_HALF_LINE_INVERSE q hν u).1,
    (GGH_PERIODIC_HALF_LINE_INVERSE q hν u).2⟩⟩

#check @GGH_PERIODIC_HALF_LINE_INVERSE
#check @GGH_PERIODIC_HALF_LINE_GRAPH_CALIBRATION
end
end AttackOnStokes.Bridges.O4PeriodicGraph
