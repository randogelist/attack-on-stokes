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

def windowProduct {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :
    Window q T →L[ℝ] Window q T →L[ℝ] Window q T :=
  M4_2.signedDuhamel (ResponseCoordinates.coordinates (model q) hν)
    (NormalizedResponse.force (model q)
      (CriticalDuhamel.Periodic.embedding q true hT hν)
      (embedding_constant_nonneg hν) (CriticalDuhamel.Periodic.convection q true))

theorem windowProduct_eq {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u v : Window q T) :
    windowProduct q hT hν u v = (ctx q hT hν).duhamel u v := by
  let M := model q
  let E := CriticalDuhamel.Periodic.embedding q true hT hν
  let B := CriticalDuhamel.Periodic.convection q true
  let c := embedding_constant_nonneg hν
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
  let c := embedding_constant_nonneg hν
  have hforce := NormalizedResponse.force_symm M E c B
    (NormalizedResponse.symm (SpatialFlux.Periodic.B q true)) u v
  have e := congrArg
    (fun f : F M T => -(ResponseCoordinates.coordinates M (T := T) hν).symm (0, f)) hforce
  exact e

def kappa (ν : ℝ) :=
  NormalizedResponse.kappa ν (CriticalDuhamel.Periodic.productConstant q true)
    (CriticalDuhamel.Periodic.constant true ν)

theorem windowProduct_bound {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u v : Window q T) :
    ‖windowProduct q hT hν u v‖ ≤ kappa q ν * ‖u‖ * ‖v‖ := by
  have e := congrArg (fun z : Window q T => ‖z‖) (windowProduct_eq q hT hν u v)
  exact e.trans_le ((CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.1.1.1 u v).2

private theorem cut_product {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (u v : Window q T) :
    cut q ht (windowProduct q (hS.trans_le ht) hν u v) =
      windowProduct q hS hν (cut q ht u) (cut q ht v) := by
  have e := congrArg (cut q ht) (windowProduct_eq q (hS.trans_le ht) hν u v)
  exact e.trans ((cut_duhamel q hS ht hν u v).trans
    (windowProduct_eq q hS hν (cut q ht u) (cut q ht v)).symm)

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
    have e := cut_product q (horizon_pos i) (horizon_mono hij) hν
      (restriction q (horizon j) u) (restriction q (horizon j) v)
    exact e.trans (congrArg₂
      (fun a b : Window q (horizon i) => windowProduct q (horizon_pos i) hν a b)
      (cut_restriction q (horizon_mono hij) u) (cut_restriction q (horizon_mono hij) v))
  have hb (n : ℕ) : ‖w n‖ ≤ |kappa q ν|*‖u‖*‖v‖ := by
    have hu := restriction_bound q (horizon n) u
    have hv := restriction_bound q (horizon n) v
    have hw := windowProduct_bound q (horizon_pos n) hν
      (restriction q (horizon n) u) (restriction q (horizon n) v)
    have hku := mul_le_mul (le_abs_self (kappa q ν)) hu
      (norm_nonneg (restriction q (horizon n) u)) (abs_nonneg _)
    exact hw.trans (mul_le_mul hku hv (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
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
    Coordinate q →ₗ[ℝ] Coordinate q →ₗ[ℝ] Coordinate q :=
  Windows.liftBilinear (X := Coordinate q) (Y := fun n => Window q (horizon n))
    (fun n => restriction q (horizon n))
    (fun x y h => separated q (x := x) (y := y) h)
    (fun n => windowProduct q (horizon_pos n) hν)
    (productValue q hν) (productValue_restrict q hν)

/-- Global signed retarded convection, as an actual bounded symmetric
bilinear map on the native Hilbert half-line coordinates. -/
def product {ν : ℝ} (hν : 0 < ν) :
    Coordinate q →L[ℝ] Coordinate q →L[ℝ] Coordinate q :=
  (productLinear q hν).mkContinuous₂ (2*|kappa q ν|) (fun u v => by
    change ‖productValue q hν u v‖ ≤ (2*|kappa q ν|)*‖u‖*‖v‖
    exact (product_exists q hν u v).choose_spec.1.2.trans_eq (by simp only [mul_assoc]))

theorem product_restrict {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (product q hν u v) =
      windowProduct q (horizon_pos n) hν
        (restriction q (horizon n) u) (restriction q (horizon n) v) :=
  productValue_restrict q hν u v n

private theorem product_duhamel {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (product q hν u v) =
      (ctx q (horizon_pos n) hν).duhamel
        (restriction q (horizon n) u) (restriction q (horizon n) v) :=
  (product_restrict q hν u v n).trans (windowProduct_eq q (horizon_pos n) hν
    (restriction q (horizon n) u) (restriction q (horizon n) v))

theorem product_symm {ν : ℝ} (hν : 0 < ν) (u v : Coordinate q) :
    product q hν u v = product q hν v u := by
  apply separated q
  intro n
  have h := windowProduct_symm q (horizon_pos n) hν
    (restriction q (horizon n) u) (restriction q (horizon n) v)
  exact (product_restrict q hν u v n).trans (h.trans (product_restrict q hν v u n).symm)

theorem linear_restrict {ν : ℝ} (hν : 0 < ν) (u e : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (gghLinearized (product q hν) u e) =
      (ctx q (horizon_pos n) hν).linear
        (restriction q (horizon n) u) (restriction q (horizon n) e) := by
  let U := restriction q (horizon n) u
  let E := restriction q (horizon n) e
  have law := window_linear_eq q (horizon_pos n) hν U E
  have h := Windows.map_sub_pair (restriction q (horizon n)) e
    (product q hν u e) (product q hν e u) ((ctx q (horizon_pos n) hν).duhamel U E)
    (product_symm q hν e u) (product_duhamel q hν u e n)
  exact h.trans law.symm

/-- Two-sided inverse on the half-line, at EVERY reference coordinate.
No assumption of a global unforced nonlinear solution is used. -/
theorem GGH_PERIODIC_HALF_LINE_INVERSE {ν : ℝ} (hν : 0 < ν) (u : Coordinate q) :
    (∀ e, gghLinearized (product q hν) u (response q hν u e) = e) ∧
    (∀ e, response q hν u (gghLinearized (product q hν) u e) = e) := by
  constructor
  · intro e
    apply separated q
    intro n
    let x := restriction q (horizon n) u
    let y := restriction q (horizon n) e
    let D := ctx q (horizon_pos n) hν
    exact (linear_restrict q hν u (response q hν u e) n).trans
      ((congrArg (D.linear x) (response_restrict q hν u e n)).trans
        (window_inverse_laws q (horizon_pos n) hν x y).1)
  · intro e
    apply separated q
    intro n
    let x := restriction q (horizon n) u
    let y := restriction q (horizon n) e
    let D := ctx q (horizon_pos n) hν
    exact (response_restrict q hν u (gghLinearized (product q hν) u e) n).trans
      ((congrArg (D.inverse x) (linear_restrict q hν u e n)).trans
        (window_inverse_laws q (horizon_pos n) hν x y).2)

private abbrev Force := StrongMeasureman.GlobalForcing.HalfLine (V q)

def trace : Coordinate q →L[ℝ] V q :=
  WithLp.fstL 2 ℝ (V q) (Force q)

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
  heat_norm a := WithLp.norm_toLp_fst 2 (V q) (Force q) a
  heat_orthogonal a w hw := by
    rw [WithLp.prod_inner_apply]
    change ⟪a,w.fst⟫_ℝ + ⟪(0 : Force q),w.snd⟫_ℝ = 0
    change w.fst = 0 at hw
    simp [hw]
  circle := product q hν
  circle_symm := product_symm q hν
  circle_trace u v := by
    have h := congrArg (fun z : Window q (horizon 0) => z.fst)
      (product_duhamel q hν u v 0)
    have hz := window_zero q (horizon_pos 0) hν
      (restriction q (horizon 0) u) (restriction q (horizon 0) v)
    exact (Windows.restriction_fst (V q) (horizon 0) (product q hν u v)).symm.trans
      (h.trans hz)

/-- Global graph injectivity by the native midpoint identity. This is
not nonlinear surjectivity: the admitted trace domain may be proper. -/
theorem graph_injective {ν : ℝ} (hν : 0 < ν) :
    Function.Injective (criticalDuhamelGraph (product q hν)) := by
  refine PhysicalGraph.graphInjective (product q hν) ?_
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
