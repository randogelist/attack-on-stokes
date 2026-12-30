import Spine.Bridges.O4PeriodicHalfLine.Windows
import Spine.Bridges.O4PeriodicHalfLine.History
import Spine.Bridges.O4PeriodicHalfLine.Transport
import Spine.Bridges.CriticalDuhamel
import Spine.Bridges.StokesRestriction

/-! Specialize the window and causality lemmas to the native periodic graph. -/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

abbrev model (q : ℕ) := CriticalDuhamel.Periodic.model q true
abbrev V (q : ℕ) := H (model q)
abbrev Window (q : ℕ) (T : ℝ) := Data (model q) T
abbrev Coordinate (q : ℕ) :=
  WithLp 2 (V q × StrongMeasureman.GlobalForcing.HalfLine (V q))

variable (q : ℕ)

def cut {S T : ℝ} (ht : S ≤ T) : Window q T →L[ℝ] Window q S :=
  Windows.cut (V q) ht

theorem cut_ae {S T : ℝ} (ht : S ≤ T) (x : Window q T) :
    ((cut q ht x).snd : ℝ → V q) =ᵐ[volume.restrict (Icc 0 S)] x.snd :=
  Windows.cut_ae (V q) ht x

def restriction (T : ℝ) : Coordinate q →L[ℝ] Window q T :=
  Windows.restriction (V q) T

theorem restriction_ae (T : ℝ) (x : Coordinate q) :
    ((restriction q T x).snd : ℝ → V q) =ᵐ[volume.restrict (Icc 0 T)] x.snd :=
  Windows.restriction_ae (V q) T x

theorem restriction_bound (T : ℝ) (x : Coordinate q) :
    ‖restriction q T x‖ ≤ ‖x‖ :=
  Windows.restriction_bound (V q) T x

theorem cut_restriction {S T : ℝ} (ht : S ≤ T) (x : Coordinate q) :
    cut q ht (restriction q T x) = restriction q S x :=
  Windows.cut_restriction (V q) ht x

theorem separated {x y : Coordinate q}
    (h : ∀ n : ℕ, restriction q (horizon n) x = restriction q (horizon n) y) :
    x = y :=
  Windows.separated (V q) h

theorem middle_restrict {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (x : Window q T) :
    GraphData.mid (model q) (b:=false) (hT:=hS) (hν:=hν) (cut q ht x)
      =ᵐ[volume.restrict (Icc 0 S)]
    GraphData.mid (model q) (b:=false) (hT:=hS.trans_le ht) (hν:=hν) x :=
  Windows.middle_restrict (model q) hS ht hν x (cut q ht x)
    (Windows.cut_fst (V q) ht x) (cut_ae q ht x)

abbrev ctx {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :=
  CriticalDuhamel.Periodic.domain q true hT hν

/-- Both the signed response and the global product use this same
nonnegativity witness at positive viscosity. -/
theorem embedding_constant_nonneg {ν : ℝ} (hν : 0 < ν) :
    0 ≤ CriticalDuhamel.Periodic.constant true ν :=
  mul_nonneg (Real.sqrt_nonneg (PeriodicGraph.gapFactor true))
    (Real.rpow_nonneg hν.le (-(1/4:ℝ)))

theorem window_force_ae {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window q T) :
    (((ctx q hT hν).duhamel u v).snd : ℝ → V q)
      =ᵐ[volume.restrict (Icc 0 T)] fun t =>
      (-NormalizedResponse.scale ν) • CriticalDuhamel.Periodic.convection q true
        (GraphData.mid (model q) (b:=false) (hT:=hT) (hν:=hν) u t)
        (GraphData.mid (model q) (b:=false) (hT:=hT) (hν:=hν) v t) :=
  RetardedResponse.forcing (model q) (CriticalDuhamel.Periodic.embedding q true hT hν)
    (embedding_constant_nonneg hν) (CriticalDuhamel.Periodic.convection q true)
    (-NormalizedResponse.scale ν) u v

theorem window_zero {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window q T) :
    ((ctx q hT hν).duhamel u v).fst = 0 :=
  ((CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.1.1.1 u v).1

theorem cut_duhamel {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (u v : Window q T) :
    cut q ht ((ctx q (hS.trans_le ht) hν).duhamel u v) =
      (ctx q hS hν).duhamel (cut q ht u) (cut q ht v) := by
  let hT := hS.trans_le ht
  let a := (ctx q hT hν).duhamel u v
  let b := (ctx q hS hν).duhamel (cut q ht u) (cut q ht v)
  refine Windows.data_ext (x := cut q ht a) (y := b) ?_ ?_
  · exact (Windows.cut_fst (V q) ht a).trans ((window_zero q hT hν u v).trans
      (window_zero q hS hν (cut q ht u) (cut q ht v)).symm)
  · have hl := (window_force_ae q hT hν u v).filter_mono (ae_mono (Windows.window_le ht))
    have hs := window_force_ae q hS hν (cut q ht u) (cut q ht v)
    have hmid := (middle_restrict q hS ht hν u).comp₂
      (fun x y : V q => (-NormalizedResponse.scale ν) •
        CriticalDuhamel.Periodic.convection q true x y)
      (middle_restrict q hS ht hν v)
    exact (cut_ae q ht a).trans (hl.trans (hmid.symm.trans hs.symm))

theorem window_linear_eq {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window q T) :
    (ctx q hT hν).linear u v = v - (2 : ℝ) • (ctx q hT hν).duhamel u v :=
  (CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.2.1.1 u v

theorem cut_linear {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (u v : Window q T) :
    cut q ht ((ctx q (hS.trans_le ht) hν).linear u v) =
      (ctx q hS hν).linear (cut q ht u) (cut q ht v) := by
  let c := cut q ht
  let d := (ctx q (hS.trans_le ht) hν).duhamel u v
  have hd := Windows.map_sub_two c v d ((ctx q hS hν).duhamel (c u) (c v))
    (cut_duhamel q hS ht hν u v)
  exact (congrArg c (window_linear_eq q (hS.trans_le ht) hν u v)).trans
    (hd.trans (window_linear_eq q hS hν (c u) (c v)).symm)

theorem window_inverse_laws {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u e : Window q T) :
    (ctx q hT hν).linear u ((ctx q hT hν).inverse u e) = e ∧
    (ctx q hT hν).inverse u ((ctx q hT hν).linear u e) = e :=
  (CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.2.1.2 u e

/-- No response-coherence premise: it follows from the actual physical
restriction and the two finite-horizon inverse laws. -/
theorem cut_inverse {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (u e : Window q T) :
    cut q ht ((ctx q (hS.trans_le ht) hν).inverse u e) =
      (ctx q hS hν).inverse (cut q ht u) (cut q ht e) := by
  let hT := hS.trans_le ht
  let y := (ctx q hT hν).inverse u e
  have h := (cut_linear q hS ht hν u y).symm.trans
    (congrArg (cut q ht) (window_inverse_laws q hT hν u e).1)
  exact (window_inverse_laws q hS hν (cut q ht u) (cut q ht y)).2.symm.trans
    (congrArg ((ctx q hS hν).inverse (cut q ht u)) h)

def gain (ν R : ℝ) : ℝ :=
  NormalizedResponse.gain
    (NormalizedResponse.kappa ν (CriticalDuhamel.Periodic.productConstant q true)
      (CriticalDuhamel.Periodic.constant true ν)) R

theorem inverse_bound {T ν R : ℝ} (hT : 0 < T) (hν : 0 < ν) (hR : 0 ≤ R)
    (u : Window q T) (hu : ‖u‖ ≤ R) :
    ‖(ctx q hT hν).inverse u‖ ≤ gain q ν R :=
  ((CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.2.2 R hR).2 u hu

end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
