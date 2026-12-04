import Spine.Bridges.CriticalDuhamel
import Spine.Bridges.StokesCausality
import Spine.Bridges.StokesRestriction
import StrongMeasuremanGlobalForcing

/-! O4.1--O4.3: periodic half-line coordinate and response bridge.

Native periodic finite-window graph and inverse for dimension q+2,
with homogeneous nonzero-lattice weights. Prove naturality of the
actual response using the Stokes heat formula, not a compatibility
assumption on solutions. Glue the response in the native half-line
L² forcing space. This is an O4 work candidate, not a compilation receipt.
No nonlinear surjectivity or measure exhaustion is asserted.
-/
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

def horizon (n : ℕ) : ℝ := (n : ℝ) + 1
theorem horizon_pos (n : ℕ) : 0 < horizon n := by unfold horizon; positivity
theorem horizon_mono : Monotone horizon := by
  intro i j h
  unfold horizon
  exact add_le_add_right (by exact_mod_cast h) 1

section Cuts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ η : Measure ℝ}

/-- Restrict an actual Bochner class, never choose unrelated window data. -/
private def lpValue (h : η ≤ μ) (f : Lp E 2 μ) : Lp E 2 η :=
  ((Lp.memLp f).mono_measure h).toLp f

private theorem lpValue_ae (h : η ≤ μ) (f : Lp E 2 μ) :
    (lpValue h f : ℝ → E) =ᵐ[η] f := MemLp.coeFn_toLp _

private theorem lpValue_bound (h : η ≤ μ) (f : Lp E 2 μ) :
    ‖lpValue h f‖ ≤ ‖f‖ := by
  rw [lpValue, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ h)

private def lpCut (h : η ≤ μ) : Lp E 2 μ →L[ℝ] Lp E 2 η :=
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 η := {
    toFun := lpValue h
    map_add' f g := by
      apply Lp.ext
      filter_upwards [lpValue_ae h (f+g),
        (Lp.coeFn_add f g).filter_mono (ae_mono h),
        lpValue_ae h f, lpValue_ae h g,
        Lp.coeFn_add (lpValue h f) (lpValue h g)] with t a b c d e
      exact a.trans (b.trans ((congrArg₂ (·+·) c.symm d.symm).trans e.symm))
    map_smul' c f := by
      apply Lp.ext
      filter_upwards [lpValue_ae h (c • f),
        (Lp.coeFn_smul c f).filter_mono (ae_mono h),
        lpValue_ae h f, Lp.coeFn_smul c (lpValue h f)] with t a b e r
      exact a.trans (b.trans ((congrArg (fun z : E => c • z) e.symm).trans r.symm)) }
  L.mkContinuous 1 (fun f => by rw [one_mul]; exact lpValue_bound h f)

private def coordinateCut (h : η ≤ μ) :
    WithLp 2 (E × Lp E 2 μ) →L[ℝ] WithLp 2 (E × Lp E 2 η) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (Lp E 2 η)).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ E (Lp E 2 μ)).prod
      ((lpCut h).comp (ContinuousLinearMap.snd ℝ E (Lp E 2 μ)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E (Lp E 2 μ)).toContinuousLinearMap)

private theorem coordinateCut_ae (h : η ≤ μ) (x : WithLp 2 (E × Lp E 2 μ)) :
    ((coordinateCut h x).snd : ℝ → E) =ᵐ[η] x.snd := lpValue_ae h x.snd

private theorem coordinateCut_bound (h : η ≤ μ) (x : WithLp 2 (E × Lp E 2 μ)) :
    ‖coordinateCut h x‖ ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg x)
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.fst‖^2 + ‖lpValue h x.snd‖^2 ≤ ‖x.fst‖^2 + ‖x.snd‖^2
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (lpValue_bound h _) 2) _
end Cuts

variable (q : ℕ)
private theorem window_le {S T : ℝ} (ht : S ≤ T) :
    volume.restrict (Icc 0 S) ≤ volume.restrict (Icc 0 T) :=
  Measure.restrict_mono_set _ (Icc_subset_Icc_right ht)

private theorem half_le (T : ℝ) :
    volume.restrict (Icc 0 T) ≤ volume.restrict (Ici (0 : ℝ)) :=
  Measure.restrict_mono_set _ (fun _ h => h.1)

def cut {S T : ℝ} (ht : S ≤ T) : Window q T →L[ℝ] Window q S :=
  coordinateCut (window_le ht)

theorem cut_ae {S T : ℝ} (ht : S ≤ T) (x : Window q T) :
    ((cut q ht x).snd : ℝ → V q) =ᵐ[volume.restrict (Icc 0 S)] x.snd :=
  coordinateCut_ae (window_le ht) x

def restriction (T : ℝ) : Coordinate q →L[ℝ] Window q T :=
  coordinateCut (half_le T)

theorem restriction_ae (T : ℝ) (x : Coordinate q) :
    ((restriction q T x).snd : ℝ → V q) =ᵐ[volume.restrict (Icc 0 T)] x.snd :=
  coordinateCut_ae (half_le T) x

theorem restriction_bound (T : ℝ) (x : Coordinate q) :
    ‖restriction q T x‖ ≤ ‖x‖ := coordinateCut_bound (half_le T) x

theorem cut_restriction {S T : ℝ} (ht : S ≤ T) (x : Coordinate q) :
    cut q ht (restriction q T x) = restriction q S x := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · apply Lp.ext
    exact (cut_ae q ht _).trans (((restriction_ae q T x).filter_mono
      (ae_mono (window_le ht))).trans (restriction_ae q S x).symm)

theorem separated {x y : Coordinate q}
    (h : ∀ n : ℕ, restriction q (horizon n) x = restriction q (horizon n) y) :
    x = y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact congrArg (fun z : Window q (horizon 0) => z.fst) (h 0)
  · apply Lp.ext
    apply StrongMeasureman.GlobalForcing.ae_of_windows
    intro n
    have e := congrArg (fun z : Window q (horizon n) => z.snd) (h n)
    calc
      (x.snd : ℝ → V q) =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window n)]
          (restriction q (horizon n) x).snd :=
        (restriction_ae q (horizon n) x).symm
      _ =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window n)]
          (restriction q (horizon n) y).snd := by rw [e]
      _ =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window n)] y.snd :=
        restriction_ae q (horizon n) y

/-- The actual native middle field commutes with restriction. Both
Stokes solutions have the same normalized forcing and initial trace.
The proved cross-horizon Stokes heat formula identifies the traces. -/
theorem middle_restrict {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (x : Window q T) :
    GraphData.mid (model q) (b:=false) (hT:=hS) (hν:=hν) (cut q ht x)
      =ᵐ[volume.restrict (Icc 0 S)]
    GraphData.mid (model q) (b:=false) (hT:=hS.trans_le ht) (hν:=hν) x := by
  let M := model q
  let hT := hS.trans_le ht
  let u := GraphData.solve M false hT hν x
  let v := GraphData.solve M false hS hν (cut q ht x)
  have eu := GraphData.data_eq M false hT hν x
  have ev := GraphData.data_eq M false hS hν (cut q ht x)
  have au : u.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hT hν u)).symm.trans (congrArg Prod.fst eu)
  have av : v.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hS hν v)).symm.trans (congrArg Prod.fst ev)
  have fu : (graphEquiv M false hT hν u).2 = Real.sqrt ν • x.snd := congrArg Prod.snd eu
  have fv : (graphEquiv M false hS hν v).2 = Real.sqrt ν • (cut q ht x).snd := congrArg Prod.snd ev
  have force : ((graphEquiv M false hT hν u).2 : ℝ → V q)
      =ᵐ[volume.restrict (Icc 0 S)] (graphEquiv M false hS hν v).2 := by
    rw [fu,fv]
    filter_upwards [(Lp.coeFn_smul (Real.sqrt ν) x.snd).filter_mono (ae_mono (window_le ht)),
      Lp.coeFn_smul (Real.sqrt ν) (cut q ht x).snd,cut_ae q ht x] with r hu hv e
    exact hu.trans ((congrArg (fun z : V q => Real.sqrt ν • z) e.symm).trans hv.symm)
  filter_upwards [StokesEvaluation.trace_ae (scale M) hS v,
    (StokesEvaluation.trace_ae (scale M) hT u).filter_mono (ae_mono (window_le ht)),
    ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Icc] with r hv hu hr
  have e := StokesCausality.equal_history M false hT hS hν u v
    (au.trans av.symm) force hr ht le_rfl
  have high := StokesCausality.injective_embedding M (hv.symm.trans (e.symm.trans hu))
  exact congrArg (SpectralInterpolation.middle M) high

abbrev ctx {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :=
  CriticalDuhamel.Periodic.domain q true hT hν

private theorem constant_nonneg (ν : ℝ) :
    0 ≤ CriticalDuhamel.Periodic.constant true ν := by
  unfold CriticalDuhamel.Periodic.constant; positivity

theorem window_force_ae {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window q T) :
    (((ctx q hT hν).duhamel u v).snd : ℝ → V q)
      =ᵐ[volume.restrict (Icc 0 T)] fun t =>
      (-NormalizedResponse.scale ν) • CriticalDuhamel.Periodic.convection q true
        (GraphData.mid (model q) (b:=false) (hT:=hT) (hν:=hν) u t)
        (GraphData.mid (model q) (b:=false) (hT:=hT) (hν:=hν) v t) :=
  RetardedResponse.forcing (model q) (CriticalDuhamel.Periodic.embedding q true hT hν)
    (constant_nonneg ν) (CriticalDuhamel.Periodic.convection q true)
    (-NormalizedResponse.scale ν) u v

private theorem window_zero {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window q T) :
    ((ctx q hT hν).duhamel u v).fst = 0 :=
  RetardedResponse.initial (model q) (CriticalDuhamel.Periodic.embedding q true hT hν)
    (constant_nonneg ν) (CriticalDuhamel.Periodic.convection q true)
    (-NormalizedResponse.scale ν) u v

theorem cut_duhamel {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (u v : Window q T) :
    cut q ht ((ctx q (hS.trans_le ht) hν).duhamel u v) =
      (ctx q hS hν).duhamel (cut q ht u) (cut q ht v) := by
  let hT := hS.trans_le ht
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ((ctx q hT hν).duhamel u v).fst =
      ((ctx q hS hν).duhamel (cut q ht u) (cut q ht v)).fst
    exact (window_zero q hT hν u v).trans (window_zero q hS hν _ _).symm
  · apply Lp.ext
    filter_upwards [cut_ae q ht ((ctx q hT hν).duhamel u v),
      (window_force_ae q hT hν u v).filter_mono (ae_mono (window_le ht)),
      window_force_ae q hS hν (cut q ht u) (cut q ht v),
      middle_restrict q hS ht hν u,middle_restrict q hS ht hν v]
      with r hc hl hs hu hv
    exact hc.trans (hl.trans ((congrArg (fun z : V q => (-NormalizedResponse.scale ν) • z)
      (congrArg₂ (fun x y => CriticalDuhamel.Periodic.convection q true x y) hu.symm hv.symm)).trans hs.symm))

private theorem linear_eq {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window q T) :
    (ctx q hT hν).linear u v = v - (2 : ℝ) • (ctx q hT hν).duhamel u v :=
  (CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.2.1.1 u v

theorem cut_linear {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (u v : Window q T) :
    cut q ht ((ctx q (hS.trans_le ht) hν).linear u v) =
      (ctx q hS hν).linear (cut q ht u) (cut q ht v) := by
  rw [linear_eq q (hS.trans_le ht) hν, map_sub, map_smul, cut_duhamel q hS ht hν,
    linear_eq q hS hν]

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
  calc
    cut q ht y = (ctx q hS hν).inverse (cut q ht u)
        ((ctx q hS hν).linear (cut q ht u) (cut q ht y)) :=
      (window_inverse_laws q hS hν (cut q ht u) (cut q ht y)).2.symm
    _ = _ := by rw [← cut_linear q hS ht hν,show (ctx q hT hν).linear u y = e from
      (window_inverse_laws q hT hν u e).1]

def gain (ν R : ℝ) : ℝ :=
  NormalizedResponse.gain
    (NormalizedResponse.kappa ν (CriticalDuhamel.Periodic.productConstant q true)
      (CriticalDuhamel.Periodic.constant true ν)) R

theorem inverse_bound {T ν R : ℝ} (hT : 0 < T) (hν : 0 < ν) (hR : 0 ≤ R)
    (u : Window q T) (hu : ‖u‖ ≤ R) :
    ‖(ctx q hT hν).inverse u‖ ≤ gain q ν R :=
  ((CriticalDuhamel.Periodic.native_conclusion q true hT hν).2.2.2 R hR).2 u hu

abbrev Family := (n : ℕ) → Window q (horizon n)
def Coherent (w : Family q) : Prop :=
  ∀ (i j : ℕ) (h : i ≤ j), cut q (horizon_mono h) (w j) = w i

/-- Glue one actual half-line coordinate; the coarse factor two is
intentional. The restriction equations give uniqueness without a bound. -/
theorem glueWindows (w : Family q) (hc : Coherent q w) {C : ℝ}
    (hb : ∀ n, ‖w n‖ ≤ C) :
    ∃! z : Coordinate q, (∀ n, restriction q (horizon n) z = w n) ∧ ‖z‖ ≤ 2*C := by
  have hC : 0 ≤ C := (norm_nonneg (w 0)).trans (hb 0)
  have init (n : ℕ) : (w n).fst = (w 0).fst :=
    congrArg (fun z : Window q (horizon 0) => z.fst) (hc 0 n (Nat.zero_le n))
  have compatible (i j : ℕ) (h : i ≤ j) :
      ⇑(w i).snd =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window i)] ⇑(w j).snd := by
    have e := congrArg (fun z : Window q (horizon i) => z.snd) (hc i j h)
    have a := cut_ae q (horizon_mono h) (w j)
    rw [e] at a
    exact a
  obtain ⟨f,⟨hf,hr⟩,_⟩ := StrongMeasureman.GlobalForcing.glue
    (fun n => (w n).snd) compatible hC
    (fun n => (WithLp.norm_snd_le (p:=2) (x:=w n)).trans (hb n))
  let z : Coordinate q := WithLp.toLp 2 ((w 0).fst,f)
  have hz (n : ℕ) : restriction q (horizon n) z = w n := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (init n).symm
    · apply Lp.ext
      exact (restriction_ae q (horizon n) z).trans (hr n)
  have ha : ‖(w 0).fst‖ ≤ C := (WithLp.norm_fst_le (p:=2) (x:=w 0)).trans (hb 0)
  have bound : ‖z‖ ≤ 2*C := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(w 0).fst‖^2 + ‖f‖^2 ≤ (2*C)^2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    nlinarith [sq_nonneg C]
  exact ⟨z,⟨hz,bound⟩,fun y hy => separated q (fun n => (hy.1 n).trans (hz n).symm)⟩

/-- O4 periodic half-line inverse at every reference coordinate,
including forced reference paths. The actual finite-window inverse
responses glue uniquely, with a bound independent of the horizon. -/
theorem GGH_PERIODIC_HALF_LINE_RESPONSE
    {ν : ℝ} (hν : 0 < ν) (u e : Coordinate q) :
    ∃! z : Coordinate q,
      (∀ n : ℕ, restriction q (horizon n) z =
        (ctx q (horizon_pos n) hν).inverse
          (restriction q (horizon n) u) (restriction q (horizon n) e)) ∧
      ‖z‖ ≤ 2 * (|gain q ν ‖u‖| * ‖e‖) := by
  let w : Family q := fun n => (ctx q (horizon_pos n) hν).inverse
    (restriction q (horizon n) u) (restriction q (horizon n) e)
  have hc : Coherent q w := by
    intro i j hij
    change cut q (horizon_mono hij) ((ctx q (horizon_pos j) hν).inverse
      (restriction q (horizon j) u) (restriction q (horizon j) e)) = w i
    rw [cut_inverse q (horizon_pos i) (horizon_mono hij) hν,
      cut_restriction q, cut_restriction q] <;> rfl
  have hb (n : ℕ) : ‖w n‖ ≤ |gain q ν ‖u‖| * ‖e‖ := by
    let R := (ctx q (horizon_pos n) hν).inverse (restriction q (horizon n) u)
    have hR : ‖R‖ ≤ gain q ν ‖u‖ :=
      inverse_bound q (horizon_pos n) hν (norm_nonneg u) _ (restriction_bound q _ u)
    calc
      ‖w n‖ ≤ ‖R‖ * ‖restriction q (horizon n) e‖ := R.le_opNorm _
      _ ≤ |gain q ν ‖u‖| * ‖e‖ :=
        mul_le_mul (hR.trans (le_abs_self _)) (restriction_bound q _ e)
          (norm_nonneg _) (abs_nonneg _)
  exact glueWindows q w hc hb

/-- Bounded, real-linear half-line inverse response, constructed from
the unique glued physical finite-window responses. -/
def response {ν : ℝ} (hν : 0 < ν) (u : Coordinate q) :
    Coordinate q →L[ℝ] Coordinate q :=
  let value := fun e => (GGH_PERIODIC_HALF_LINE_RESPONSE q hν u e).choose
  let law := fun e => (GGH_PERIODIC_HALF_LINE_RESPONSE q hν u e).choose_spec.1
  let L : Coordinate q →ₗ[ℝ] Coordinate q := {
    toFun := value
    map_add' x y := by
      apply separated q
      intro n
      rw [map_add, (law (x+y)).1 n, (law x).1 n, (law y).1 n, map_add, map_add]
    map_smul' c x := by
      apply separated q
      intro n
      rw [map_smul, (law (c • x)).1 n, (law x).1 n, map_smul, map_smul] }
  L.mkContinuous (2*|gain q ν ‖u‖|) (fun e => by
    have he := (law e).2
    calc
      ‖value e‖ ≤ 2*(|gain q ν ‖u‖|*‖e‖) := he
      _ = (2*|gain q ν ‖u‖|)*‖e‖ := by ring)

theorem response_restrict {ν : ℝ} (hν : 0 < ν) (u e : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (response q hν u e) =
      (ctx q (horizon_pos n) hν).inverse
        (restriction q (horizon n) u) (restriction q (horizon n) e) :=
  (GGH_PERIODIC_HALF_LINE_RESPONSE q hν u e).choose_spec.1.1 n

#check @GGH_PERIODIC_HALF_LINE_RESPONSE
#check @response_restrict
end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
