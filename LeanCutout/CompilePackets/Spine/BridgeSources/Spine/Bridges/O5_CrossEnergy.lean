import Spine.Bridges.O5_SerrinComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # O5: cross-energy identity from finite spatial tests

The pinned mathlib absolute-continuity FTC supplies the exact product
identity for scalar primitives with integrable rates. Finite spatial
test sums consequently have a cross-energy balance without a continuity
assumption on their rates. A converging spatial-test approximation
passes that identity to the original energy pairing.

The remaining native task is to construct the admissible approximation
and prove its convergence for the actual weak momentum tests and
physical gradient pairings. No global existence or regularity assumption
is used in the time-product, limit, or algebraic cancellation arguments.

Source candidate only; native compilation is pending.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Interval BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

/-- Scalar testing product rule for genuinely integrable momentum
rates, not a pointwise differentiability hypothesis. -/
theorem integral_product_primitive {f g : ℝ → ℝ} {a b T : ℝ}
    (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) :
    (∫ r in (0:ℝ)..T,
      f r * (b + ∫ s in (0:ℝ)..r, g s) +
        (a + ∫ s in (0:ℝ)..r, f s) * g r) =
    (a + ∫ r in (0:ℝ)..T, f r) *
      (b + ∫ r in (0:ℝ)..T, g r) - a*b := by
  let F (t : ℝ) := a + ∫ r in (0:ℝ)..t,f r
  let G (t : ℝ) := b + ∫ r in (0:ℝ)..t,g r
  have ha : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 T :=
    (contDiff_const (c:=a) : ContDiff ℝ 1 (fun _ : ℝ => a)).contDiffOn.absolutelyContinuousOnInterval
  have hb : AbsolutelyContinuousOnInterval (fun _ : ℝ => b) 0 T :=
    (contDiff_const (c:=b) : ContDiff ℝ 1 (fun _ : ℝ => b)).contDiffOn.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    ha.add (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hG : AbsolutelyContinuousOnInterval G 0 T :=
    hb.add (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hF.integral_deriv_mul_eq_sub hG
  have h0F : F 0 = a := by simp [F]
  have h0G : G 0 = b := by simp [G]
  rw [h0F,h0G] at hprod
  change (∫ r in (0:ℝ)..T, f r * G r + F r * g r) = F T * G T - a*b
  rw [← hprod]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf.ae_hasDerivAt_integral,hg.ae_hasDerivAt_integral]
    with r hr hs hri
  have hrI := uIoc_subset_uIcc hri
  have hdf : HasDerivAt F (f r) r := (hr hrI 0 left_mem_uIcc).const_add a
  have hdg : HasDerivAt G (g r) r := (hs hrI 0 left_mem_uIcc).const_add b
  rw [hdf.deriv,hdg.deriv]

/-- At each finite spatial cutoff, the cross balance follows from the
integrated scalar momentum equations for its test coordinates. -/
theorem finite_test_cross_identity {ι : Type*} (s : Finset ι)
    (x y f g : ι → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 T)
    (hx : ∀ i ∈ s, ∀ t ∈ Icc 0 T, x i t = x i 0 + ∫ r in (0:ℝ)..t,f i r)
    (hy : ∀ i ∈ s, ∀ t ∈ Icc 0 T, y i t = y i 0 + ∫ r in (0:ℝ)..t,g i r) :
    (∑ i ∈ s,x i T * y i T) - (∑ i ∈ s,x i 0 * y i 0) =
      ∫ t in (0:ℝ)..T, ∑ i ∈ s,(f i t * y i t + x i t * g i t) := by
  have cx (i : ι) (hi : i ∈ s) : ContinuousOn (x i) (uIcc 0 T) := by
    apply (continuousOn_const.add
      ((hf i hi).absolutelyContinuousOnInterval_intervalIntegral
        (c:=0) left_mem_uIcc).continuousOn).congr
    intro t ht
    exact hx i hi t (by rwa [uIcc_of_le hT] at ht)
  have cy (i : ι) (hi : i ∈ s) : ContinuousOn (y i) (uIcc 0 T) := by
    apply (continuousOn_const.add
      ((hg i hi).absolutelyContinuousOnInterval_intervalIntegral
        (c:=0) left_mem_uIcc).continuousOn).congr
    intro t ht
    exact hy i hi t (by rwa [uIcc_of_le hT] at ht)
  have hInt (i : ι) (hi : i ∈ s) :
      IntervalIntegrable (fun t => f i t*y i t+x i t*g i t) volume 0 T :=
    ((hf i hi).mul_continuousOn (cy i hi)).add
      ((hg i hi).continuousOn_mul (cx i hi))
  have hterm (i : ι) (hi : i ∈ s) :
      (∫ t in (0:ℝ)..T,f i t*y i t+x i t*g i t) =
        x i T*y i T-x i 0*y i 0 := by
    calc
      _ = ∫ t in (0:ℝ)..T,
        f i t*(y i 0 + ∫ r in (0:ℝ)..t,g i r) +
          (x i 0 + ∫ r in (0:ℝ)..t,f i r)*g i t := by
        apply intervalIntegral.integral_congr_ae
        exact Eventually.of_forall fun t ht => by
          have htI : t ∈ Icc 0 T := by
            rw [← uIcc_of_le hT]
            exact uIoc_subset_uIcc ht
          rw [← hx i hi t htI,← hy i hi t htI]
      _ = _ := by
        rw [integral_product_primitive (hf i hi) (hg i hi),
          ← hx i hi T ⟨hT,le_rfl⟩,← hy i hi T ⟨hT,le_rfl⟩]
  rw [intervalIntegral.integral_finsetSum hInt,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => (hterm i hi).symm

/-- Passing the finite spatial-test identity to the limit requires only
convergence of its two endpoint pairings and integrated cross rate.
No stronger pointwise convergence of rates is asserted. -/
theorem finite_test_cross_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : ℝ → E) (r : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ → Finset ℕ) (X Y F G : ℕ → ℕ → ℝ → ℝ)
    (hf : ∀ N i, i ∈ s N → IntervalIntegrable (F N i) volume 0 T)
    (hg : ∀ N i, i ∈ s N → IntervalIntegrable (G N i) volume 0 T)
    (hx : ∀ N i, i ∈ s N → ∀ t ∈ Icc 0 T,
      X N i t = X N i 0 + ∫ z in (0:ℝ)..t,F N i z)
    (hy : ∀ N i, i ∈ s N → ∀ t ∈ Icc 0 T,
      Y N i t = Y N i 0 + ∫ z in (0:ℝ)..t,G N i z)
    (htrace : ∀ t ∈ Icc 0 T,
      Tendsto (fun N => ∑ i ∈ s N,X N i t*Y N i t)
        atTop (𝓝 ⟪x t,y t⟫_ℝ))
    (hrate : Tendsto (fun N => ∫ t in (0:ℝ)..T,
      ∑ i ∈ s N,(F N i t*Y N i t+X N i t*G N i t))
      atTop (𝓝 (∫ t in (0:ℝ)..T,r t))) :
    ⟪x T,y T⟫_ℝ - ⟪x 0,y 0⟫_ℝ = ∫ t in (0:ℝ)..T,r t := by
  have h := (htrace T ⟨hT,le_rfl⟩).sub (htrace 0 ⟨le_rfl,hT⟩)
  have h' : Tendsto
      (fun N => ∫ t in (0:ℝ)..T,
        ∑ i ∈ s N,(F N i t*Y N i t+X N i t*G N i t))
      atTop (𝓝 (⟪x T,y T⟫_ℝ-⟪x 0,y 0⟫_ℝ)) := by
    apply h.congr'
    exact Eventually.of_forall fun N =>
      finite_test_cross_identity (s N) (X N) (Y N) (F N) (G N) hT
        (hf N) (hg N) (hx N) (hy N)
  exact tendsto_nhds_unique h' hrate

/-- Spatial algebra at admissible smooth tests: the sum of the two
advective cross terms is exactly the relative trilinear term.
No bounded trilinear operator on all L² fields is postulated. -/
theorem advective_cross_cancellation {E : Type*} [AddCommGroup E]
    (B : E → E → E → ℝ)
    (h1 : ∀ x y z w,B (x+y) z w = B x z w + B y z w)
    (h2 : ∀ x y z w,B x (y+z) w = B x y w+B x z w)
    (h3 : ∀ x y z w,B x y (z+w) = B x y z+B x y w)
    (skew : ∀ x y z,B x y z = - B x z y)
    (u w : E) :
    B u u (u+w)+B (u+w) (u+w) u = B w w u := by
  have huu : B u u u = 0 := by linarith [skew u u u]
  have hwu : B w u u = 0 := by linarith [skew w u u]
  rw [h3,h1,h2,h2,huu,hwu]
  linarith [skew u u w]

/-- Exact polarization of the kinetic and gradient energies. The cross
identity has the physical sign: its derivative is -2ν times the
gradient pairing minus the remaining relative convection term. -/
theorem relativeEnergy_of_crossIdentity
    {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (u v : ℝ → E) (gu gv : ℝ → J) (N : ℝ → ℝ)
    (ν : ℝ) {T : ℝ}
    (hT : 0 ≤ T)
    (hiu : IntervalIntegrable (fun t => ‖gu t‖^2) volume 0 T)
    (hiv : IntervalIntegrable (fun t => ‖gv t‖^2) volume 0 T)
    (hic : IntervalIntegrable (fun t => ⟪gu t,gv t⟫_ℝ) volume 0 T)
    (hin : IntervalIntegrable N volume 0 T)
    (hu : ‖u T‖^2 + 2*ν*(∫ r in (0:ℝ)..T,‖gu r‖^2) ≤ ‖u 0‖^2)
    (hv : ‖v T‖^2 + 2*ν*(∫ r in (0:ℝ)..T,‖gv r‖^2) ≤ ‖v 0‖^2)
    (hc : ⟪u T,v T⟫_ℝ-⟪u 0,v 0⟫_ℝ =
      -2*ν*(∫ r in (0:ℝ)..T,⟪gu r,gv r⟫_ℝ) - ∫ r in (0:ℝ)..T,N r) :
    ‖u T-v T‖^2 + 2*ν*(∫ r in (0:ℝ)..T,‖gu r-gv r‖^2) ≤
      ‖u 0-v 0‖^2 + 2*(∫ r in (0:ℝ)..T,N r) := by
  have hd : (∫ r in (0:ℝ)..T,‖gu r-gv r‖^2) =
      (∫ r in (0:ℝ)..T,‖gu r‖^2) + (∫ r in (0:ℝ)..T,‖gv r‖^2)
        - 2*(∫ r in (0:ℝ)..T,⟪gu r,gv r⟫_ℝ) := by
    calc
      _ = ∫ r in (0:ℝ)..T,
          (‖gu r‖^2+‖gv r‖^2)-2*⟪gu r,gv r⟫_ℝ := by
        apply intervalIntegral.integral_congr_ae
        exact Eventually.of_forall fun r _ => by rw [norm_sub_sq_real]; ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hiu.add hiv) (hic.const_mul 2),
          intervalIntegral.integral_add hiu hiv,intervalIntegral.integral_const_mul]
  rw [norm_sub_sq_real (u T) (v T),norm_sub_sq_real (u 0) (v 0),hd]
  linarith only [hu,hv,hc]

/-- Integrate the pointwise Serrin absorption inequality. Only its
physical a.e. spatial estimate is required; the scalar absorption and
time integration are independent of any PDE existence theorem. -/
theorem relativeEnergy_absorb
    {e D N b : ℝ → ℝ} {ν T : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (hD : IntervalIntegrable D volume 0 T)
    (hN : IntervalIntegrable N volume 0 T)
    (hb : IntervalIntegrable (fun r => b r*e r) volume 0 T)
    (hD0 : ∀ᵐ r ∂volume.restrict (Icc 0 T),0 ≤ D r)
    (hpoint : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      2*N r ≤ ν*D r+b r*e r)
    (hrel : e T+2*ν*(∫ r in (0:ℝ)..T,D r) ≤
      e 0+2*(∫ r in (0:ℝ)..T,N r)) :
    e T ≤ e 0+∫ r in (0:ℝ)..T,b r*e r := by
  have hI := intervalIntegral.integral_mono_ae_restrict hT
    (hN.const_mul 2) ((hD.const_mul ν).add hb) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hD.const_mul ν) hb,
    intervalIntegral.integral_const_mul] at hI
  have hnon := mul_nonneg hν (intervalIntegral.integral_nonneg_of_ae_restrict hT hD0)
  linarith only [hrel,hI,hnon]

section NativeHandoff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable [MeasurableSpace (Field M)] [BorelSpace (Field M)]

private theorem cross_horizon_nonneg (n : ℕ) : 0 ≤ horizon n := by
  unfold horizon
  positivity

/-- At every finite-action graph prefix the exact graph kinetic-energy
bound yields the real gradient-energy inequality, once the supplied
physical gradient agrees with its Fourier H¹ charge a.e. -/
theorem graph_gradient_energy {S : Type*}
    (datum : S → Field M) (G : Field M → ℝ≥0∞)
    {ν : ℝ} (hν : 0 < ν) {a : S} {n : ℕ}
    (u : PrefixPath M n)
    (hu : (a,u) ∈ physicalPrefixGraph M datum ν n G)
    {J : Type*} [NormedAddCommGroup J]
    (gu : ℝ → J)
    (hi : IntegrableOn (fun r => ‖gu r‖^2) (Icc 0 (horizon n)))
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      G (extendPath M u r) = ENNReal.ofReal (‖gu r‖^2)) :
    ∀ t ∈ Icc 0 (horizon n),
      ‖extendPath M u t‖^2+2*ν*(∫ r in (0:ℝ)..t,‖gu r‖^2) ≤
        ‖extendPath M u 0‖^2 := by
  intro t ht
  have henergy : (a,u) ∈ energyGraph (S:=S) M ν n G := hu.2.2.2
  have h0 : (0:ℝ) ∈ Icc 0 (horizon n) := ⟨le_rfl,cross_horizon_nonneg n⟩
  have H : u ∈ intervalEnergySet M n G ν 0 t := by
    unfold energyGraph at henergy
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp henergy ⟨0,h0⟩) ⟨t,ht⟩) ht.1
  let R := (‖extendPath M u 0‖^2-‖extendPath M u t‖^2)/(2*ν)
  have hR : 0 ≤ R := div_nonneg (sub_nonneg.mpr H.1) (by positivity)
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 (horizon n) := Icc_subset_Icc le_rfl ht.2
  have he : windowDissipation M n G 0 t u =
      ENNReal.ofReal (∫ r in Icc 0 t,‖gu r‖^2) := by
    unfold windowDissipation
    rw [ofReal_integral_eq_lintegral_ofReal (hi.mono_set hsub)
      (Eventually.of_forall fun r => sq_nonneg ‖gu r‖)]
    exact lintegral_congr_ae (hG.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hb : windowDissipation M n G 0 t u ≤ ENNReal.ofReal R := H.2
  rw [he] at hb
  have hr := (ENNReal.ofReal_le_ofReal_iff hR).mp hb
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  change (∫ r in Icc 0 t,‖gu r‖^2) ≤ R at hr
  dsimp [R] at hr
  have hr' := (le_div_iff₀ (show 0 < 2*ν by positivity)).mp hr
  linarith only [hr']

/-- The spatial cross-rate estimate, with the Sobolev embedding constant
absorbed into K, has precisely the MMSM coefficient after Young
absorption. This is a scalar theorem; establishing the spatial
trilinear estimate itself remains a native analytic obligation. -/
theorem serrin_absorb_of_midpoint {ν K U X Y N : ℝ}
    (hν : 0 < ν) (hK : 0 ≤ K) (hU : 0 ≤ U) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hN : 2*N ≤ 2*K*Real.sqrt U*X*Real.sqrt (Y*X)) :
    2*N ≤ ν*X^2+(2*K^4/ν^3)*U^2*Y^2 := by
  have H := serrin_young_absorb hν hK (Real.sqrt_nonneg U) hX hY
  have he : (Real.sqrt U)^4 = U^2 := by
    calc
      _ = ((Real.sqrt U)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hU]
  rw [he] at H
  exact hN.trans H

/-- Direct O5 comparison handoff from the physical cross balance.
Both gradient-energy inequalities are obtained from the existing
graph and LH witness. The remaining analytic assumptions are the
physical gradient calibration, integrability of the indicated
cross terms, the cross balance and the spatial trilinear bound. -/
theorem GGH_PHYSICAL_PREFIX_COMPARE_OF_CROSS_BALANCE
    {S J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (datum : S → Field M) (mid G : Field M → ℝ≥0∞)
    (hm : Measurable mid)
    {ν K : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hu : (a,u) ∈ finitePrefixGraph M mid ν n (physicalPrefixGraph M datum ν n G))
    (gu gv : ℝ → J) (N : ℝ → ℝ)
    (hiu : IntegrableOn (fun r => ‖gu r‖^2) (Icc 0 (horizon n)))
    (hiv : IntegrableOn (fun r => ‖gv r‖^2) (Icc 0 (horizon n)))
    (hic : IntegrableOn (fun r => ⟪gu r,gv r⟫_ℝ) (Icc 0 (horizon n)))
    (hin : IntegrableOn N (Icc 0 (horizon n)))
    (hgu : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      G (extendPath M u r) = ENNReal.ofReal (‖gu r‖^2))
    (hgv : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      ‖gv r‖^2 = dissip M p.2.grad r)
    (hcross : ∀ t ∈ Icc 0 (horizon n),
      ⟪extendPath M u t,p.1 t⟫_ℝ-⟪extendPath M u 0,p.1 0⟫_ℝ =
      -2*ν*(∫ r in (0:ℝ)..t,⟪gu r,gv r⟫_ℝ)-∫ r in (0:ℝ)..t,N r)
    (hspatial : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      2*N r ≤ 2*K*Real.sqrt ((mid (extendPath M u r)).toReal)*
        ‖gu r-gv r‖*Real.sqrt (‖extendPath M u r-p.1 r‖*‖gu r-gv r‖)) :
    ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t := by
  let C := 2*K^4
  let b := serrinCoefficient M mid C ν u
  let e := comparisonEnergy M p u
  let D := fun r : ℝ => ‖gu r-gv r‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he0 : ∀ r : ℝ, 0 ≤ e r := by
    intro r
    unfold e comparisonEnergy
    positivity
  have hb := serrinCoefficient_integrable M mid hm C ν u hu.2
  have heBound := comparisonEnergy_bounded_of_graph M datum G hν p u hu.1
  have hbe : IntegrableOn (fun r => b r*e r) (Icc 0 (horizon n)) := by
    apply hb.mul_bdd (comparisonEnergy_measurable M p u).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [e,Real.norm_eq_abs,abs_of_nonneg (he0 r)] using heBound r hr
  have hD : IntegrableOn D (Icc 0 (horizon n)) := by
    have H := (hiu.sub (hic.const_mul 2)).add hiv
    refine H.congr_fun ?_ measurableSet_Icc
    intro r _
    simp [D,norm_sub_sq_real]
  apply GGH_PHYSICAL_PREFIX_COMPARE_OF_CROSS_TEST M datum mid G hm hν hC p u hu
  intro t ht
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 (horizon n) := Icc_subset_Icc le_rfl ht.2
  have int {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 (horizon n))) :
      IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hf.mono_set hsub)
  have hvEnergy : ‖p.1 t‖^2+2*ν*(∫ r in (0:ℝ)..t,‖gv r‖^2) ≤ ‖p.1 0‖^2 := by
    rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
    rw [integral_congr_ae (hgv.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))),
      p.2.initial]
    exact p.2.energy t ht.1
  have hrel := relativeEnergy_of_crossIdentity (extendPath M u) p.1 gu gv N ν ht.1
    (int hiu) (int hiv) (int hic) (int hin)
    (graph_gradient_energy M datum G hν u hu.1 gu hiu hgu t ht)
    hvEnergy (hcross t ht)
  have hzero : (0:ℝ) ∈ Icc 0 (horizon n) := ⟨le_rfl,cross_horizon_nonneg n⟩
  have hread (r : ℝ) (hr : r ∈ Icc 0 (horizon n)) :
      e r = ‖extendPath M u r-p.1 r‖^2 := by
    rw [e,comparisonEnergy_on_window M p u r hr,norm_sub_rev]
  have hz : e 0 = 0 := by
    rw [hread 0 hzero,show extendPath M u 0 = datum a from hu.1.1.1,p.2.initial,sub_self,norm_zero]
    norm_num
  have hpoint : ∀ᵐ r ∂volume.restrict (Icc 0 t),2*N r ≤ ν*D r+b r*e r := by
    filter_upwards [hspatial.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem measurableSet_Icc] with r hr hrt
    have H := serrin_absorb_of_midpoint hν hK ENNReal.toReal_nonneg
      (norm_nonneg (gu r-gv r)) (norm_nonneg (extendPath M u r-p.1 r)) hr
    rw [hread r (hsub hrt)]
    unfold D b serrinCoefficient C
    rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
    convert H using 1 <;> ring
  have H := relativeEnergy_absorb ht.1 hν.le (int hD) (int hin) (int hbe)
    (Eventually.of_forall fun r => sq_nonneg ‖gu r-gv r‖) hpoint
    (show e t+2*ν*(∫ r in (0:ℝ)..t,D r) ≤ e 0+2*(∫ r in (0:ℝ)..t,N r) by
      rw [hread t ht,hread 0 hzero]
      exact hrel)
  simpa only [hz,zero_add] using H

end NativeHandoff

#check @GGH_PHYSICAL_PREFIX_COMPARE_OF_CROSS_BALANCE
#check @integral_product_primitive
#check @finite_test_cross_identity
#check @finite_test_cross_limit
#check @advective_cross_cancellation
#check @relativeEnergy_of_crossIdentity
#check @relativeEnergy_absorb

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
