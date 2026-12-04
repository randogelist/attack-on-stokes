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
    simp_rw [norm_sub_sq_real]
    rw [intervalIntegral.integral_sub (hiu.add hiv) (hic.const_mul 2),
      intervalIntegral.integral_add hiu hiv,intervalIntegral.integral_const_mul]
  rw [norm_sub_sq_real,norm_sub_sq_real,hd]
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

#check @integral_product_primitive
#check @finite_test_cross_identity
#check @finite_test_cross_limit
#check @advective_cross_cancellation
#check @relativeEnergy_of_crossIdentity
#check @relativeEnergy_absorb

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
