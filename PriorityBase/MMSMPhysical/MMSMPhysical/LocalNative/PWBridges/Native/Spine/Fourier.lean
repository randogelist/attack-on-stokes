import MMSMPhysical.LocalNative.PWBridges.Spine.Prefix
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularEval
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Recovery

/-!
The inverse Fourier decoder acts on the full real carrier. On the smooth
core its coordinates have ordinary integral representatives. Bounded
frequency cutoffs then extend the transform identity to the whole carrier.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology FourierTransform Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic
variable {d : ℕ}

namespace FourierDecoder
open AttackOnStokes.Bridges.EuclideanSobolev

/-- This multiplier is bounded even when the spatial dimension is odd. -/
def symbol (d : ℕ) : (angular d).Symbol where
  g k := (Real.sqrt ((angular d).bessel k ^ d))⁻¹
  mem := by
    have hm : Measurable (angular d).bessel := by
      have h := (angular d).meas
      unfold Chart.bessel
      fun_prop
    have hc : Measurable (fun k => (Real.sqrt ((angular d).bessel k ^ d))⁻¹) :=
      by fun_prop
    apply memLp_top_of_bound hc.aestronglyMeasurable 1
    filter_upwards with k
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply inv_le_one_of_one_le₀
    have hp : 1 ≤ (angular d).bessel k ^ d := one_le_pow₀ ((angular d).one_le_bessel k)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp
  even k := by simp only [Chart.bessel, (angular d).even]

def attenuate (d : ℕ) : (angular d).X →L[ℝ] (angular d).X :=
  (angular d).act (symbol d)

theorem attenuate_ae (x : (angular d).X) :
    (attenuate d x).val =ᵐ[(angular d).μ] coefficients (angular d) x :=
  (angular d).act_ae (symbol d) x

def entry (i : Fin d) : (angular d).X →L[ℝ] Scalar d :=
  (((Lp.fourierTransformₗᵢ (Space d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    ((PW.AngularEvaluation.coord i).comp (attenuate d))

theorem entry_ae {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) (i : Fin d) :
    (entry i x : Space d → ℂ) =ᵐ[volume] 𝓕⁻ (PW.Cycles.raw x i) := by
  let b : Spectrum d := ⟨PW.Cycles.field x, PW.Cycles.orders hx⟩
  have h : PW.AngularEvaluation.coord i (attenuate d x) = b.val i := by
    apply Lp.ext
    filter_upwards [PW.AngularEvaluation.coord_ae i (attenuate d x),
      (PW.Cycles.toAngular d).quasiMeasurePreserving.ae (attenuate_ae x),
      PW.Cycles.field_ae x] with k hc hw hf
    change (attenuate d x).val ((2 * π) • k) = coefficients (angular d) x ((2 * π) • k) at hw
    change PW.AngularEvaluation.coord i (attenuate d x) k = PW.Cycles.field x i k
    rw [hc, hw, hf i] <;> rfl
  have hi := inverse_integral_ae b i
  have he : (b.val i : Space d → ℂ) =ᵐ[volume] PW.Cycles.raw x i :=
    (PW.Cycles.raw_mem x i).coeFn_toLp
  rw [show 𝓕⁻ (b.val i : Space d → ℂ) = 𝓕⁻ (PW.Cycles.raw x i) from
    funext (Real.fourierInv_congr_ae he)] at hi
  have eq : entry i x = inverseField b.val i :=
    congrArg (Lp.fourierTransformₗᵢ (Space d) ℂ).symm h
  rw [eq]
  exact hi

def slot (i : Fin d) : ℂ →L[ℝ] Space d :=
  Complex.reCLM.smulRight (Euclidean.basis i)

def velocity (d : ℕ) : (angular d).X →L[ℝ] PhysicalL2 d :=
  ∑ i : Fin d, ((slot i).compLpL 2 volume).comp (entry i)

theorem velocity_ae {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) :
    velocity d x =ᵐ[volume] wholeVelocity x := by
  let c (i : Fin d) := (slot i).compLpL 2 volume (entry i x)
  have hc : ∀ᵐ y ∂volume, ∀ i, c i y = slot i (entry i x y) :=
    ae_all_iff.mpr fun i => (slot i).coeFn_compLpL _
  have he : ∀ᵐ y ∂volume, ∀ i, entry i x y = 𝓕⁻ (PW.Cycles.raw x i) y :=
    ae_all_iff.mpr fun i => entry_ae hx i
  have hsum : velocity d x = ∑ i, c i := by
    rw [velocity, ContinuousLinearMap.sum_apply] <;> rfl
  filter_upwards [Lp.coeFn_finsetSum Finset.univ c, hc, he] with y hy hs hf
  rw [hsum, hy, Finset.sum_apply]
  apply PiLp.ext
  intro i
  change (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) (∑ j, c j y) =
    (𝓕⁻ (PW.Cycles.raw x i) y).re
  rw [map_sum]
  have h (j : Fin d) : (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) (c j y) =
      if i = j then (𝓕⁻ (PW.Cycles.raw x j) y).re else 0 := by
    rw [hs j, hf j]
    change ((𝓕⁻ (PW.Cycles.raw x j) y).re • Euclidean.basis j) i = _
    by_cases hij : i = j <;> simp [Euclidean.basis, PiLp.single_apply, hij]
  simp_rw [h]
  simp

theorem transform_core (hd : 2 ≤ d) {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) :
    PW.Competitors.fullTransform d (velocity d x) = (attenuate d x).val := by
  obtain ⟨hv, _, _, _, hc⟩ := PW.wholeTransform d hd x hx
  apply Lp.ext
  exact ((PW.Competitors.fullTransform_ae hv (w := velocity d x) (velocity_ae hx)).trans
    (AngularMoment.recover hd x hv hc)).trans (attenuate_ae x).symm

theorem cutoff_core (n : ℕ) (x : (angular d).X) :
    Band.E (angular d) n x ∈ (angular d).smoothCore := by
  intro m
  induction m with
  | zero =>
    refine ⟨Band.E (angular d) n x, ?_⟩
    filter_upwards with k
    simp [Chart.higherRaw]
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨Band.B (angular d) n y, ?_⟩
    filter_upwards [Band.b_ae (angular d) n y, hy, Band.e_ae (angular d) n x] with k hb hh he
    rw [hb, hh, Chart.higherRaw, Chart.higherRaw, he]
    by_cases hk : (angular d).bessel k ≤ n <;>
      simp [Band.cut, Band.weight, hk, pow_succ', smul_smul]

theorem transform_velocity (hd : 2 ≤ d) (x : (angular d).X) :
    PW.Competitors.fullTransform d (velocity d x) = (attenuate d x).val := by
  let F := (PW.Competitors.fullTransform d).comp (velocity d)
  let G := (angular d).carrier.subtypeL.comp (attenuate d)
  have hf : Tendsto (fun n => F (Band.E (angular d) n x)) atTop (𝓝 (F x)) :=
    (F.continuous.tendsto x).comp (Band.strong (angular d) x)
  have hg : Tendsto (fun n => G (Band.E (angular d) n x)) atTop (𝓝 (G x)) :=
    (G.continuous.tendsto x).comp (Band.strong (angular d) x)
  change F x = G x
  apply tendsto_nhds_unique hf
  exact hg.congr fun n => (transform_core hd (cutoff_core n x)).symm

/-- The projection acts on arbitrary physical inputs, and fixes the
transformed image of the decoder. -/
def pull (d : ℕ) : PhysicalL2 d →L[ℝ] (angular d).X :=
  (attenuate d).comp ((angular d).carrier.orthogonalProjectionOnto.comp
    (PW.Competitors.fullTransform d))

def decoder (d : ℕ) (hd : 2 ≤ d) : Decoder d where
  V := velocity d
  pull := pull d
  gram := by
    intro x
    have eq : pull d (velocity d x) = attenuate d (attenuate d x) := by
      change attenuate d ((angular d).carrier.orthogonalProjectionOnto
        (PW.Competitors.fullTransform d (velocity d x))) = _
      rw [transform_velocity hd x]
      simp
    rw [eq]
    filter_upwards [attenuate_ae (attenuate d x), attenuate_ae x] with k h₁ h₂
    rw [h₁, coefficients, h₂, coefficients, smul_smul, ← pow_two, inv_pow,
      Real.sq_sqrt (pow_nonneg ((angular d).bessel_pos k).le _)]

end FourierDecoder

/-- Prefix recovery is for arbitrary Euclidean data, including time zero. -/
def fourier : FourierFamily where
  decoder := FourierDecoder.decoder
  agrees := fun _ _ _ hx => FourierDecoder.velocity_ae hx
  lift := by
    intro d hd ν H a u p sol R hR
    let z := fun t => (wholeModel d hd).high (u t)
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) :
        z t ∈ (angular d).smoothCore ∧ wholeVelocity (z t) = u t :=
      PW.Recovery.snapshot hd (hR.1.trans hR.2) sol (t := t) ⟨ht.1, ht.2.trans_lt hR.2⟩
    exact ⟨⟨z, fun t ht => (hz t ht).1, fun t ht => (hz t ht).2,
      PW.Competitors.prefix_order (ν := ν) (z := z) hd sol hR hz⟩⟩

end MMSMPhysical.LocalNative.PWBridges.Native
end
