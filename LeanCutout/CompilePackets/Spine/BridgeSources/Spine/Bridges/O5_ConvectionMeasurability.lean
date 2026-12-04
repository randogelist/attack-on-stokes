import Spine.Bridges.O5_PhysicalSerrin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # O5 measurable physical convection rate

Truncate scalar velocity components by globally Lipschitz clipping.
The product of two clipped L² fields is a continuous L²-valued
function, constructed by polarization of a Lipschitz clipped square.
Pair with the actual L² gradient. These bounded approximants give
measurable scalar time rates without selecting jointly pointwise
representatives of arbitrary L² classes.

At times with an integrable physical triple product, dominated
convergence identifies the limit with the original scalar integral.
The real-valued AE limit lemma below uses the positive and negative
parts in ENNReal. This module is a source candidate; native verification
of it and its imported O5 chain remains outstanding.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators

noncomputable section

def scalarClip (R x : ℝ) : ℝ := max (-R) (min x R)

theorem scalarClip_lipschitz (R : ℝ) : LipschitzWith 1 (scalarClip R) := by
  exact ((LipschitzWith.id.min_const R).const_max (-R))

theorem scalarClip_zero {R : ℝ} (hR : 0 ≤ R) : scalarClip R 0 = 0 := by
  simp [scalarClip,min_eq_left hR,max_eq_right (neg_nonpos.mpr hR)]

theorem scalarClip_eq {R x : ℝ} (hl : -R ≤ x) (hr : x ≤ R) :
    scalarClip R x = x := by simp [scalarClip,min_eq_left hr,max_eq_right hl]

theorem scalarClip_abs_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |scalarClip R x| ≤ R ∧ |scalarClip R x| ≤ |x| := by
  by_cases hu : x ≤ R
  · by_cases hl : -R ≤ x
    · rw [scalarClip_eq hl hu]
      exact ⟨abs_le.mpr ⟨hl,hu⟩,le_rfl⟩
    · have h : x < -R := lt_of_not_ge hl
      rw [scalarClip,min_eq_left hu,max_eq_left h.le,abs_neg,abs_of_nonneg hR]
      exact ⟨le_rfl,by rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith⟩
  · have h : R < x := lt_of_not_ge hu
    rw [scalarClip,min_eq_right h.le,max_eq_right (by linarith : -R ≤ R),
      abs_of_nonneg hR,abs_of_nonneg (hR.trans h.le)]
    exact ⟨le_rfl,h.le⟩

theorem scalarClip_eventually_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop,scalarClip ((n:ℝ)+1) x = x := by
  obtain ⟨N,hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h : |x| ≤ (n:ℝ)+1 := by linarith
  exact scalarClip_eq (abs_le.mp h).1 (abs_le.mp h).2

def scalarClipSquare (R x : ℝ) : ℝ := (scalarClip R x)^2

theorem scalarClipSquare_lipschitz {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (⟨2*R,by positivity⟩ : ℝ≥0) (scalarClipSquare R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h := (lipschitzWith_iff_dist_le_mul.mp (scalarClip_lipschitz R)) x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  change |scalarClipSquare R x-scalarClipSquare R y| ≤ 2*R*|x-y|
  unfold scalarClipSquare
  rw [show (scalarClip R x)^2-(scalarClip R y)^2 =
    (scalarClip R x-scalarClip R y)*(scalarClip R x+scalarClip R y) by ring,abs_mul]
  have hs : |scalarClip R x+scalarClip R y| ≤ 2*R :=
    (abs_add_le _ _).trans (by linarith [(scalarClip_abs_le hR x).1,
      (scalarClip_abs_le hR y).1])
  exact (mul_le_mul h hs (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)

section ScalarLp

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

abbrev ScalarEnergy := Lp ℝ 2 μ

def clipEnergy (R : ℝ) (hR : 0 ≤ R) : ScalarEnergy μ → ScalarEnergy μ :=
  (scalarClip_lipschitz R).compLp (scalarClip_zero hR)

def squareClipEnergy (R : ℝ) (hR : 0 ≤ R) : ScalarEnergy μ → ScalarEnergy μ :=
  (scalarClipSquare_lipschitz hR).compLp (by simp [scalarClipSquare,scalarClip_zero hR])

theorem clipEnergy_ae (R : ℝ) (hR : 0 ≤ R) (f : ScalarEnergy μ) :
    ∀ᵐ x ∂μ,clipEnergy μ R hR f x = scalarClip R (f x) :=
  (scalarClip_lipschitz R).coeFn_compLp _ f

theorem squareClipEnergy_ae (R : ℝ) (hR : 0 ≤ R) (f : ScalarEnergy μ) :
    ∀ᵐ x ∂μ,squareClipEnergy μ R hR f x = scalarClipSquare R (f x) :=
  (scalarClipSquare_lipschitz hR).coeFn_compLp _ f

theorem clipEnergy_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (clipEnergy μ R hR) :=
  (scalarClip_lipschitz R).continuous_compLp _

theorem squareClipEnergy_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (squareClipEnergy μ R hR) :=
  (scalarClipSquare_lipschitz hR).continuous_compLp _

/-- Polarize the square on the range [-2R,2R]. The product is an
actual L² element even on an infinite-volume domain. -/
def clippedProductEnergy (R : ℝ) (hR : 0 ≤ R)
    (f h : ScalarEnergy μ) : ScalarEnergy μ :=
  (1/4:ℝ) • (squareClipEnergy μ (2*R) (by positivity)
    (clipEnergy μ R hR f+clipEnergy μ R hR h) -
    squareClipEnergy μ (2*R) (by positivity)
    (clipEnergy μ R hR f-clipEnergy μ R hR h))

theorem clippedProductEnergy_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (fun z : ScalarEnergy μ × ScalarEnergy μ =>
      clippedProductEnergy μ R hR z.1 z.2) := by
  have h₁ := (clipEnergy_continuous μ R hR).comp
    (continuous_fst : Continuous (Prod.fst : ScalarEnergy μ × ScalarEnergy μ → ScalarEnergy μ))
  have h₂ := (clipEnergy_continuous μ R hR).comp
    (continuous_snd : Continuous (Prod.snd : ScalarEnergy μ × ScalarEnergy μ → ScalarEnergy μ))
  unfold clippedProductEnergy
  exact continuous_const.smul
    (((squareClipEnergy_continuous μ (2*R) (by positivity)).comp (h₁.add h₂)).sub
      ((squareClipEnergy_continuous μ (2*R) (by positivity)).comp (h₁.sub h₂)))

theorem clippedProductEnergy_ae (R : ℝ) (hR : 0 ≤ R)
    (f h : ScalarEnergy μ) :
    ∀ᵐ x ∂μ,clippedProductEnergy μ R hR f h x =
      scalarClip R (f x)*scalarClip R (h x) := by
  let a := clipEnergy μ R hR f
  let b := clipEnergy μ R hR h
  let A := squareClipEnergy μ (2*R) (by positivity) (a+b)
  let B := squareClipEnergy μ (2*R) (by positivity) (a-b)
  filter_upwards [clipEnergy_ae μ R hR f,clipEnergy_ae μ R hR h,
    Lp.coeFn_add a b,Lp.coeFn_sub a b,
    squareClipEnergy_ae μ (2*R) (by positivity) (a+b),
    squareClipEnergy_ae μ (2*R) (by positivity) (a-b),
    Lp.coeFn_sub A B,Lp.coeFn_smul (1/4:ℝ) (A-B)]
    with x ha hb hsum hdiff hA hB hAB hscale
  change ((1/4:ℝ) • (A-B)) x = _
  rw [hscale,Pi.smul_apply,smul_eq_mul,hAB,Pi.sub_apply,hA,hB,hsum,hdiff,
    Pi.add_apply,Pi.sub_apply,show a x = _ from ha,show b x = _ from hb]
  let a₀ := scalarClip R (f x)
  let b₀ := scalarClip R (h x)
  have h₁ : |a₀+b₀| ≤ 2*R := (abs_add_le _ _).trans
    (by linarith [(scalarClip_abs_le hR (f x)).1,(scalarClip_abs_le hR (h x)).1])
  have h₂ : |a₀-b₀| ≤ 2*R := by
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith [(scalarClip_abs_le hR (f x)).1,(scalarClip_abs_le hR (h x)).1]
  change (1/4:ℝ)*(scalarClipSquare (2*R) (a₀+b₀)-
    scalarClipSquare (2*R) (a₀-b₀)) = a₀*b₀
  unfold scalarClipSquare
  rw [scalarClip_eq (abs_le.mp h₁).1 (abs_le.mp h₁).2,
    scalarClip_eq (abs_le.mp h₂).1 (abs_le.mp h₂).2]
  ring

def clippedScalarTriple (n : ℕ) (f h k : ScalarEnergy μ) : ℝ :=
  ⟪clippedProductEnergy μ ((n:ℝ)+1) (by positivity) f h,k⟫_ℝ

theorem clippedScalarTriple_continuous (n : ℕ) :
    Continuous (fun z : (ScalarEnergy μ × ScalarEnergy μ) × ScalarEnergy μ =>
      clippedScalarTriple μ n z.1.1 z.1.2 z.2) :=
  ((clippedProductEnergy_continuous μ ((n:ℝ)+1) (by positivity)).comp
    continuous_fst).inner continuous_snd

theorem clippedScalarTriple_eq_integral (n : ℕ) (f h k : ScalarEnergy μ) :
    clippedScalarTriple μ n f h k =
      ∫ x,scalarClip ((n:ℝ)+1) (f x)*scalarClip ((n:ℝ)+1) (h x)*k x ∂μ := by
  unfold clippedScalarTriple
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [clippedProductEnergy_ae μ ((n:ℝ)+1) (by positivity) f h]
    with x hx
  simp only [Real.inner_apply,hx]
  ring

/-- At every time with an integrable untruncated majorant, the
continuous clipped pairing converges to the physical integral. -/
theorem clippedScalarTriple_tendsto (f h k : ScalarEnergy μ)
    (hint : Integrable (fun x => |f x|*|h x|*|k x|) μ) :
    Tendsto (fun n => clippedScalarTriple μ n f h k) atTop
      (𝓝 (∫ x,f x*h x*k x ∂μ)) := by
  simp_rw [clippedScalarTriple_eq_integral]
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|*|h x|*|k x|)
  · intro n
    exact (((scalarClip_lipschitz ((n:ℝ)+1)).continuous.comp_aestronglyMeasurable
      f.aestronglyMeasurable).mul
      ((scalarClip_lipschitz ((n:ℝ)+1)).continuous.comp_aestronglyMeasurable
        h.aestronglyMeasurable)).mul k.aestronglyMeasurable
  · exact hint
  · intro n
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (scalarClip_abs_le (by positivity) (f x)).2
          (scalarClip_abs_le (by positivity) (h x)).2 (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)
  · exact Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' (by
        filter_upwards [scalarClip_eventually_eq (f x),scalarClip_eventually_eq (h x)]
          with n hn hm
        rw [hn,hm])

/-- Real AE limits via the nonnegative extended-valued limit
theorem. The finite positive and negative parts recover the
original real number, without assigning a value to a divergent limit. -/
theorem realRate_aemeasurable_of_tendsto {I : Type*} [MeasurableSpace I]
    (τ : Measure I) (F : ℕ → I → ℝ) (N : I → ℝ)
    (hF : ∀ n,AEMeasurable (F n) τ)
    (hN : ∀ᵐ t ∂τ,Tendsto (fun n => F n t) atTop (𝓝 (N t))) :
    AEMeasurable N τ := by
  have hp : AEMeasurable (fun t => ENNReal.ofReal (N t)) τ :=
    ENNReal.aemeasurable_of_tendsto (fun n => (hF n).ennreal_ofReal)
      (hN.mono fun t ht => (ENNReal.continuous_ofReal.tendsto (N t)).comp ht)
  have hm : AEMeasurable (fun t => ENNReal.ofReal (-N t)) τ :=
    ENNReal.aemeasurable_of_tendsto (fun n => (hF n).neg.ennreal_ofReal)
      (hN.mono fun t ht => (ENNReal.continuous_ofReal.tendsto (-N t)).comp ht.neg)
  have H := hp.ennreal_toReal.sub hm.ennreal_toReal
  have he : (fun t => (ENNReal.ofReal (N t)).toReal -
      (ENNReal.ofReal (-N t)).toReal) = N := by
    funext t
    by_cases h : 0 ≤ N t
    · rw [ENNReal.toReal_ofReal h,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),
        ENNReal.toReal_zero,sub_zero]
    · have h' : N t ≤ 0 := le_of_not_ge h
      rw [ENNReal.ofReal_eq_zero.mpr h',ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr h'),zero_sub,neg_neg]
  exact he ▸ H

/-- Measurable time rate from the actual scalar L² classes. No
pointwise joint evaluation map on L² is required. -/
theorem physicalScalarTriple_aemeasurable {I : Type*} [MeasurableSpace I]
    (τ : Measure I)
    [MeasurableSpace (ScalarEnergy μ)] [BorelSpace (ScalarEnergy μ)]
    [SecondCountableTopology (ScalarEnergy μ)]
    (f h k : I → ScalarEnergy μ)
    (hf : AEMeasurable f τ) (hh : AEMeasurable h τ) (hk : AEMeasurable k τ)
    (hint : ∀ᵐ t ∂τ,Integrable (fun x => |f t x|*|h t x|*|k t x|) μ) :
    AEMeasurable (fun t => ∫ x,f t x*h t x*k t x ∂μ) τ := by
  refine realRate_aemeasurable_of_tendsto τ
    (fun n t => clippedScalarTriple μ n (f t) (h t) (k t)) _ ?_ ?_
  · intro n
    exact (clippedScalarTriple_continuous μ n).measurable.comp_aemeasurable
      ((hf.prodMk hh).prodMk hk)
  · exact hint.mono fun t ht => clippedScalarTriple_tendsto μ _ _ _ ht

end ScalarLp

#check @clippedProductEnergy_continuous
#check @clippedScalarTriple_tendsto
#check @physicalScalarTriple_aemeasurable

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
