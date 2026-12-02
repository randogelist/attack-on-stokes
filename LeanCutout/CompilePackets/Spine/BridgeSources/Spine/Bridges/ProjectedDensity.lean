import Spine.Bridges.FourierProjection
import Spine.Bridges.AnnularDensity
import Spine.Bridges.StokesTensor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace AttackOnStokes.Bridges.EuclideanDensity
open MeasureTheory Set Filter FourierTrace FourierProjection
open scoped ENNReal Interval Topology InnerProductSpace ContDiff ComplexConjugate
noncomputable section
variable {d : ℕ}

private abbrev M (d : ℕ) := euclidean d
private theorem coord_meas (i : Fin d) : Measurable fun ξ => (M d).coord ξ i := (PiLp.continuous_apply 2 _ i).measurable
private abbrev rho (d : ℕ) := Measure.measurePreserving_neg (volume : Measure (Euclidean d))
private abbrev P (d : ℕ) := both (M d) coord_meas (rho d)

private def realPart (g : Euclidean d → Velocity d) (ξ : Euclidean d) := (2:ℝ)⁻¹ • (g ξ+conjugate d (g (-ξ)))
private def project (g : Euclidean d → Velocity d) (ξ : Euclidean d) := point (M d) ξ (realPart g ξ)

private theorem rep {f : Field (M d)} {g : Euclidean d → Velocity d} (he : (fun ξ => f ξ) =ᵐ[volume] g) :
    (fun ξ => P d f ξ) =ᵐ[volume] project g := by
  let R := reflection (M d) (rho d)
  let v := symmetrize (M d) (rho d) f
  filter_upwards [projected_ae (M d) coord_meas v,Lp.coeFn_smul ((2:ℝ)⁻¹) (f+R f),Lp.coeFn_add f (R f),
    reflection_ae (M d) (rho d) f,he,(rho d).quasiMeasurePreserving.ae he] with ξ hp hv ha hr hgr hgn
  rw [show P d f ξ = point (M d) ξ (v ξ) from hp]
  change point (M d) ξ (((2:ℝ)⁻¹ • (f+R f)) ξ) = _
  rw [hv]; change point (M d) ξ ((2:ℝ)⁻¹ • (f+R f) ξ) = _
  rw [ha]; change point (M d) ξ ((2:ℝ)⁻¹ • (f ξ+R f ξ)) = _
  rw [show R f ξ = conjugate d (f (-ξ)) from hr,hgr,show f (-ξ)=g (-ξ) from hgn]; rfl

private theorem dir_cd : ContDiff ℝ ∞ (direction (M d)) := by
  change ContDiff ℝ ∞ (fun ξ : Euclidean d => WithLp.toLp 2 (fun i : Fin d => (ξ i : ℂ)))
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.contDiff.comp
  apply contDiff_pi.mpr; intro i; exact Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin d => ℝ) i).contDiff

private theorem part_cd {g : Euclidean d → Velocity d} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (realPart g) := by
  exact ((hg.add ((conjugate d).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hg.comp contDiff_neg))).const_smul _)

private theorem direction_ne {ξ : Euclidean d} (h : ξ ≠ 0) : direction (M d) ξ ≠ 0 := by
  intro hz; apply h; ext i
  have hh := congrArg (fun z : Velocity d => (z i).re) hz
  simpa [direction,M,euclidean] using hh

private theorem cd_away {g : Euclidean d → Velocity d} (hg : ContDiff ℝ ∞ g) {ξ : Euclidean d} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (project g) ξ := by
  have hp := part_cd hg
  have hD := dir_cd (d:=d)
  have hn : ((‖direction (M d) ξ‖^2:ℝ):ℂ) ≠ 0 := by simpa using direction_ne hξ
  have form : project g = fun x => realPart g x - (⟪direction (M d) x,realPart g x⟫_ℂ / ((‖direction (M d) x‖^2 : ℝ):ℂ)) • direction (M d) x :=
    funext fun _ => point_formula _ _ _
  rw [form]
  apply hp.contDiffAt.sub
  have num := (hD.contDiffAt (x:=ξ)).inner ℂ hp.contDiffAt
  have den := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ ((contDiff_norm_sq ℂ).comp hD).contDiffAt
  have h := (num.mul (den.inv hn)).smul hD.contDiffAt
  convert h using 1
  ext x i
  simp [Function.comp_def,div_eq_mul_inv]

private theorem projected_annular {g : Euclidean d → Velocity d} (hg : annular g) : annular (project g) := by
  obtain ⟨smooth,hcompact,η,hη,hvan⟩ := hg
  have vanish (ξ : Euclidean d) (hξ : ξ ∈ Metric.ball 0 η) : project g ξ = 0 := by
    have hh : -ξ ∈ Metric.ball 0 η := by simpa [Metric.mem_ball,dist_zero_right] using hξ
    simp [project,realPart,hvan ξ hξ,hvan _ hh]
  refine ⟨?_,?_,η,hη,vanish⟩
  · apply contDiff_iff_contDiffAt.mpr; intro ξ
    by_cases h : ξ=0
    · subst ξ; apply (contDiffAt_const (c:=(0:Velocity d))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0:Euclidean d) hη] with r hr; exact vanish r hr
    · exact cd_away smooth h
  · have c := hcompact; change IsCompact (tsupport g) at c
    let K := tsupport g ∪ ((fun ξ : Euclidean d => -ξ) '' tsupport g)
    have hK : IsCompact K := c.union (c.image continuous_neg)
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro ξ hξ; by_contra hk
    have h1 : ξ ∉ tsupport g := fun h => hk (Or.inl h)
    have h2 : -ξ ∉ tsupport g := fun h => hk (Or.inr ⟨-ξ,h,neg_neg ξ⟩)
    have hz (x : Euclidean d) (hx : x ∉ tsupport g) : g x = 0 := by
      by_contra h; exact hx (subset_closure h)
    exact hξ (by simp [project,realPart,hz _ h1,hz _ h2])

def solenoidalCore : Set (solenoidal (M d)) := {x | ∃ g : Euclidean d → Velocity d, (fun ξ => x.1 ξ) =ᵐ[volume] g ∧ annular g}

/-- Smooth, compactly supported, annular Hermitian solenoidal fields are
dense on the actual Euclidean Lebesgue-frequency Hilbert space. -/
theorem solenoidal_dense (hd : 0 < d) : Dense (solenoidalCore (d:=d)) := by
  intro x
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (dense hd x.1)
  have hP (f : Field (M d)) : admissible (M d) (P d f) := (euclidean_projection f).1
  let z (n : ℕ) : solenoidal (M d) := ⟨P d (u n),hP (u n)⟩
  have hlim : Tendsto z atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have H := (P d).continuous.continuousAt.tendsto.comp lim
    rw [show P d x.1=x.1 from (euclidean_projection _).2 x.2] at H
    exact H
  apply mem_closure_of_tendsto hlim; apply Eventually.of_forall; intro n
  obtain ⟨g,he,hg⟩ := hu n
  exact ⟨project g,rep he,projected_annular hg⟩

def physicalCore (r : ℝ) : Set (solenoidal (M d)) :=
  {x | ∃ g : Euclidean d → Velocity d, coefficients (M d) r x =ᵐ[volume] g ∧ annular g}

theorem core_physical (r : ℝ) : solenoidalCore (d:=d) ⊆ physicalCore r := by
  rintro x ⟨g,he,hg,hs,η,hη,hvan⟩
  let w (ξ : Euclidean d) := (M d).m ξ^(-r/2)
  have smooth : ContDiff ℝ ∞ w := by
    have hm : ContDiff ℝ ∞ (M d).m := by
      change ContDiff ℝ ∞ (fun ξ : Euclidean d => 1+4*Real.pi^2*‖ξ‖^2)
      exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
    exact hm.rpow_const_of_ne fun ξ => (zero_lt_one.trans_le ((M d).one_le ξ)).ne'
  refine ⟨fun ξ => w ξ • g ξ,?_,smooth.smul hg,hs.smul_left (f:=w),η,hη,?_⟩
  · filter_upwards [he] with ξ h
    change w ξ • x.1 ξ = w ξ • g ξ; rw [h]
  · intro ξ h; change w ξ • g ξ = 0; rw [hvan ξ h,smul_zero]

/-- At every real order the raw physical coefficients can be chosen smooth
with compact support separated from zero. -/
theorem physical_dense (hd : 0 < d) (r : ℝ) : Dense (physicalCore (d:=d) r) :=
  (solenoidal_dense hd).mono (core_physical r)

theorem forcing_dense (hd : 0 < d) (T r : ℝ) :
    Dense ((StokesTensor.span T (physicalCore (d:=d) r)) : Set (StokesTensor.F (solenoidal (M d)) T)) :=
  StokesTensor.dense T _ (physical_dense hd r)

#print axioms physical_dense
#print axioms forcing_dense
#print axioms solenoidal_dense
end
end AttackOnStokes.Bridges.EuclideanDensity
