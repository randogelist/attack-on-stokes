import PriorityIdentities.FouriermanEndpoint

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology InnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)

private theorem integral_in_subspace {D E : Type*} [MeasurableSpace D] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : Submodule ℝ E) (hc : IsClosed (S : Set E))
    (μ : Measure D) (f : D → E) (hf : ∀ x, f x ∈ S) : (∫ x, f x ∂μ) ∈ S := by
  let : CompleteSpace S := hc.completeSpace_coe
  let g : D → S := fun x => ⟨f x,hf x⟩
  let L : S →ₗᵢ[ℝ] E := S.subtypeₗᵢ
  have he := L.integral_comp_comm (μ := μ) g
  exact he ▸ (∫ x, g x ∂μ).property

private def solenoidalSpace {G : Type*} [MeasurableSpace G] (μ : Measure G) (wave : G → V) :
    Submodule ℝ (Lp V 1 μ) where
  carrier := {F | ∀ᵐ ξ ∂μ, F ξ ∈ (ℂ ∙ wave ξ)ᗮ}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero V 1 μ] with x hx
    change (0 : Lp V 1 μ) x ∈ (ℂ ∙ wave x)ᗮ
    rw [hx]
    exact Submodule.zero_mem _
  add_mem' {F G} hF hG := by
    filter_upwards [hF,hG,Lp.coeFn_add F G] with ξ hf hg he
    rw [he]
    exact Submodule.add_mem _ hf hg
  smul_mem' r F hF := by
    filter_upwards [hF,Lp.coeFn_smul r F] with ξ hf he
    rw [he]
    exact ((ℂ ∙ wave ξ)ᗮ.restrictScalars ℝ).smul_mem _ hf

private theorem solenoidal_closed {G : Type*} [MeasurableSpace G] (μ : Measure G) (wave : G → V) :
    IsClosed (solenoidalSpace μ wave : Set (Lp V 1 μ)) := by
  apply IsSeqClosed.isClosed
  intro F g hF hlim
  obtain ⟨n,_,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have mem (i : ℕ) : ∀ᵐ ξ ∂μ, F (n i) ξ ∈ (ℂ ∙ wave ξ)ᗮ := hF (n i)
  filter_upwards [ae_all_iff.mpr mem,hae] with ξ hξ hconv
  exact (Submodule.isClosed_orthogonal _).mem_of_tendsto hconv (Eventually.of_forall hξ)

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)

private theorem heat_mem_solenoidal (b : ℝ) (hb : 0 < b) (F H : Lp V 1 μ) :
    fouriermanHeatL1Bilinear μ wave hw b hb F H ∈ solenoidalSpace μ wave := by
  change ∀ᵐ ξ ∂μ, (fouriermanHeatL1Bilinear μ wave hw b hb F H) ξ ∈ (ℂ ∙ wave ξ)ᗮ
  filter_upwards [fourierman_heatL1Bilinear_ae μ wave hw b hb F H] with ξ he
  rw [he]
  let S := (ℂ ∙ wave ξ)ᗮ
  apply integral_in_subspace (S.restrictScalars ℝ) (Submodule.isClosed_orthogonal _) μ
  intro y
  apply (S.restrictScalars ℝ).smul_mem
  apply S.smul_mem
  exact S.starProjection_apply_mem _

set_option maxHeartbeats 1500000 in
/-- Leray projection forces the entire nonlinear Duhamel term into the
closed solenoidal subspace of frequency L¹. Solenoidal data therefore give
a solenoidal mild velocity at every positive time of its full lifespan. -/
theorem fourierman_mild_solenoidal {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V)
    (hf : ∀ᵐ ξ ∂μ, (ℂ ∙ wave ξ)ᗮ.starProjection (f ξ) = f ξ)
    (A U : FouriermanPath h (Lp V 1 μ))
    (hA : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U)
    (t : Ioc (0:ℝ) h) :
    ∀ᵐ ξ ∂μ, (ℂ ∙ wave ξ)ᗮ.starProjection (fouriermanUnweight U t.val ξ) = fouriermanUnweight U t.val ξ := by
  let S := solenoidalSpace μ wave
  have free : A t ∈ S := by
    change ∀ᵐ ξ ∂μ, A t ξ ∈ (ℂ ∙ wave ξ)ᗮ
    filter_upwards [hA t,hf] with ξ he hξ
    rw [he]
    let K := ((ℂ ∙ wave ξ)ᗮ).restrictScalars ℝ
    have hmem : f ξ ∈ (ℂ ∙ wave ξ)ᗮ := Submodule.starProjection_eq_self_iff.mp hξ
    exact K.smul_mem _ (K.smul_mem _ hmem)
  let J := fouriermanLaggedConvection μ wave hw hν t.val (fouriermanUnweight U) (fouriermanUnweight U)
  have hj (r : ℝ) : J r ∈ S := by
    dsimp only [J,fouriermanLaggedConvection]
    split
    · apply heat_mem_solenoidal
    · exact S.zero_mem
  have intJ : (∫ r in (0:ℝ)..t.val, J r) ∈ S := by
    rw [intervalIntegral.integral_of_le t.property.1.le]
    exact integral_in_subspace S (solenoidal_closed μ wave) _ J hj
  have hm : fouriermanUnweight U t.val ∈ S := by
    rw [(fourierman_mild_iff_elapsed μ wave hw hν hh A U).mp hfix t]
    apply S.sub_mem _ intJ
    simpa only [fouriermanUnweight,dif_pos t.property] using S.smul_mem (t.val^(-(1/4:ℝ))) free
  change ∀ᵐ ξ ∂μ, fouriermanUnweight U t.val ξ ∈ (ℂ ∙ wave ξ)ᗮ at hm
  filter_upwards [hm] with ξ hξ
  exact Submodule.starProjection_eq_self_iff.mpr hξ

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_mild_solenoidal
