import NOWHERE_DENSE_SPECTRAL_SET.EuclideanPlancherel
import NOWHERE_DENSE_SPECTRAL_SET.FourierEnergyLimit
import Mathlib.Tactic.FieldSimp

/-! Full A01-A02 attachment: actual Lebesgue GL_kernel energies,
from the Euclidean scalar Plancherel donor and exact coordinate transport.
No free Plancherel premise in the final measure-change theorem. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter Real VectorFourier
open scoped ENNReal Topology FourierTransform

theorem NDS_GL_kernel_plancherel {d : ℕ} (A : Set (X d))
    (hm : MeasurableSet A) (hf : volume A ≠ ⊤)
    (hp : 0 < volume A) :
    Measurable (GL_kernel A) ∧ Integrable (GL_kernel A) volume ∧
      (∫ x, GL_kernel A x) = (volume.real A)⁻¹ := by
  let e := GL_euclideanEquiv d
  let S := e.symm ⁻¹' A
  have he := NDS_GL_euclidean_volume_preserving d
  have hes : MeasurePreserving e.symm volume volume := he.symm
  have hms : MeasurableSet S := hm.preimage e.symm.measurable
  have hvol : volume S = volume A := by
    change volume (e.symm ⁻¹' A) = volume A
    rw [← hes.map_eq,Measure.map_apply e.symm.measurable hm]
  have hfs : volume S ≠ ⊤ := by rw [hvol]; exact hf
  let w : Y d → ℂ := S.indicator (fun _ => 1)
  have hw : Integrable w volume :=
    (integrable_indicator_iff hms).mpr (integrableOn_const hfs)
  obtain ⟨hi,hE⟩ := NDS_GL_euclidean_indicator_energy S hms hfs
  have hcoord : literatureFourier (volume.restrict A) = (𝓕 w) ∘ e := by
    funext t
    exact (NDS_GL_fourier_coordinate A hm t).symm
  have hcoordE : (fun t : X d => ‖literatureFourier (volume.restrict A) t‖^2) =
      (fun t : Y d => ‖𝓕 w t‖^2) ∘ e := by
    funext t
    simp [hcoord]
  have hiRaw : Integrable (fun t => ‖literatureFourier (volume.restrict A) t‖^2)
      volume := by
    rw [hcoordE]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  have hraw : (∫ t, ‖literatureFourier (volume.restrict A) t‖^2) = volume.real A := by
    rw [hcoordE]
    change (∫ t, (fun y : Y d => ‖𝓕 w y‖^2) (e t)) = volume.real A
    rw [he.integral_comp' (fun y : Y d => ‖𝓕 w y‖^2)]
    change (∫ t, ‖𝓕 w t‖^2) = volume.real A
    rw [show (∫ t, ‖𝓕 w t‖^2) = volume.real S from hE]
    simp [measureReal_def,hvol]
  let L : Y d →ₗ[ℝ] Y d →ₗ[ℝ] ℝ := innerₗ (Y d)
  have hL : Continuous (fun p : Y d × Y d => L p.1 p.2) := by
    change Continuous (fun p : Y d × Y d => inner ℝ p.1 p.2)
    fun_prop
  have hc : Continuous (𝓕 w) := fourierIntegral_continuous continuous_fourierChar hL hw
  have hmeas : Measurable (literatureFourier (volume.restrict A)) := by
    rw [hcoord]
    exact hc.measurable.comp e.measurable
  have hM : 0 < volume.real A := ENNReal.toReal_pos hp.ne' hf
  refine ⟨?_,?_,?_⟩
  · exact (hmeas.norm.pow_const 2).div measurable_const
  · exact hiRaw.div_const _
  · unfold GL_kernel
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,hraw]
    change volume.real A * ((volume.real A)^2)⁻¹ = (volume.real A)⁻¹
    field_simp [hM.ne']

theorem NDS_GL_kernel_L1_native {d : ℕ}
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0))
    (hp : ∀ n, 0 < volume (A n)) (hpB : 0 < volume B) :
    Tendsto (fun n => ∫ x, ‖GL_kernel (A n) x-GL_kernel B x‖)
      atTop (𝓝 0) := by
  have hfin n : volume (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hf n) (measure_mono subset_union_left)
  have hfinB : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (hf 0) (measure_mono subset_union_right)
  have hs := fun n => NDS_GL_kernel_plancherel (A n) (hm n) (hfin n) (hp n)
  have hb := NDS_GL_kernel_plancherel B hB hfinB hpB
  exact NDS_GL_kernel_L1_of_change_and_plancherel A B hm hB hf hD
    (ENNReal.toReal_pos hpB.ne' hfinB) (fun n => (hs n).2.1) hb.2.1
    (fun n => (hs n).1) hb.1 (fun n => (hs n).2.2) hb.2.2

#print axioms NDS_GL_kernel_plancherel
#print axioms NDS_GL_kernel_L1_native

end NowhereDenseSpectralNative
