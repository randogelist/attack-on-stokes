import NOWHERE_DENSE_SPECTRAL_SET.GreenfeldLevCX
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A01-A02: moving measurable carriers and Scheffé convergence.
The Plancherel integral identity is isolated explicitly until the
Euclidean coordinate/phase adapter is established. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem NDS_nonnegative_L1_of_pointwise_and_mass
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hmf : ∀ n, Measurable (f n)) (hmg : Measurable g)
    (hnf : ∀ n x, 0 ≤ f n x) (hng : ∀ x, 0 ≤ g x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hmass : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫ x, ‖f n x-g x‖ ∂μ) atTop (𝓝 0) := by
  let m : ℕ → α → ℝ := fun n x => min (f n x) (g x)
  have hm : ∀ n, Measurable (m n) := fun n => (hmf n).min hmg
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖m n x‖ ≤ g x := by
    intro n
    exact Eventually.of_forall fun x => by
      change ‖min (f n x) (g x)‖ ≤ g x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hnf n x) (hng x))]
      exact min_le_right _ _
  have hi : ∀ n, Integrable (m n) μ :=
    fun n => hg.mono' (hm n).aestronglyMeasurable (hb n)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => m n x) atTop (𝓝 (g x)) := by
    filter_upwards [hpoint] with x hx
    simpa [m] using hx.min (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => g x) atTop (𝓝 (g x)))
  have ht := tendsto_integral_of_dominated_convergence g
    (fun n => (hm n).aestronglyMeasurable) hg hb hlim
  have hid (n : ℕ) : (∫ x, ‖f n x-g x‖ ∂μ) =
      (∫ x, f n x ∂μ)+(∫ x, g x ∂μ)-2*(∫ x, m n x ∂μ) := by
    calc
      _ = ∫ x, f n x+g x-2*m n x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change ‖f n x-g x‖ = f n x+g x-2*min (f n x) (g x)
          rw [Real.norm_eq_abs]
          rcases le_total (f n x) (g x) with h | h
          · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
            ring
          · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
            ring
      _ = _ := by
        have hplus : Integrable (fun x => f n x+g x) μ := (hf n).add hg
        have hprod : Integrable (fun x => 2*m n x) μ := (hi n).const_mul 2
        rw [integral_sub hplus hprod, integral_add (hf n) hg, integral_const_mul]
  have hsum := hmass.add (tendsto_const_nhds : Tendsto
    (fun _ : ℕ => ∫ x, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)))
  have htwo := (tendsto_const_nhds : Tendsto
    (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul ht
  simpa only [hid,two_mul,sub_self] using hsum.sub htwo

def GL_change {d : ℕ} (A B : Set (X d)) : Set (X d) :=
  (A \ B) ∪ (B \ A)

theorem NDS_GL_fourier_change_bound {d : ℕ}
    (A B : Set (X d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfin : volume (A ∪ B) ≠ ⊤) (t : X d) :
    ‖literatureFourier (volume.restrict A) t -
      literatureFourier (volume.restrict B) t‖ ≤ volume.real (GL_change A B) := by
  let w := exponentialCharacter (-t)
  have hfa : volume A ≠ ⊤ := ne_top_of_le_ne_top hfin
    (measure_mono subset_union_left)
  have hfb : volume B ≠ ⊤ := ne_top_of_le_ne_top hfin
    (measure_mono subset_union_right)
  have hmD : MeasurableSet (GL_change A B) := (hA.diff hB).union (hB.diff hA)
  have hfD : volume (GL_change A B) ≠ ⊤ := ne_top_of_le_ne_top hfin
    (measure_mono (union_subset (diff_subset.trans subset_union_left)
      (diff_subset.trans subset_union_right)))
  have hw (S : Set (X d)) (hS : volume S ≠ ⊤) :
      IntegrableOn w S volume := by
    apply Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hS)
      (continuous_exponentialCharacter (-t)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (norm_exponentialCharacter (-t) x).le
  have ia := (integrable_indicator_iff hA).mpr (hw A hfa)
  have ib := (integrable_indicator_iff hB).mpr (hw B hfb)
  have iD : Integrable ((GL_change A B).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hmD).mpr (integrableOn_const hfD)
  change ‖(∫ x in A, w x)-(∫ x in B, w x)‖ ≤ volume.real (GL_change A B)
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub ia ib,
      ← integral_indicator_one hmD]
  apply norm_integral_le_of_norm_le iD
  filter_upwards [] with x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [GL_change,ha,hb,w,norm_exponentialCharacter]

theorem NDS_GL_fourier_tendsto_of_change {d : ℕ}
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0))
    (t : X d) :
    Tendsto (fun n => literatureFourier (volume.restrict (A n)) t)
      atTop (𝓝 (literatureFourier (volume.restrict B) t)) := by
  have h := squeeze_zero_norm
    (fun n => NDS_GL_fourier_change_bound (A n) B (hm n) hB (hf n) t) hD
  simpa only [sub_add_cancel,zero_add] using h.add
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => literatureFourier (volume.restrict B) t) atTop
      (𝓝 (literatureFourier (volume.restrict B) t)))

theorem NDS_GL_fourier_zero_mass {d : ℕ} (A : Set (X d)) :
    literatureFourier (volume.restrict A) 0 = (volume.real A : ℂ) := by
  simp [literatureFourier,exponentialCharacter,measureReal_def]

theorem NDS_GL_mass_tendsto_of_change {d : ℕ}
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0)) :
    Tendsto (fun n => volume.real (A n)) atTop (𝓝 (volume.real B)) := by
  have h := NDS_GL_fourier_tendsto_of_change A B hm hB hf hD 0
  simp_rw [NDS_GL_fourier_zero_mass] at h
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,Complex.ofReal_re] using hr

theorem NDS_GL_kernel_tendsto_of_change {d : ℕ}
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0))
    (hp : 0 < volume.real B) (t : X d) :
    Tendsto (fun n => GL_kernel (A n) t) atTop (𝓝 (GL_kernel B t)) := by
  have hfou := NDS_GL_fourier_tendsto_of_change A B hm hB hf hD t
  have hmass := NDS_GL_mass_tendsto_of_change A B hm hB hf hD
  have hh := (hfou.norm.pow 2).div (hmass.pow 2) (pow_ne_zero 2 hp.ne')
  change Tendsto (fun n => ‖literatureFourier (volume.restrict (A n)) t‖^2 /
    (volume.real (A n))^2) atTop
      (𝓝 (‖literatureFourier (volume.restrict B) t‖^2 / (volume.real B)^2)) at hh
  exact hh

theorem NDS_GL_kernel_L1_of_energy {d : ℕ}
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hi : ∀ n, Integrable (GL_kernel (A n)) volume)
    (hB : Integrable (GL_kernel B) volume)
    (hm : ∀ n, Measurable (GL_kernel (A n))) (hmB : Measurable (GL_kernel B))
    (hpoint : ∀ᵐ x ∂(volume : Measure (X d)),
      Tendsto (fun n => GL_kernel (A n) x) atTop (𝓝 (GL_kernel B x)))
    (hmass : Tendsto (fun n => ∫ x, GL_kernel (A n) x) atTop
      (𝓝 (∫ x, GL_kernel B x))) :
    Tendsto (fun n => ∫ x, ‖GL_kernel (A n) x-GL_kernel B x‖)
      atTop (𝓝 0) :=
  NDS_nonnegative_L1_of_pointwise_and_mass volume
    (fun n => GL_kernel (A n)) (GL_kernel B) hi hB hm hmB
    (fun n x => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)) hpoint hmass

/-- Only the actual Plancherel energy identities and kernel integrability
remain beyond geometric measure convergence in the L1 Fourier bridge. -/
theorem NDS_GL_kernel_L1_of_change_and_plancherel {d : ℕ}
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0))
    (hp : 0 < volume.real B)
    (hi : ∀ n, Integrable (GL_kernel (A n)) volume)
    (hiB : Integrable (GL_kernel B) volume)
    (hkm : ∀ n, Measurable (GL_kernel (A n))) (hkmB : Measurable (GL_kernel B))
    (hP : ∀ n, (∫ x, GL_kernel (A n) x) = (volume.real (A n))⁻¹)
    (hPB : (∫ x, GL_kernel B x) = (volume.real B)⁻¹) :
    Tendsto (fun n => ∫ x, ‖GL_kernel (A n) x-GL_kernel B x‖)
      atTop (𝓝 0) := by
  apply NDS_GL_kernel_L1_of_energy A B hi hiB hkm hkmB
  · exact Eventually.of_forall (NDS_GL_kernel_tendsto_of_change A B hm hB hf hD hp)
  · simp_rw [hP,hPB]
    exact (NDS_GL_mass_tendsto_of_change A B hm hB hf hD).inv₀ hp.ne'

#print axioms NDS_nonnegative_L1_of_pointwise_and_mass
#print axioms NDS_GL_fourier_change_bound
#print axioms NDS_GL_fourier_tendsto_of_change
#print axioms NDS_GL_fourier_zero_mass
#print axioms NDS_GL_mass_tendsto_of_change
#print axioms NDS_GL_kernel_tendsto_of_change
#print axioms NDS_GL_kernel_L1_of_energy
#print axioms NDS_GL_kernel_L1_of_change_and_plancherel

end NowhereDenseSpectralNative
