import Mo152672.Spine.S09b_ReflectedKernel

/-! The original distributional weak test, with a compact buffer.
No assertion of global weak derivatives for the indicator is made. -/
namespace OMA.S_mo_152672.Spine
open MeasureTheory Set Filter
open scoped ContDiff BigOperators

variable {d : ℕ}

theorem mo_buffered_weak_convolution
    {Ω K : Set (Euc d)} {u g ρ : Euc d → ℝ} (α : Fin d → ℕ)
    (hweak : HasWeakPartial Ω u g α)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : LocallyIntegrable (K.indicator u) volume)
    (hρc : HasCompactSupport ρ) (hρs : ContDiff ℝ ∞ ρ)
    (x : Euc d) (hbuf : tsupport (fun z => ρ (x-z)) ⊆ K) :
    partialIter α (moConv (K.indicator u) ρ) x =
      moConv (K.indicator g) ρ x := by
  let φ : Euc d → ℝ := fun z => ρ (x-z)
  have hφs : ContDiff ℝ ∞ φ :=
    hρs.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hbuf
  have hφD : tsupport (partialIter α φ) ⊆ K :=
    ((mo_partialIter_convolution α hf hφc hφs).2.2.1).trans hbuf
  have hw := hweak φ hφs hφc (hbuf.trans hKΩ)
  have hleft : (∫ z, g z * φ z) = ∫ z, K.indicator g z * φ z := by
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (mo_indicator_test_mul hbuf g z).symm)
  have hright : (∫ z, u z * partialIter α φ z) =
      ∫ z, K.indicator u z * partialIter α φ z := by
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (mo_indicator_test_mul hφD u z).symm)
  rw [hleft,hright] at hw
  have hreflect : partialIter α φ =
      fun z => (-1 : ℝ)^(∑ i : Fin d, α i) * partialIter α ρ (x-z) :=
    mo_partialIter_reflect α ρ hρs x
  let s : ℝ := (-1 : ℝ)^(∑ i : Fin d, α i)
  have hsign : s*s = 1 := by
    change (-1 : ℝ)^_ * (-1 : ℝ)^_ = 1
    rw [← mul_pow]
    norm_num
  have hscaled : (∫ z, K.indicator u z * partialIter α φ z) =
      s * ∫ z, K.indicator u z * partialIter α ρ (x-z) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [hreflect]
    change K.indicator u z * (s * partialIter α ρ (x-z)) =
      s * (K.indicator u z * partialIter α ρ (x-z))
    ring
  rw [hscaled] at hw
  change (∫ z, K.indicator g z * φ z) =
    s * (s * ∫ z, K.indicator u z * partialIter α ρ (x-z)) at hw
  rw [← mul_assoc, hsign, one_mul] at hw
  rw [(mo_partialIter_convolution α hf hρc hρs).2.2.2]
  exact hw.symm

#print axioms mo_buffered_weak_convolution
end OMA.S_mo_152672.Spine
