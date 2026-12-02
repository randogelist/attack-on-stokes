import Mathlib.Analysis.Fourier.Convolution

open FourierTransform LineDeriv
open scoped SchwartzMap

namespace Measureman

/-- On Euclidean Schwartz functions, Fourier transform takes a physical
bilinear product to convolution of the two transformed inputs. -/
theorem euclidean_fourier_pairing
    {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) (f : 𝓢(V, E)) (g : 𝓢(V, F)) :
    𝓕 (SchwartzMap.pairing B f g) = SchwartzMap.convolution B (𝓕 f) (𝓕 g) := by
  let c := SchwartzMap.convolution B (𝓕 f) (𝓕 g)
  have hc : 𝓕⁻ c = SchwartzMap.pairing B f g := by
    ext x
    change (𝓕 c) (-x) = _
    rw [show 𝓕 c = SchwartzMap.pairing B (𝓕 (𝓕 f)) (𝓕 (𝓕 g)) from
      SchwartzMap.fourier_convolution B _ _]
    change B ((𝓕 (𝓕 f)) (-x)) ((𝓕 (𝓕 g)) (-x)) = B (f x) (g x)
    change B ((𝓕⁻ (𝓕 f)) x) ((𝓕⁻ (𝓕 g)) x) = _
    simp
  rw [← hc, fourier_fourierInv_eq]

/-- Each directional derivative of a tensor component is multiplication
of its Fourier convolution by the corresponding divergence symbol. -/
theorem euclidean_fourier_derivative_pairing
    {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) (f : 𝓢(V, E)) (g : 𝓢(V, F)) (m : V) :
    𝓕 (∂_{m} (SchwartzMap.pairing B f g)) =
      (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM G (inner ℝ · m)
        (SchwartzMap.convolution B (𝓕 f) (𝓕 g)) := by
  rw [SchwartzMap.fourier_lineDerivOp_eq, euclidean_fourier_pairing]

end Measureman

#print axioms Measureman.euclidean_fourier_pairing
#print axioms Measureman.euclidean_fourier_derivative_pairing
