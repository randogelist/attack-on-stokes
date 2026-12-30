import NOWHERE_DENSE_SPECTRAL_SET.GLPlancherelClosure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Native specializations of the cross-branch FDSN phase,
SingularClosure countable compact extraction, FrontierPrime translated
sum and Measureman smooth-test uniqueness donor identities. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology ContDiff InnerProductSpace

/-- FDSN norm_phase_sub_one_le on the actual exponential character. -/
theorem NDS_GL_phase_chord {d : ℕ} (a x : X d) :
    ‖exponentialCharacter a x-1‖ ≤ ‖2*Real.pi*(∑ i, a i*x i)‖ := by
  have he : exponentialCharacter a x =
      Complex.exp (Complex.I * ((2*Real.pi*(∑ i, a i*x i) : ℝ) : ℂ)) := by
    unfold exponentialCharacter
    congr 1
    push_cast
    ring
  rw [he]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The project character Gram pair is the raw Fourier difference. -/
theorem NDS_GL_gram_fourier {d : ℕ} (A : Set (X d)) (a b : X d) :
    gramMoment A a b = literatureFourier (volume.restrict A) (a-b) := by
  unfold gramMoment literatureFourier
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => NDS_character_pair a b x)

theorem NDS_GL_spectral_fourier_zero {d : ℕ} {A Λ : Set (X d)}
    (h : spectralPair A Λ) {a b : X d}
    (ha : a ∈ Λ) (hb : b ∈ Λ) (hne : a ≠ b) :
    literatureFourier (volume.restrict A) (a-b) = 0 := by
  obtain ⟨_,_,hf,ho,_⟩ := h
  rw [← NDS_GL_gram_fourier A a b, ← NDS_Lp_gram hf]
  exact ho a ha b hb hne

/-- Source pattern: SingularClosure.countable_compact_family_subsequence.
The compact product proof uses the native countable product instance. -/
theorem NDS_GL_countable_compact_family_subsequence
    {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, FirstCountableTopology (E i)]
    (F : ∀ i, ℕ → E i) (K : ∀ i, Set (E i))
    (hK : ∀ i, IsCompact (K i)) (hmem : ∀ i n, F i n ∈ K i) :
    ∃ u : ∀ i, E i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, u i ∈ K i) ∧
      ∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (u i)) := by
  have hprod : IsCompact {u : ∀ i, E i | ∀ i, u i ∈ K i} :=
    isCompact_pi_infinite hK
  obtain ⟨u,hu,φ,hφ,hconv⟩ := hprod.tendsto_subseq
    (x := fun n i => F i n) (fun n i => hmem i n)
  refine ⟨u,φ,hφ,hu,?_⟩
  intro i
  simpa only [Function.comp_def] using tendsto_pi_nhds.mp hconv i

/-- Slot version: a single limit for countably many compact slot types.
Each slot can be the disjoint sum of an empty symbol and closed cube. -/
theorem NDS_GL_compact_slots
    {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, FirstCountableTopology (E i)]
    [∀ i, CompactSpace (E i)] (F : ∀ i, ℕ → E i) :
    ∃ u : ∀ i, E i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (u i)) := by
  obtain ⟨u,φ,hφ,_,hconv⟩ := NDS_GL_countable_compact_family_subsequence
    F (fun _ => Set.univ) (fun _ => isCompact_univ) (fun _ _ => mem_univ _)
  exact ⟨u,φ,hφ,hconv⟩

/-- General nonnegative translated sum transport, not restricted
to lattice frequencies. FrontierPrime CubeIntegral donor pattern. -/
theorem NDS_GL_translated_lintegral {d : ℕ} {ι : Type*} [Countable ι]
    (a : ι → X d) (f p : X d → ℝ≥0∞)
    (hf : Measurable f) (hp : Measurable p) :
    (∫⁻ x, p x * ∑' i, f (x-a i)) =
      ∫⁻ x, f x * ∑' i, p (x+a i) := by
  calc
    _ = ∑' i, ∫⁻ x, p x * f (x-a i) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact lintegral_tsum (fun i => (hp.mul (hf.comp (measurable_id.sub_const _))).aemeasurable)
    _ = ∑' i, ∫⁻ x, f x * p (x+a i) := by
      apply tsum_congr
      intro i
      have ht := (measurePreserving_add_right (volume : Measure (X d)) (a i)).lintegral_comp_emb
        (Homeomorph.addRight (a i)).toMeasurableEquiv.measurableEmbedding
        (fun x => p x * f (x-a i))
      calc
        _ = ∫⁻ x, p (x+a i) * f ((x+a i)-a i) := ht.symm
        _ = _ := by simp [mul_comm]
    _ = _ := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact (lintegral_tsum (fun i => (hf.mul (hp.comp (measurable_id.add_const _))).aemeasurable)).symm

/-- Measureman/Fourierman smooth-test uniqueness for the scalar
frequency-tiling function, with actual local integrability. -/
theorem NDS_GL_smooth_tests_unique {d : ℕ} (T : X d → ℝ)
    (hloc : LocallyIntegrable T volume)
    (ht : ∀ φ : X d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x*T x) = ∫ x, φ x) :
    T =ᵐ[volume] (fun _ => (1 : ℝ)) := by
  apply ae_eq_of_integral_contDiff_smul_eq hloc continuous_const.locallyIntegrable
  intro g hgs hgc
  simpa [smul_eq_mul] using ht g hgs hgc

#print axioms NDS_GL_phase_chord
#print axioms NDS_GL_gram_fourier
#print axioms NDS_GL_spectral_fourier_zero
#print axioms NDS_GL_countable_compact_family_subsequence
#print axioms NDS_GL_compact_slots
#print axioms NDS_GL_translated_lintegral
#print axioms NDS_GL_smooth_tests_unique

end NowhereDenseSpectralNative
