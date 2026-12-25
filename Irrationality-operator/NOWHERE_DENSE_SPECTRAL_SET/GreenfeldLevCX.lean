import NOWHERE_DENSE_SPECTRAL_SET.ArithmeticGridTower
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-! Greenfeld--Lev, Spectrality and tiling by cylindric domains,
arXiv:1602.08850v2, Lemma 3.1, proof (3.2)-(3.3), Lemma 2.1.
The fixed-function theorem and the actual weak testing assertion are
separate CX interfaces. Moving kernels are not asserted as literature.
-/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

def GL_separated {d : ℕ} (δ : ℝ) (Λ : Set (X d)) : Prop :=
  ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b

/-- GL section 3.1, local two-sided approximation. Equivalent norms
on the finite-dimensional space give the same weak convergence. -/
def GL_weak {d : ℕ} (Λ : ℕ → Set (X d)) (L : Set (X d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ a ∈ Λ n, ‖a‖ < R → ∃ b ∈ L, dist a b < ε) ∧
      (∀ b ∈ L, ‖b‖ < R → ∃ a ∈ Λ n, dist b a < ε)

def GL_tiles {d : ℕ} (f : X d → ℝ) (L : Set (X d)) : Prop :=
  ∀ᵐ x ∂(volume : Measure (X d)), HasSum (fun a : L => f (x-a.1)) 1

/-- The fixed-kernel statement of Lemma 3.1, not a moving-domain claim. -/
def CX_GL : Prop :=
  ∀ (d : ℕ) (δ : ℝ) (Λ : ℕ → Set (X d)) (L : Set (X d)),
    0 < δ → (∀ n, GL_separated δ (Λ n)) → GL_weak Λ L →
    ∀ f : X d → ℝ, Integrable f volume → (∀ x, 0 ≤ f x) →
      (∀ n, GL_tiles f (Λ n)) → GL_tiles f L

def GL_testSum {d : ℕ} (L : Set (X d)) (φ : X d → ℝ)
    (x : X d) : ℝ := ∑' a : L, φ (x+a.1)

/-- GL proof of Lemma 3.1: (3.3) extends to every L¹ test by the
uniform infinity bound. The local finite sum is measurable. -/
def CX_GL_duality : Prop :=
  ∀ (d : ℕ) (δ : ℝ) (Λ : ℕ → Set (X d)) (L : Set (X d)),
    0 < δ → (∀ n, GL_separated δ (Λ n)) → GL_weak Λ L →
    ∀ φ : X d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∫ x, φ x) = 1 →
      (∀ n, AEStronglyMeasurable (GL_testSum (Λ n) φ) volume) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ n, ∀ᵐ x ∂(volume : Measure (X d)), ‖GL_testSum (Λ n) φ x‖ ≤ C) ∧
        ∀ f : X d → ℝ, Integrable f volume →
          Tendsto (fun n => ∫ x, f x * GL_testSum (Λ n) φ x)
            atTop (𝓝 (∫ x, f x * GL_testSum L φ x))

def GL_kernel {d : ℕ} (A : Set (X d)) (t : X d) : ℝ :=
  ‖literatureFourier (volume.restrict A) t‖^2 / (volume A).toReal^2

/-- GL Lemma 2.1: Fourier-energy tiling is equivalent to spectrality. -/
def CX_GL_spectral : Prop :=
  ∀ (d : ℕ) (A L : Set (X d)), Bornology.IsBounded A →
    MeasurableSet A → 0 < volume A →
    (spectralPair A L ↔ GL_tiles (GL_kernel A) L)

/-- Native L¹-L∞ estimate with measurable bounded test functions.
This is the extra term in the moving-kernel version of the GL proof. -/
theorem NDS_GL_pairing_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g p : α → ℝ) (C : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : AEStronglyMeasurable p μ) (hC : ∀ᵐ x ∂μ, ‖p x‖ ≤ C) :
    ‖(∫ x, f x * p x ∂μ)-(∫ x, g x * p x ∂μ)‖ ≤
      C * (∫ x, ‖f x-g x‖ ∂μ) := by
  have hfp := hf.mul_bdd hp hC
  have hgp := hg.mul_bdd hp hC
  have hb : Integrable (fun x => C * ‖f x-g x‖) μ :=
    (hf.sub hg).norm.const_mul C
  have he : (∫ x, (f x-g x)*p x ∂μ) =
      (∫ x, f x*p x ∂μ)-(∫ x, g x*p x ∂μ) := by
    simp_rw [sub_mul]
    exact integral_sub hfp hgp
  rw [← he, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hb
  filter_upwards [hC] with x hx
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- The moving-kernel test-pairing limit follows from fixed-kernel
weak testing and L¹ convergence, without assuming the desired limit. -/
theorem NDS_GL_moving_pairing {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ)
    (p : ℕ → α → ℝ) (z C : ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hp : ∀ n, AEStronglyMeasurable (p n) μ)
    (hC : ∀ n, ∀ᵐ x ∂μ, ‖p n x‖ ≤ C)
    (hL1 : Tendsto (fun n => ∫ x, ‖f n x-g x‖ ∂μ) atTop (𝓝 0))
    (hweak : Tendsto (fun n => ∫ x, g x*p n x ∂μ) atTop (𝓝 z)) :
    Tendsto (fun n => ∫ x, f n x*p n x ∂μ) atTop (𝓝 z) := by
  have he := squeeze_zero_norm
    (fun n => NDS_GL_pairing_error μ (f n) g (p n) C (hf n) hg (hp n) (hC n))
    (show Tendsto (fun n => C * (∫ x, ‖f n x-g x‖ ∂μ)) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := C)).mul hL1)
  have h := he.add hweak
  simpa only [sub_add_cancel, zero_add] using h

/-- Actual GL weak testing attaches to the varying L¹ kernel. The input
integral identities still have to be derived from stage tiling via Tonelli. -/
theorem NDS_GL_test_identity_of_moving {d : ℕ} (G : CX_GL_duality)
    (δ : ℝ) (Λ : ℕ → Set (X d)) (L : Set (X d))
    (hδ : 0 < δ) (hs : ∀ n, GL_separated δ (Λ n)) (hw : GL_weak Λ L)
    (f : ℕ → X d → ℝ) (g φ : X d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hnφ : ∀ x, 0 ≤ φ x) (h1 : (∫ x, φ x) = 1)
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hL1 : Tendsto (fun n => ∫ x, ‖f n x-g x‖) atTop (𝓝 0))
    (ht : ∀ n, (∫ x, f n x * GL_testSum (Λ n) φ x) = 1) :
    (∫ x, g x * GL_testSum L φ x) = 1 := by
  obtain ⟨hm,C,_,hb,hweak⟩ := G d δ Λ L hδ hs hw φ hφ hcφ hnφ h1
  have h := NDS_GL_moving_pairing volume f g (fun n => GL_testSum (Λ n) φ)
    (∫ x, g x * GL_testSum L φ x) C hf hg hm hb hL1 (hweak g hg)
  have hconst : Tendsto (fun n => ∫ x, f n x * GL_testSum (Λ n) φ x)
      atTop (𝓝 1) := by simpa only [ht] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  exact tendsto_nhds_unique h hconst

#print axioms CX_GL
#print axioms CX_GL_duality
#print axioms CX_GL_spectral
#print axioms NDS_GL_pairing_error
#print axioms NDS_GL_moving_pairing
#print axioms NDS_GL_test_identity_of_moving

end NowhereDenseSpectralNative
