import NOWHERE_DENSE_SPECTRAL_SET.SpectrumSlotAttachment

/-! Literature-only analytical interfaces.
Greenfeld--Lev 2017, Fuglede's spectral set conjecture for convex
polytopes, section 2C, p.1501:
https://msp.org/apde/2017/10-6/apde-v10-n6-p07-p.pdf
Lev--Matolcsi 2022, The Fuglede conjecture for convex domains,
Lemma 2.2 proof: translated tests against uniformly
translation-bounded weakly convergent counting measures.
https://archive.intlpress.com/site/pub/files/_fulltext/journals/acta/2022/0228/0002/ACTA-2022-0228-0002-a003.pdf
Kolountzakis--Lev--Matolcsi 2025, Geometric implications of weak
tiling, section 2.3 (local integrability / convolution associativity).
https://arxiv.org/abs/2506.23631
The latter two are counting-measure specializations of the cited
general convolution facts. No moving-domain spectrality premise.
All CXs are propositions, not admitted proofs.
-/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- GL17 section 2C compactness of uniformly discrete sets.
Equivalent finite-dimensional norms implement the same weak topology.
Allow the limit to be empty; retain positive limit separation. -/
def CX_GL_compactness : Prop :=
  ∀ (d : ℕ) (δ : ℝ) (Λ : ℕ → Set (X d)),
    0 < δ → (∀ n, GL_separated δ (Λ n)) →
    ∃ k : ℕ → ℕ, ∃ L : Set (X d), ∃ η : ℝ,
      StrictMono k ∧ 0 < η ∧ GL_separated η L ∧
      GL_weak (fun n => Λ (k n)) L

/-- LM22 Lemma 2.2 proof, fixed L1 kernel and continuous compact test.
For separated counting measures GL weak convergence gives vague
convergence. The family of translated test sums is uniformly bounded,
with fixed L1 pairing convergence by dominated convergence. -/
def CX_LM_test_duality : Prop :=
  ∀ (d : ℕ) (δ : ℝ) (Λ : ℕ → Set (X d)) (L : Set (X d)),
    0 < δ → (∀ n, GL_separated δ (Λ n)) → GL_weak Λ L →
    ∀ φ : X d → ℝ, Continuous φ → HasCompactSupport φ →
      (∀ n, AEStronglyMeasurable (GL_testSum (Λ n) φ) volume) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ n, ∀ᵐ x ∂(volume : Measure (X d)), ‖GL_testSum (Λ n) φ x‖ ≤ C) ∧
        ∀ f : X d → ℝ, Integrable f volume →
          Tendsto (fun n => ∫ x, f x * GL_testSum (Λ n) φ x)
            atTop (𝓝 (∫ x, f x * GL_testSum L φ x))

def GL_convolution {d : ℕ} (f : X d → ℝ) (L : Set (X d)) (x : X d) : ℝ :=
  ∑' a : L, f (x-a.1)

/-- KLM25 section 2.3, the convolution of L1 with a translation-bounded
measure is locally integrable and characterized by test associativity.
For a separated counting measure and nonnegative f, Tonelli identifies
the actual a.e. summable series with this convolution. Testing at zero
with a reflected compact test gives the displayed paired identity. -/
def CX_KLM_convolution_test : Prop :=
  ∀ (d : ℕ) (δ : ℝ) (L : Set (X d)),
    0 < δ → GL_separated δ L →
    ∀ f : X d → ℝ, Measurable f → Integrable f volume → (∀ x, 0 ≤ f x) →
      LocallyIntegrable (GL_convolution f L) volume ∧
      (∀ᵐ x ∂(volume : Measure (X d)), Summable (fun a : L => f (x-a.1))) ∧
      ∀ φ : X d → ℝ, Continuous φ → HasCompactSupport φ →
        (∫ x, φ x * GL_convolution f L x) =
          ∫ x, f x * GL_testSum L φ x

/-- Native moving-kernel limit using only independent literature
fixed-test and convolution interfaces. The moving identity is proved,
not relabeled as an imported theorem. -/
theorem NDS_GL_moving_tiling_of_literature {d : ℕ}
    (D : CX_LM_test_duality) (C : CX_KLM_convolution_test)
    (δ η : ℝ) (Λ : ℕ → Set (X d)) (L : Set (X d))
    (hδ : 0 < δ) (hs : ∀ n, GL_separated δ (Λ n)) (hw : GL_weak Λ L)
    (hη : 0 < η) (hL : GL_separated η L)
    (f : ℕ → X d → ℝ) (g : X d → ℝ)
    (hmf : ∀ n, Measurable (f n)) (hmg : Measurable g)
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hnf : ∀ n x, 0 ≤ f n x) (hng : ∀ x, 0 ≤ g x)
    (hL1 : Tendsto (fun n => ∫ x, ‖f n x-g x‖) atTop (𝓝 0))
    (ht : ∀ n, GL_tiles (f n) (Λ n)) :
    GL_tiles g L := by
  obtain ⟨hloc,hsum,hpair⟩ := C d η L hη hL g hmg hg hng
  have htest (φ : X d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
      (∫ x, φ x * GL_convolution g L x) = ∫ x, φ x := by
    obtain ⟨hmP,M,_,hb,hweak⟩ := D d δ Λ L hδ hs hw φ hφ.continuous hcφ
    have hstage (n : ℕ) :
        (∫ x, f n x * GL_testSum (Λ n) φ x) = ∫ x, φ x := by
      obtain ⟨_,_,hp⟩ := C d δ (Λ n) hδ (hs n) (f n) (hmf n) (hf n) (hnf n)
      rw [← hp φ hφ.continuous hcφ]
      apply integral_congr_ae
      filter_upwards [ht n] with x hx
      simp only [GL_convolution,hx.tsum_eq,mul_one]
    have hmov := NDS_GL_moving_pairing volume f g (fun n => GL_testSum (Λ n) φ)
      (∫ x, g x * GL_testSum L φ x) M hf hg hmP hb hL1 (hweak g hg)
    have hconst : Tendsto (fun n => ∫ x, f n x * GL_testSum (Λ n) φ x)
        atTop (𝓝 (∫ x, φ x)) := by
      simpa only [hstage] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ∫ x, φ x) atTop (𝓝 (∫ x, φ x)))
    rw [hpair φ hφ.continuous hcφ]
    exact tendsto_nhds_unique hmov hconst
  have hEq := NDS_GL_smooth_tests_unique (GL_convolution g L) hloc htest
  filter_upwards [hEq,hsum] with x hx hxsum
  change (∑' a : L, g (x-a.1)) = 1 at hx
  exact hx ▸ hxsum.hasSum

/-- Analytical closure of L1 spectral measure convergence using
only the explicitly isolated literature CXs and native A01-A03. -/
theorem NDS_GL_spectral_limit_from_CXs {d : ℕ}
    (K : CX_GL_compactness) (D : CX_LM_test_duality)
    (C : CX_KLM_convolution_test) (S : CX_GL_spectral)
    (A : ℕ → Set (X d)) (B : Set (X d))
    (hA : ∀ n, Bornology.IsBounded (A n)) (hb : Bornology.IsBounded B)
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0))
    (hp : ∀ n, 0 < volume (A n)) (hpB : 0 < volume B)
    (hSpec : ∀ n, isSpectral (A n)) : isSpectral B := by
  classical
  choose Λ hΛ using hSpec
  obtain ⟨δ,hδ,N,hsep⟩ := NDS_GL_late_separation_of_change A Λ B hm hB hf hD hpB hΛ
  have hs (n : ℕ) : GL_separated δ (Λ (N+n)) := hsep (N+n) (Nat.le_add_right _ _)
  obtain ⟨φ,L,η,hφ,hη,hL,hw⟩ := K d δ (fun n => Λ (N+n)) hδ hs
  let k : ℕ → ℕ := fun n => N+φ n
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_left (hφ hij) N
  have hfin n : volume (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hf n) (measure_mono subset_union_left)
  have hfinB : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (hf 0) (measure_mono subset_union_right)
  have hP n := NDS_GL_kernel_plancherel (A n) (hm n) (hfin n) (hp n)
  have hPB := NDS_GL_kernel_plancherel B hB hfinB hpB
  have hL1 := (NDS_GL_kernel_L1_native A B hm hB hf hD hp hpB).comp hk.tendsto_atTop
  have ht (n : ℕ) : GL_tiles (GL_kernel (A (k n))) (Λ (k n)) :=
    (S d (A (k n)) (Λ (k n)) (hA (k n)) (hm (k n)) (hp (k n))).mp (hΛ (k n))
  refine ⟨L,(S d B L hb hB hpB).mpr ?_⟩
  apply NDS_GL_moving_tiling_of_literature D C δ η (fun n => Λ (k n)) L
    hδ (fun n => hs (φ n)) hw hη hL
    (fun n => GL_kernel (A (k n))) (GL_kernel B)
    (fun n => (hP (k n)).1) hPB.1 (fun n => (hP (k n)).2.1) hPB.2.1
  · intro n x
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro x
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact hL1
  · exact ht

#print axioms CX_GL_compactness
#print axioms CX_LM_test_duality
#print axioms CX_KLM_convolution_test
#print axioms NDS_GL_moving_tiling_of_literature
#print axioms NDS_GL_spectral_limit_from_CXs

end NowhereDenseSpectralNative
