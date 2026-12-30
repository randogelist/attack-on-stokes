import NOWHERE_DENSE_SPECTRAL_SET.LiteratureCX
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Ring

/-! Primary and tail forms of Dutkay--Lai Theorem 1.2. The only
external theorem in either conditional receiver is the corresponding
literature statement. The actual probability-to-Lebesgue L² transport
is proved here, rather than supplied as a hypothesis. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace Topology BigOperators

/-- Primary frame/Rayleigh form. -/
abbrev CX_DL_p : Prop := CX_DL

/-- Tail Fourier lower-bound form. -/
abbrev CX_DL_t : Prop := CX_DL_tail

theorem NDS_character_add {d : ℕ} (a b x : X d) :
    exponentialCharacter a x * exponentialCharacter b x = exponentialCharacter (a+b) x := by
  unfold exponentialCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem NDS_character_conj {d : ℕ} (a x : X d) :
    (starRingEnd ℂ) (exponentialCharacter a x) = exponentialCharacter (-a) x := by
  unfold exponentialCharacter
  rw [← Complex.exp_conj]
  congr 1
  simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, map_ofNat] <;> ring

theorem NDS_character_inner {d : ℕ} (a x : X d) (z : ℂ) :
    ⟪exponentialCharacter a x,z⟫_ℂ = exponentialCharacter (-a) x * z := by
  rw [RCLike.inner_apply]
  change z * (starRingEnd ℂ) (exponentialCharacter a x) = _
  rw [NDS_character_conj, mul_comm]

theorem NDS_character_pair {d : ℕ} (a b x : X d) :
    ⟪exponentialCharacter a x,exponentialCharacter b x⟫_ℂ =
      exponentialCharacter (-(a-b)) x := by
  rw [NDS_character_inner, NDS_character_add]
  congr 1
  abel

/-- Fourier coefficient of an unnormalized public L² character. -/
theorem NDS_Lp_coefficient {d : ℕ} {Ω : Set (X d)} (hf : volume Ω ≠ ⊤)
    (ξ : X d) (f : Lp ℂ 2 (volume.restrict Ω)) :
    ⟪(exponentialCharacter_memLp hf ξ).toLp (exponentialCharacter ξ),f⟫_ℂ =
      ∫ x, exponentialCharacter (-ξ) x * f x ∂volume.restrict Ω := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(exponentialCharacter_memLp hf ξ).coeFn_toLp] with x hx
  rw [hx,NDS_character_inner]

/-- Multiplication of a measure by a finite nonzero constant preserves
the exact spectral-pair predicate on the restricted Lebesgue carrier. -/
theorem NDS_spectralPair_of_probability {d : ℕ} {Ω Λ : Set (X d)}
    (hm : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω ≠ ⊤)
    (hSpec : literatureSpectrum ((volume Ω)⁻¹ • volume.restrict Ω) Λ) :
    spectralPair Ω Λ := by
  classical
  let μ : Measure (X d) := volume.restrict Ω
  let c : ℝ≥0∞ := (volume Ω)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hf
  have hcT : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hp.ne'
  have hcR : c.toReal ≠ 0 := (ENNReal.toReal_pos hc0 hcT).ne'
  change literatureSpectrum (c • μ) Λ at hSpec
  obtain ⟨_,ho,hcomplete⟩ := hSpec
  let e : X d → Lp ℂ 2 μ := fun ξ =>
    (exponentialCharacter_memLp hf ξ).toLp (exponentialCharacter ξ)
  have he : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ⟪e a,e b⟫_ℂ = 0 := by
    intro a ha b hb hab
    have hz := ho a ha b hb hab
    unfold literatureFourier at hz
    rw [integral_smul_measure] at hz
    have hz' : (∫ x, exponentialCharacter (-(a-b)) x ∂μ) = 0 :=
      (smul_eq_zero.mp hz).resolve_left hcR
    change ⟪(exponentialCharacter_memLp hf a).toLp (exponentialCharacter a),
      (exponentialCharacter_memLp hf b).toLp (exponentialCharacter b)⟫_ℂ = 0
    rw [NDS_Lp_gram hf,gramMoment]
    simpa only [NDS_character_pair] using hz'
  let P := Submodule.span ℂ (range fun ξ : Λ => e ξ.1)
  let K := P.topologicalClosure
  have hK : IsClosed (K : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure P
  letI : CompleteSpace K := hK.completeSpace_coe
  have hzero : ∀ f ∈ Kᗮ, f = 0 := by
    intro f hfp
    have hcoeff : ∀ ξ ∈ Λ, ⟪e ξ,f⟫_ℂ = 0 := by
      intro ξ hξ
      apply (K.mem_orthogonal f).mp hfp
      exact Submodule.le_topologicalClosure P
        (Submodule.subset_span ⟨⟨ξ,hξ⟩,rfl⟩)
    have hmem : MemLp f 2 (c • μ) := (Lp.memLp f).smul_measure hcT
    let g : Lp ℂ 2 (c • μ) := hmem.toLp f
    have hg : g = 0 := by
      apply hcomplete
      intro ξ hξ
      have hcf := hcoeff ξ hξ
      change ⟪(exponentialCharacter_memLp hf ξ).toLp (exponentialCharacter ξ),f⟫_ℂ = 0 at hcf
      rw [NDS_Lp_coefficient hf ξ f] at hcf
      calc
        (∫ x, exponentialCharacter (-ξ) x * g x ∂c • μ) =
            ∫ x, exponentialCharacter (-ξ) x * f x ∂c • μ := by
          apply integral_congr_ae
          filter_upwards [hmem.coeFn_toLp] with x hx
          rw [show g x = f x from hx]
        _ = c.toReal • (∫ x, exponentialCharacter (-ξ) x * f x ∂μ) :=
          integral_smul_measure _ _
        _ = 0 := by rw [hcf,smul_zero]
    have hfg : f =ᵐ[c • μ] (0 : X d → ℂ) :=
      hmem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hg)
    have hfg' := Measure.ae_smul_measure hfg c⁻¹
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hcT, one_smul] at hfg'
    exact Lp.eq_zero_iff_ae_eq_zero.mpr hfg'
  have htop : K = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨y,hy,z,hz,heq⟩ := K.exists_add_mem_mem_orthogonal f
    rw [hzero z hz,add_zero] at heq
    simpa only [heq] using hy
  exact ⟨hm.nullMeasurableSet,hp,hf,he,htop⟩

/-- Carrier geometry and actual convolution laws; neither lower-bound
alternative is assumed by this transport record. -/
def DL_carrier {d : ℕ} (D : DLHadamardTower d) (tail : ℕ → Measure (X d))
    (Ω : Set (X d)) : Prop :=
  DL_positiveVolumeAttachment D tail Ω ∧ DL_weakTailLaws D tail ∧
    DL_noOverlap D tail ∧ IsCompact (literatureSupport (tail 0))

theorem NDS_remote_from_DL_p {d : ℕ} (hd : 2 ≤ d) (C : CX_DL_p)
    (D : DLHadamardTower d) (tail : ℕ → Measure (X d)) (Ω : Set (X d))
    (A : DL_carrier D tail Ω) (F : DL_frameFloor D tail) : RemoteEndpoint := by
  obtain ⟨⟨hb,hm,hn,hp,hf,hmass⟩,hw,ho,hc⟩ := A
  have hspec := C d D tail hw ho hc F
  rw [hmass] at hspec
  exact ⟨d,hd,Ω,hb,hm,hn,hp,DL_spectrumSet D,
    NDS_spectralPair_of_probability hm hp hf hspec⟩

theorem NDS_remote_from_DL_t {d : ℕ} (hd : 2 ≤ d) (C : CX_DL_t)
    (D : DLHadamardTower d) (tail : ℕ → Measure (X d)) (Ω : Set (X d))
    (A : DL_carrier D tail Ω) (F : DL_tailFloor D tail) : RemoteEndpoint := by
  obtain ⟨⟨hb,hm,hn,hp,hf,hmass⟩,hw,ho,hc⟩ := A
  have hspec := C d D tail hw ho hc F
  rw [hmass] at hspec
  exact ⟨d,hd,Ω,hb,hm,hn,hp,DL_spectrumSet D,
    NDS_spectralPair_of_probability hm hp hf hspec⟩

#print axioms NDS_character_pair
#print axioms NDS_Lp_coefficient
#print axioms NDS_spectralPair_of_probability
#print axioms NDS_remote_from_DL_p
#print axioms NDS_remote_from_DL_t

end NowhereDenseSpectralNative
