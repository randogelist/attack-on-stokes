import NOWHERE_DENSE_SPECTRAL_SET.DLAttachment

/-! Dutkay--Lai uniformity of absolutely continuous spectral measures.
Literature input: Uniformity of measures with Fourier frames,
Corollary 2.6, https://arxiv.org/abs/1202.6028.
Its probability-spectral special case supplies uniform density.
The measurable carrier restriction and exact public endpoint
transport below are native theorem proofs. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Probability-spectral special case of the published tight-frame
uniformity theorem, with normalization forced by total mass one. -/
def CX_DL_uniformity : Prop :=
  ∀ (d : ℕ) (μ : Measure (X d)) (Λ : Set (X d)),
    μ ≪ volume → literatureSpectrum μ Λ →
      ∃ Ω : Set (X d), MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≠ ⊤ ∧
        μ = (volume Ω)⁻¹ • volume.restrict Ω

/-- If a uniform probability is concentrated on a closed set K,
intersect its carrier with K without changing its volume or law. -/
theorem NDS_uniform_carrier_inter {d : ℕ} {μ : Measure (X d)}
    {A K : Set (X d)} (hK : MeasurableSet K)
    (hp : 0 < volume A) (hf : volume A ≠ ⊤)
    (hμ : μ = (volume A)⁻¹ • volume.restrict A) (hprob : μ univ = 1)
    (hfull : ∀ᵐ x ∂μ, x ∈ K) :
    volume (K ∩ A) = volume A ∧
      μ = (volume (K ∩ A))⁻¹ • volume.restrict (K ∩ A) := by
  have hmass : μ = (volume A)⁻¹ • volume.restrict (K ∩ A) := by
    calc
      μ = μ.restrict K := (Measure.restrict_eq_self_of_ae_mem hfull).symm
      _ = (volume A)⁻¹ • volume.restrict (K ∩ A) := by
        rw [hμ,Measure.restrict_smul,Measure.restrict_restrict hK]
  have hprod : (volume A)⁻¹ * volume (K ∩ A) = 1 := by
    rw [hmass, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul] at hprob
    exact hprob
  have heq : volume (K ∩ A) = volume A := calc
    volume (K ∩ A) = (volume A * (volume A)⁻¹) * volume (K ∩ A) := by
      rw [ENNReal.mul_inv_cancel hp.ne' hf,one_mul]
    _ = volume A * ((volume A)⁻¹ * volume (K ∩ A)) := mul_assoc _ _ _
    _ = volume A := by rw [hprod,mul_one]
  exact ⟨heq, by rw [heq]; exact hmass⟩

/-- An absolutely continuous spectral probability concentrated on a
compact nowhere-dense set suffices; uniform density is literature. -/
theorem NDS_remote_of_DL_AC {d : ℕ} (hd : 2 ≤ d) (U : CX_DL_uniformity)
    (μ : Measure (X d)) (Λ K : Set (X d))
    (hK : IsCompact K) (hn : IsNowhereDense K)
    (ha : μ ≪ volume) (hfull : ∀ᵐ x ∂μ, x ∈ K)
    (hs : literatureSpectrum μ Λ) : RemoteEndpoint := by
  obtain ⟨A,hm,hp,hf,hμ⟩ := U d μ Λ ha hs
  obtain ⟨hv,hmass⟩ := NDS_uniform_carrier_inter hK.isClosed.measurableSet
    hp hf hμ hs.1 hfull
  have hp' : 0 < volume (K ∩ A) := by rwa [hv]
  have hf' : volume (K ∩ A) ≠ ⊤ := by rwa [hv]
  have hm' : MeasurableSet (K ∩ A) := hK.isClosed.measurableSet.inter hm
  have hs' := hs
  rw [hmass] at hs'
  exact ⟨d,hd,K ∩ A,hK.isBounded.subset inter_subset_left,hm',
    hn.mono inter_subset_left,hp',Λ,
    NDS_spectralPair_of_probability hm' hp' hf' hs'⟩

/-- Carrier obligation with uniform density removed, using Corollary 2.6
after the primary or tail spectrality theorem. -/
def DL_AC_carrier {d : ℕ} (D : DLHadamardTower d) (tail : ℕ → Measure (X d))
    (K : Set (X d)) : Prop :=
  DL_weakTailLaws D tail ∧ DL_noOverlap D tail ∧
  IsCompact (literatureSupport (tail 0)) ∧ IsCompact K ∧ IsNowhereDense K ∧
  tail 0 ≪ volume ∧ (∀ᵐ x ∂tail 0, x ∈ K)

theorem NDS_remote_from_DL_p_AC {d : ℕ} (hd : 2 ≤ d)
    (U : CX_DL_uniformity) (C : CX_DL_p)
    (D : DLHadamardTower d) (tail : ℕ → Measure (X d)) (K : Set (X d))
    (A : DL_AC_carrier D tail K) (F : DL_frameFloor D tail) : RemoteEndpoint := by
  obtain ⟨hw,ho,hc,hK,hn,ha,hfull⟩ := A
  exact NDS_remote_of_DL_AC hd U (tail 0) (DL_spectrumSet D) K hK hn ha hfull
    (C d D tail hw ho hc F)

theorem NDS_remote_from_DL_t_AC {d : ℕ} (hd : 2 ≤ d)
    (U : CX_DL_uniformity) (C : CX_DL_t)
    (D : DLHadamardTower d) (tail : ℕ → Measure (X d)) (K : Set (X d))
    (A : DL_AC_carrier D tail K) (F : DL_tailFloor D tail) : RemoteEndpoint := by
  obtain ⟨hw,ho,hc,hK,hn,ha,hfull⟩ := A
  exact NDS_remote_of_DL_AC hd U (tail 0) (DL_spectrumSet D) K hK hn ha hfull
    (C d D tail hw ho hc F)

#print axioms CX_DL_uniformity
#print axioms NDS_uniform_carrier_inter
#print axioms NDS_remote_of_DL_AC
#print axioms NDS_remote_from_DL_p_AC
#print axioms NDS_remote_from_DL_t_AC

end NowhereDenseSpectralNative
