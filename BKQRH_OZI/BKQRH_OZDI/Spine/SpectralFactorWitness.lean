import BKQRH_OZDI.Spine.PoleAdmission
namespace BKQRH_OZDI.PoleAdmission
open FourierCertificate TwoCX

noncomputable def spectralFactor (l : ℝ) (s : ℂ) : ℂ :=
  1 + (l : ℂ) * (s - 1 / 2)^2

theorem negative_eigenvalue_witness (l : ℝ) (hl : l < 0) :
    ∃ s : ℂ, spectralFactor l s = 0 ∧ s.re ≠ 1 / 2 := by
  let r : ℝ := Real.sqrt (-1 / l)
  have hp : 0 < -1 / l := div_pos_of_neg_of_neg (by norm_num) hl
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hr2 : r^2 = -1 / l := Real.sq_sqrt hp.le
  have hm : l * r^2 = -1 := by
    rw [hr2]
    field_simp [ne_of_lt hl]
  have hc : (l : ℂ) * (r : ℂ)^2 = -1 := by exact_mod_cast hm
  refine ⟨1 / 2 + (r : ℂ), ?_, ?_⟩
  · unfold spectralFactor
    have he : (1 / 2 + (r : ℂ)) - 1 / 2 = (r : ℂ) := by ring
    rw [he, hc]
    norm_num
  · simp [Complex.add_re]
    linarith

theorem factor_zero_emits {ι : Type*} [Fintype ι]
    (l : ι → ℝ) (C : ℂ) (L : ℂ → ℂ)
    (hFactor : ∀ s, L s = C * ∏ i, spectralFactor (l i) s)
    (i : ι) (hi : l i < 0) :
    ∃ s, L s = 0 ∧ s.re ≠ 1 / 2 := by
  classical
  obtain ⟨s, hs, hoff⟩ := negative_eigenvalue_witness (l i) hi
  refine ⟨s, ?_, hoff⟩
  rw [hFactor]
  have hp : (∏ j, spectralFactor (l j) s) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hs
  rw [hp, mul_zero]

theorem spectral_transport_of_factorization {Θ ι κ : Type*} [Fintype κ]
    (w : Θ → ι → ℝ) (l : Θ → κ → ℝ)
    (C : Θ → ℂ) (L : Θ → ℂ → ℂ)
    (hInertia : ∀ θ i, w θ i < 0 → ∃ j, l θ j < 0)
    (hFactor : ∀ θ s, L θ s = C θ * ∏ j, spectralFactor (l θ j) s) :
    PoleSpectralTransport w L := by
  intro θ i hi
  obtain ⟨j, hj⟩ := hInertia θ i hi
  exact factor_zero_emits (l θ) (C θ) (L θ) (hFactor θ) j hj

end BKQRH_OZDI.PoleAdmission
#print axioms BKQRH_OZDI.PoleAdmission.spectral_transport_of_factorization
