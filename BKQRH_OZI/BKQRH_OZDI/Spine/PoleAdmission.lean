import BKQRH_OZDI.Spine.TwoCXAdmission
namespace BKQRH_OZDI.PoleAdmission
open FourierCertificate TwoCX

noncomputable def poleEnergy {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2

theorem poleEnergy_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (a : ι) :
    poleEnergy w (fun i => if i = a then 1 else 0) = w a := by
  classical
  unfold poleEnergy
  simp

theorem negative_weight_witness {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι) (ha : w a < 0) :
    ∃ x : ι → ℝ, poleEnergy w x < 0 := by
  classical
  exact ⟨fun i => if i = a then 1 else 0, by
    rw [poleEnergy_single]; exact ha⟩

theorem poleEnergy_nonneg_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) :
    (∀ x : ι → ℝ, 0 ≤ poleEnergy w x) ↔ ∀ i, 0 ≤ w i := by
  classical
  constructor
  · intro h i
    have hi := h (fun j => if j = i then 1 else 0)
    rwa [poleEnergy_single] at hi
  · intro hw x
    unfold poleEnergy
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

def PoleArithmeticTransport {Θ ι : Type*}
    (GR : Prop) (w : Θ → ι → ℝ) : Prop :=
  GR → ∀ P : Probe, P ≠ 0 → value P = 0 → ∃ θ i, w θ i < 0

def PoleSpectralTransport {Θ ι : Type*}
    (w : Θ → ι → ℝ) (L : Θ → ℂ → ℂ) : Prop :=
  ∀ θ i, w θ i < 0 → ∃ s, L θ s = 0 ∧ s.re ≠ 1 / 2

theorem emit {Θ ι : Type*} (GR : Prop)
    (w : Θ → ι → ℝ) (L : Θ → ℂ → ℂ)
    (hArithmetic : PoleArithmeticTransport GR w)
    (hSpectral : PoleSpectralTransport w L) :
    CX_HVR_ADMISSION GR L := by
  intro hGR P hP hz
  obtain ⟨θ, i, hi⟩ := hArithmetic hGR P hP hz
  obtain ⟨s, hs, hoff⟩ := hSpectral θ i hi
  exact ⟨θ, s, hs, hoff⟩

theorem conditional_OZDI {Θ ι : Type*} (GR : Prop)
    (w : Θ → ι → ℝ) (L : Θ → ℂ → ℂ)
    (hGR : GR) (hRH : RH_HVR L)
    (hArithmetic : PoleArithmeticTransport GR w)
    (hSpectral : PoleSpectralTransport w L) : OZDI.Statement :=
  TwoCX.conditional_OZDI GR L hGR hRH (emit GR w L hArithmetic hSpectral)

end BKQRH_OZDI.PoleAdmission
#print axioms BKQRH_OZDI.PoleAdmission.conditional_OZDI
