import BKQRH_OZDI.Spine.Transport
namespace BKQRH_OZDI.FourierCertificate
open BKQ BKQ.RHRamanujan
noncomputable section

def energy {ι : Type*} (S : Finset ι) (R : ι → ℂ) : ℝ :=
  ∑ i ∈ S, ‖R i‖ ^ 2

theorem excludes_resonance {ι : Type*} (S : Finset ι)
    (R : ι → ℂ) (i : ι) (hi : i ∈ S)
    (hSmall : energy S R < 1) : R i ≠ 1 := by
  classical
  intro h
  have hb := Finset.single_le_sum
    (f := fun j => ‖R j‖ ^ 2)
    (fun j _ => sq_nonneg ‖R j‖) hi
  have hOne : 1 ≤ energy S R := by
    simpa [energy, h] using hb
  exact (not_lt_of_ge hOne) hSmall

def mean (a : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * a)) / (N : ℂ)

theorem mean_zero (N : ℕ) (hN : N ≠ 0) : mean 0 N = 1 := by
  simp [mean, hN]

abbrev Probe := MvPolynomial (ℕ × ℕ) ℚ
def value (P : Probe) : ℂ := MvPolynomial.aeval OZDI.jet P

-- A positive integer frequency divisor avoids spurious integer resonances.
def CX_FINITE_FOURIER : Prop :=
  CX_BKQRH → ∀ S : Finset Probe, (∀ P ∈ S, P ≠ 0) →
    ∃ K N : ℕ, K ≠ 0 ∧ N ≠ 0 ∧
      energy S (fun P => mean (value P / (K : ℂ)) N) < 1

theorem probe_nonvanishing (hBK : CX_BKQRH)
    (hCX : CX_FINITE_FOURIER) (P : Probe) (hP : P ≠ 0) :
    value P ≠ 0 := by
  classical
  obtain ⟨K, hK, N, hN, hSmall⟩ := hCX hBK {P} (by
    intro Q hQ
    have he : Q = P := Finset.mem_singleton.mp hQ
    simpa [he] using hP)
  intro hz
  have hn := excludes_resonance {P} (fun Q => mean (value Q / (K : ℂ)) N)
    P (Finset.mem_singleton_self P) hSmall
  exact hn (by rw [hz, zero_div]; exact mean_zero N hN)

theorem conditional_OZDI (hBK : CX_BKQRH)
    (hCX : CX_FINITE_FOURIER) : OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q h
  by_contra hn
  have hz : value (P - Q) = 0 := by
    unfold value
    rw [map_sub, h, sub_self]
  exact probe_nonvanishing hBK hCX (P - Q) (sub_ne_zero.mpr hn) hz

end
end BKQRH_OZDI.FourierCertificate
#print axioms BKQRH_OZDI.FourierCertificate.conditional_OZDI
