import AHVR_AX10_FROZEN
import Mathlib.Data.Finset.Max

/-! E01 selects a leading coordinate. E02 fixes the signed moment ratio. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.AHVRDifferential

open AHVR.PrimeReconstruction

def IsLead (I : Finset Index) (a : Index) : Prop :=
  a ∈ I ∧ ∀ i ∈ I, a.1 < i.1 ∨ (a.1 = i.1 ∧ i.2 ≤ a.2)

theorem exists_lead (I : Finset Index) (hI : I.Nonempty) :
    ∃ a : Index, IsLead I a := by
  classical
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image I Prod.fst hI
  let J := I.filter (fun i => i.1 = j.1)
  have hJ : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image J Prod.snd hJ
  obtain ⟨haI, haj⟩ := Finset.mem_filter.mp ha
  refine ⟨a, haI, ?_⟩
  intro i hi
  have heq : a.1 = j.1 := haj
  have hle : a.1 ≤ i.1 := heq.le.trans (hjmin i hi)
  rcases hle.eq_or_lt with he | hlt
  · exact Or.inr ⟨he, hamax i (Finset.mem_filter.mpr ⟨hi, he.symm.trans heq⟩)⟩
  · exact Or.inl hlt

def exponent (i : Index) : ℕ := 2 * i.1 + 3

def scale (a : Index) (x : ℝ) : ℂ :=
  (x : ℂ) ^ exponent a / (-(Real.log x : ℂ)) ^ a.2

def atom (i : Index) (x : ℝ) : ℂ :=
  (-(Real.log x : ℂ)) ^ i.2 / (x : ℂ) ^ exponent i

def moment (j : ℕ) (s : ℕ) : ℂ :=
  primePowerMoment (1 : DirichletCharacter ℂ 1) j (s : ℂ)

def logArg (n : ℕ) : ℝ := Real.log (n : ℝ)

def mass (a : Index) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (logArg n) ^ a.2 / (n : ℝ) ^ exponent a

def reading (P : Poly) (a : Index) (n : ℕ) : ℂ :=
  ∑ i ∈ P.vars, gradient P i * (scale a (n : ℝ) * atom i (n : ℝ))

/-- Compensate for the provider's positive powers of log. -/
def numerator (P : Poly) (a : Index) (N : ℕ) : ℂ :=
  ∑ i ∈ P.vars, (gradient P i * (-1 : ℂ) ^ (a.2 + i.2)) *
    moment (N + i.2) (exponent i)

def denominator (a : Index) (N : ℕ) : ℂ :=
  moment (N + a.2) (exponent a)

def ratio (P : Poly) (a : Index) (N : ℕ) : ℂ :=
  numerator P a N / denominator a N

end Secondgen.Admission.AHVRDifferential
end
