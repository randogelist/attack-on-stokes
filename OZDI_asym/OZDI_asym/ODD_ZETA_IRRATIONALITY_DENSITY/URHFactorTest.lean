import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHNormalization
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrimeTest

/-!
# An arithmetic comparison at the completion factor

No logarithmic derivative of the full completed function occurs in this
test. Each member can use its own strict slack and its own odd anchors.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly
open LanglandsAssembly.PLSIAxiomatic
open scoped Topology

def FactorBound (f : ℂ → ℂ) (p : ℕ → TestFunction → ℝ) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∃ᶠ j in atTop, ∃ N : ℕ, ∃ᶠ X in atTop,
    oddAnchor j * (factorTerm f j - p X (oddTest j N)) ≤ c

theorem FactorBound.prime {D : PoissonLelong.Datum} (A : Factorization D)
    (dec : ∀ j, ResolventDecomposition D (oddAnchor j))
    {p : ℕ → TestFunction → ℝ} (h : FactorBound A.factor p) : PrimeBound D p := by
  obtain ⟨c,hc,h⟩ := h
  have he : ∀ᶠ j in atTop, oddAnchor j *
      (fullResolvent D (oddAnchor j) - factorTerm A.factor j) < 1-c :=
    (A.approx dec).eventually (Iio_mem_nhds (sub_pos.mpr hc))
  refine (h.and_eventually he).mono ?_
  rintro j ⟨⟨N,hN⟩,hj⟩
  refine ⟨N,hN.mono ?_⟩
  intro X hx
  linarith only [hx,hj]

variable {ι : Type} {Z : ι → ℂ → Prop}

theorem OddReconstruction.iff_factor (W : OddReconstruction Z) (i : ι)
    (A : Factorization (W.adapter.data i)) :
    (∀ s, Z i s → s.re = (1:ℝ)/2) ↔ FactorBound A.factor (W.prime i) := by
  refine ⟨?_, fun h => (W.iff_prime i).mpr (h.prime A (W.decomposition i))⟩
  intro h
  let D := W.adapter.data i
  let M := movingReadout W.adapter i oddAnchor_grows (W.decomposition i)
  have he : ∀ᶠ j in atTop, -(1/2:ℝ) < oddAnchor j *
      (fullResolvent D (oddAnchor j) - factorTerm A.factor j) :=
    (A.approx (W.decomposition i)).eventually (Ioi_mem_nhds (by norm_num))
  refine ⟨1/2, by norm_num, (he.mono ?_).frequently⟩
  intro j hj
  have hz : axisKernel (oddAnchor j) =ᵐ[M.divisor] (fun _ => 0) := by
    filter_upwards [M.support] with p hp
    obtain ⟨s,hs,eq⟩ := hp
    simp [axisKernel,eq,h s hs]
  have hzero : fullResolvent D (oddAnchor j) - criticalResolvent D (oddAnchor j) = 0 :=
    (M.gap j).trans ((integral_congr_ae hz).trans (by simp))
  have hl : oddAnchor j * (factorTerm A.factor j - criticalResolvent D (oddAnchor j)) < 1/2 := by
    rw [← sub_eq_zero.mp hzero]
    linarith only [hj]
  have ht : Tendsto (fun N => oddAnchor j *
      (factorTerm A.factor j - testIntegral D j N)) atTop
      (𝓝 (oddAnchor j * (factorTerm A.factor j - criticalResolvent D (oddAnchor j)))) :=
    (tendsto_const_nhds.sub (testIntegral_tendsto (W.decomposition i j))).const_mul _
  obtain ⟨N,hN⟩ := (ht.eventually (Iio_mem_nhds hl)).exists
  have hp : Tendsto (fun X => oddAnchor j *
      (factorTerm A.factor j - W.prime i X (oddTest j N))) atTop
      (𝓝 (oddAnchor j * (factorTerm A.factor j - testIntegral D j N))) :=
    (tendsto_const_nhds.sub (W.limit i j N)).const_mul _
  exact ⟨N,((hp.eventually (Iio_mem_nhds hN)).mono fun _ hx => le_of_lt hx).frequently⟩

#print axioms FactorBound.prime
#print axioms OddReconstruction.iff_factor

end Secondgen.Admission.OddURH

end
