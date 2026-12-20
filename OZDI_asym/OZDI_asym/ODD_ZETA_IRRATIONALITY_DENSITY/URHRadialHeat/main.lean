import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.ContourBound
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Routes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Checks

/-!
# Four-dimensional radial heat test for the relative field route

The finite reading, the real-axis kernel transform and the sparse
inference are separated from the contour-shift and arithmetic inputs.
No new assumption is declared globally.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

open NumberField TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly
open ClassDeficit (RelativeCompletion)
open Infrastructure (GrandData Sector)

variable {H T : Type} [Field H] [NumberField H] [Field T] [NumberField T]
variable {N J : ℕ → ℕ} (D : RelativeCompletion H T)

/-- The forward implication of the arithmetic criterion. There is no
Chebotarev, central multiplicity or square-bias premise in this direction. -/
theorem finite_heat_no_right (inv : Inversion D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (test : SparseFloor (finiteSamples (contrast H T)) N J) :
    NoRight D.value :=
  noRight_of_sparse (discrete D) (inversion_finite D inv) hN hJ test

/-- An entire product is identified only in the Euler region. -/
theorem finite_heat_product (inv : Inversion D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (test : SparseFloor (finiteSamples (contrast H T)) N J)
    (Q : ℂ → ℂ) (ha : Differentiable ℂ Q)
    (hr : ∀ s : ℂ, 1 < s.re → Q s = dedekindZeta H s / dedekindZeta T s) :
    NoRight Q :=
  (product_iff D Q ha hr).mpr (finite_heat_no_right D inv hN hJ test)

/-- The asymptotic in §103 is needed here only through its limiting value.
The arithmetic identification of m₀ and ν belongs to that input. -/
theorem finite_heat_criteria (inv : Inversion D.value (samples (contrast H T)))
    (m₀ : ℕ) (ν : ℝ)
    (bias : NoRight D.value → Tendsto (samples (contrast H T)) atTop (𝓝 (-(m₀ : ℝ) - ν/2)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    (NoRight D.value ↔ SparseFloor (finiteSamples (contrast H T)) N J) ∧
    (NoRight D.value ↔ Tendsto (fun l =>
      blockScore (finiteSamples (contrast H T)) (N l) (J l)) atTop (𝓝 0)) ∧
    (NoRight D.value ↔ Tendsto (finiteSamples (contrast H T)) atTop (𝓝 (-(m₀ : ℝ) - ν/2))) :=
  criteria (discrete D) (inversion_finite D inv)
    (fun h => finite_limit (hc := contrast_bound H T) (by positivity) (bias h)) hN hJ

/-- Specialization of the fieldwise induction to the existing selected family.
The other sectors and field coverage remain explicit hypotheses. -/
theorem selected (fields : Coverage)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  Infrastructure.of_fields selectedFamilies (all_fields fields) g h f m


/-- The more concrete contour formulation gives the complete rate formula
including the zero-height case. The order and location of each summand
are fixed by the same completed quotient. -/
theorem finite_heat_rate (hc : Contour D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    ∃ β : ℝ, IsGreatest (heights D.value) β ∧
      Tendsto (fun l => blockScore (finiteSamples (contrast H T)) (N l) (J l))
        atTop (𝓝 β) :=
  (finite_contour (hc := contrast_bound H T) (by positivity) hc).rate D.entire
    (fun _ hs => D.object.nonzero hs) hN hJ

theorem finite_heat_zero_rate_iff (hc : Contour D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    NoRight D.value ↔ Tendsto (fun l =>
      blockScore (finiteSamples (contrast H T)) (N l) (J l)) atTop (𝓝 0) := by
  obtain ⟨β, hβ, ht⟩ := finite_heat_rate D hc hN hJ
  rw [← zero_top_iff]
  constructor
  · intro h
    rwa [hβ.unique h] at ht
  · intro h
    rwa [tendsto_nhds_unique ht h] at hβ

/-- The arithmetic lower bound and the contour estimate enter separately.
No enumeration, leading frequency, number of terms or height is input. -/
theorem finite_heat_line (shift : ContourBound D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (test : SparseFloor (finiteSamples (contrast H T)) N J) :
    ∀ s : ℂ, D.value s = 0 → s.re = (1:ℝ)/2 := by
  have hc := shift.contour D.entire (fun _ hs => D.object.nonzero hs)
  exact relative_line D (hc.inversion D.entire D.object.at_three) hN hJ test

#print axioms finite_heat_line
#print axioms finite_heat_no_right
#print axioms finite_heat_product
#print axioms finite_heat_criteria
#print axioms finite_heat_rate
#print axioms finite_heat_zero_rate_iff
#print axioms selected

end Secondgen.Admission.OddURH.RadialHeat

end
