import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Transfer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.FieldRows
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHClassDeficit.Spine.Transport

/-!
The completed relative function and the entire product agree up to a
nonzero analytic factor on Re s > 1/2. All positive heights are the same.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

open NumberField TheEndOfRH LanglandsAssembly WX02.ClassTest
open ClassDeficit (RelativeCompletion)

variable {H T : Type} [Field H] [NumberField H] [Field T] [NumberField T]
variable {N J : ℕ → ℕ} (D : RelativeCompletion H T)

theorem discrete : DiscreteHeights D.value :=
  discrete_of_entire D.entire (fun _ hs => D.object.nonzero hs)

theorem line_iff : (∀ s : ℂ, D.value s = 0 → s.re = (1:ℝ)/2) ↔ NoRight D.value := by
  constructor
  · intro h s hs hz
    exact hs.ne (h s hz).symm
  · intro h
    apply (D.object.completion.fe.reflectLeft D.object.completion.marks).iff_no_right.mpr
    exact fun s hs hr => h s hr hs

theorem finite_test_iff :
    SparseFloor (finiteSamples (contrast H T)) N J ↔
      SparseFloor (samples (contrast H T)) N J :=
  finite_floor_iff (hc := contrast_bound H T) (by positivity)

theorem inversion_finite (hi : Inversion D.value (samples (contrast H T))) :
    Inversion D.value (finiteSamples (contrast H T)) :=
  finite_inversion (hc := contrast_bound H T) (by positivity) hi

theorem relative_line (hi : Inversion D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (test : SparseFloor (finiteSamples (contrast H T)) N J) :
    ∀ s : ℂ, D.value s = 0 → s.re = (1:ℝ)/2 :=
  (line_iff D).mpr (noRight_of_sparse (discrete D) hi hN hJ (finite_test_iff.mp test))

/-- The factor data are required only on the common absolute-convergence
region. Continued factors can then be evaluated at common zeta zeros. -/
theorem relative_factors (hn : NoRight D.value) {m : ℕ} (L : Fin m → ℂ → ℂ)
    (entire : ∀ i, Differentiable ℂ (L i))
    (hr : ∀ s : ℂ, 1 < s.re →
      (∏ i, L i s) = dedekindZeta H s / dedekindZeta T s) :
    ∀ i, NoRight (L i) := by
  have hp : Differentiable ℂ (fun s => ∏ i, L i s) :=
    Differentiable.fun_finsetProd fun i _ => entire i
  have he := D.continued (fun s => ∏ i, L i s) (fun s _ => hp.analyticAt s) hr
  intro i s hs
  have hx : (∏ j, L j s) ≠ 0 := by
    intro hz
    apply hn s hs
    rw [he s hs, hz, mul_zero]
  exact Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)

theorem relative_field (hn : NoRight D.value) (G : GammaData)
    (shifts : ∀ i, 0 ≤ (G.shift i).re)
    (arch : ∀ s : ℂ, 1 < s.re → D.arch s = exponential G s * gammaProd G s)
    (base : DedekindFieldRH T) : DedekindFieldRH H := by
  obtain ⟨A⟩ := base.1
  let B := D.upper G shifts arch A
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION B ?_
  intro s hs hz
  rcases (D.upper_zero_iff G shifts arch A B s hs).mp hz with rel | old
  · exact (line_iff D).mpr hn s rel
  · exact base.2 A s hs old

/-- Zero exclusion for an entire product Q representing the quotient.
No value of a pointwise quotient is used inside the critical strip. -/
theorem product_iff (Q : ℂ → ℂ) (ha : Differentiable ℂ Q)
    (hr : ∀ s : ℂ, 1 < s.re → Q s = dedekindZeta H s / dedekindZeta T s) :
    NoRight Q ↔ NoRight D.value := by
  have he := D.continued Q (fun s _ => ha.analyticAt s) hr
  constructor
  · intro h s hs
    rw [he s hs]
    exact mul_ne_zero (D.nz s hs) (h s hs)
  · intro h s hs hz
    apply h s hs
    rw [he s hs, hz, mul_zero]

#print axioms discrete
#print axioms relative_line
#print axioms relative_field
#print axioms product_iff

end Secondgen.Admission.OddURH.RadialHeat

end
