import TheEndOfRH.LiteratureRH.Descent.DedekindPole
import TheEndOfRH.LiteratureRH.Descent.ProviderRH10

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.SelectedPoleRows
open Filter CanonicalProviders TheEndOfRH.RHAxioms
open scoped Topology

/-- Only the leading term at 1 is prescribed. There is no distinguished label. -/
structure Row (H : StripLFamily) where
  count : ℕ
  factor : Fin count → H.Object
  unit : ℂ → ℂ
  continuous : ContinuousAt unit 1
  residue : Tendsto (fun x : ℝ => ((x : ℂ) - 1) *
      (unit x * ∏ i, H.value (factor i) x)) (𝓝[>] (1 : ℝ)) (𝓝 1)

variable {H : StripLFamily}

theorem singular (P : Row H) :
    ∃ i, ¬ ContinuousAt (H.value (P.factor i)) 1 := by
  by_contra! h
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt :
      ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Set.Ioi 1) 1).tendsto
  have hp : Tendsto (fun x : ℝ => ∏ i, H.value (P.factor i) x)
      (𝓝[>] (1 : ℝ)) (𝓝 (∏ i, H.value (P.factor i) 1)) :=
    tendsto_finsetProd _ fun i _ => (h i).tendsto.comp ht
  have hz : Tendsto (fun x : ℝ => ((x : ℂ) - 1) *
      (P.unit x * ∏ i, H.value (P.factor i) x)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_mul] using
      (ht.sub_const (1 : ℂ)).mul ((P.continuous.tendsto.comp ht).mul hp)
  exact one_ne_zero (tendsto_nhds_unique P.residue hz)

theorem heckeGrand (F : RHFamilyData) (P : Row F.hecke)
    (lift : ∀ i, ¬ ContinuousAt (F.hecke.value (P.factor i)) 1 → F.grand.Datum)
    (hu : UNIVERSAL_RH (root F)) : CX_RH10 F.hecke ∧ CX_RH18 F.grand := by
  obtain ⟨i, hi⟩ := singular P
  exact ⟨URH_to_CX_RH10 ((general_iff F).2 ⟨P.factor i⟩) hu,
    URH_to_CX_RH18 (grand F) ⟨lift i hi⟩ hu⟩

theorem selected (P : Row selectedFamilies.hecke)
    (toGrand : ∀ i, ¬ ContinuousAt (selectedFamilies.hecke.value (P.factor i)) 1 →
      selectedFamilies.grand.Datum)
    (toFinite : ∀ i, ¬ ContinuousAt (selectedFamilies.hecke.value (P.factor i)) 1 →
      selectedFamilies.finiteHecke.Object)
    (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH06 selectedFamilies.finiteHecke ∧ CX_RH10 selectedFamilies.hecke ∧
    CX_RH18 selectedFamilies.grand := by
  obtain ⟨i, hi⟩ := singular P
  exact ⟨URH_to_CX_RH06 ((finite_iff selectedFamilies).2 ⟨toFinite i hi⟩) hu,
    heckeGrand selectedFamilies P toGrand hu⟩

/-- The row is constructed on the actual conductor-one Dirichlet sector.
No identification with the selected carriers is inferred. -/
def rational : Row ProviderRH10.family where
  count := 1
  factor := fun _ => ProviderRH10.levelOne
  unit := fun _ => 1
  continuous := continuousAt_const
  residue := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.continuousWithinAt :
          ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Set.Ioi 1) 1).tendsto
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change (x : ℂ) ≠ 1
        exact_mod_cast (show 1 < x from hx).ne'
    have hval : ProviderRH10.family.value ProviderRH10.levelOne = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))
    simpa [hval, Function.comp_def] using riemannZeta_residue_one.comp ht

#print axioms singular
#print axioms heckeGrand
#print axioms selected
#print axioms rational
end TheEndOfRH.LiteratureRH.Descent.SelectedPoleRows
