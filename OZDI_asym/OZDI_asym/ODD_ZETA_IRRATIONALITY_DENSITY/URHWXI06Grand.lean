import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Transfer

/-!
# WX-I06. The selected Grand arithmetic image in revision 4

The direct route only uses marked-zero reflection. The separate replay
to WX-06 accepts a full readout if one has been constructed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

variable {S T : AutomorphicData}

/-- Convert the sparse test back to the exact radius contract in section 28. -/
theorem imageEstimate_iff_radiusBounds (S : AutomorphicData) (I : Set S.Datum) :
    ImageEstimate S I ↔
      ∀ d ∈ residualImage S I, RadiusBounds radius (finitePrimeLaguerre S d) := by
  constructor
  · intro test d hd
    exact (logEnergy_iff_radii reciprocal_radii _).mp
      ((sparseEnergy_iff _).mp (test d hd))
  · intro bounds d hd
    exact (sparseEnergy_iff _).mpr
      ((logEnergy_iff_radii reciprocal_radii _).mpr (bounds d hd))

/-- The active WX-I06 contract. Its fields remain arithmetic obligations. -/
structure GrandImage where
  model : AutomorphicData
  indices : Set model.Datum
  image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) model indices
  inputs : PrimeCayleyContinuationInputs model
  bounds : ∀ d ∈ residualImage model indices,
    RadiusBounds radius (finitePrimeLaguerre model d)

/-- The set is the range of the supplied encoding. Duplicate encodings
are allowed. Only right-hand marks have to be preserved. -/
def GrandImage.of_range (P : PrimeCayleyContinuationInputs S)
    (encode : selectedFamilies.grand.Datum → S.Datum)
    (preserve : ∀ g s, selectedFamilies.grand.nontrivialZero g s → 1/2 < s.re →
      NontrivialZero S (encode g) s)
    (energy : ∀ g, ¬ (RegularRight (S.standardL (encode g)) ∧
        AfterRemoval (S.standardL (encode g))) →
      SparseEnergy (finitePrimeLaguerre S (encode g))) : GrandImage where
  model := S
  indices := Set.range encode
  image := by
    intro g s hs hp
    exact ⟨encode g, ⟨g, rfl⟩, s, preserve g s hs hp, hp⟩
  inputs := P
  bounds := by
    apply (imageEstimate_iff_radiusBounds S (Set.range encode)).mp
    intro d hd
    obtain ⟨⟨g, rfl⟩, hbad⟩ := hd
    exact energy g hbad

/-- A local Cayley identity supplies the right-zero preservation field. -/
def GrandImage.of_diskMatch (P : PrimeCayleyContinuationInputs S)
    (encode : selectedFamilies.grand.Datum → S.Datum)
    (matchesG : ∀ g, DiskMatch (selectedFamilies.grand.nontrivialZero g) S (encode g))
    (energy : ∀ g, ¬ (RegularRight (S.standardL (encode g)) ∧
        AfterRemoval (S.standardL (encode g))) →
      SparseEnergy (finitePrimeLaguerre S (encode g))) : GrandImage :=
  GrandImage.of_range P encode
    (fun g _ hs hp => zero_of_diskMatch P (matchesG g) hs hp) energy

/-- The right-zero exclusion already follows from WX-I06 alone. -/
theorem GrandImage.no_right (G : GrandImage) (g : selectedFamilies.grand.Datum)
    (s : ℂ) (hs : selectedFamilies.grand.nontrivialZero g s) : ¬ 1/2 < s.re := by
  intro hp
  obtain ⟨d, hd, t, ht, hr⟩ := restrict_image (G.image g) s hs hp
  have h := (imageEstimate_iff_radiusBounds G.model G.indices).mpr G.bounds d hd
  exact rightZeroFreeAt_of_taylorBound G.model d G.inputs.taylorObstruction
    ((sparseEnergy_iff_taylor G.inputs.exponentialTail d).mp h) t ht hr

/-- The only additional input for the Grand line law is WX-I04. -/
theorem GrandImage.line (G : GrandImage)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g)) :
    ∀ g s, selectedFamilies.grand.nontrivialZero g s → s.re = (1:ℝ)/2 :=
  fun g => (rhoG g).iff_no_right.mpr (G.no_right g)

/-- Optional replay of the retained WX-06 endpoint on the actual WX-04 sequences. -/
theorem GrandImage.budget (G : GrandImage)
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g)) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  fun g => (h4 g).sparse_iff_no_right.mpr (G.no_right g)

/-- BX-13 on both sectors at the current root. The remaining coverage,
reflection and motivic image inputs are explicit. -/
theorem selected_urh_with_grand_image (C : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (G : GrandImage) {J : Set T.Datum}
    (mImage : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m) T J)
    (mp : PrimeCayleyContinuationInputs T)
    (mEnergy : ∀ d ∈ residualImage T J, RadiusBounds radius (finitePrimeLaguerre T d)) :
    UNIVERSAL_RH selectedUniversal :=
  selected_urh_of_images C rhoG rhoM
    (fun g => restrict_image (G.image g)) (fun m => restrict_image (mImage m))
    G.inputs mp reciprocal_radii reciprocal_radii G.bounds mEnergy

end Secondgen.Admission.OddURH.WX06

end
