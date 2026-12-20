import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Rational
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Translated
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Scope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Receiver
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Sharpness

/-!
R03. The rational and translated character sectors are proved for actual
functions. The selected conclusions keep their original family labels.
Only unrecognized rows require new degree-one comparisons.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms Infrastructure SplitPNT

/-- The rational model is the zero-shift part of the translated one.
No new match between an arbitrary family and the rationals is assumed. -/
theorem rational_to_translated {H : StripLFamily} (p : O04.GL1Model H rational) :
    O04.GL1Model H translated := by
  intro L
  obtain ⟨d,hd⟩ := (rational_model_iff H).mp p L
  refine ⟨(), ⟨(d, 0), rfl⟩, ?_⟩
  change WX01.OmitsFactors (H.value L) (fun s => d.value (WX01.twistPoint 0 s))
  simpa only [WX01.twistPoint, Complex.ofReal_zero, zero_mul, add_zero] using hd

theorem common_models (q : ℕ) [NeZero q] :
    O04.GL1Model WX01.twistedCharacters translated ∧
    O04.GL1Model (characterFamily q) translated :=
  ⟨translated_model, rational_to_translated (character_model q)⟩

theorem concrete_pair (G : LanglandsFamily) (q : ℕ) [NeZero q] :
    Sector WX01.twistedCharacters G ∧ Sector (characterFamily q) G :=
  O04.hecke_pair (common_models q).1 (common_models q).2 translated_gl1

/-- Agreement along any set accumulating inside the strip suffices for
a product of translates. Each character may already be imprimitive.
The translated principal poles remain outside the open strip. -/
theorem presented_of_samples {H : StripLFamily} (L : H.Object) {n : ℕ}
    (T : Fin n → WX01.DirichletTwist)
    (h : WX03.StripMatch (H.value L) (fun s => ∏ i, (T i).value s)) :
    Presented (H.value L) := by
  obtain ⟨z, hz, he⟩ := h
  have ho : IsOpen {s : ℂ | InCriticalStrip s} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hc : IsPreconnected {s : ℂ | InCriticalStrip s} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hp : DifferentiableOn ℂ (fun s => ∏ i, (T i).value s)
      {s | InCriticalStrip s} :=
    DifferentiableOn.fun_finsetProd fun i _ => WX01.twistedCharacters.holomorphic (T i)
  refine ⟨n, T, WX01.OmitsFactors.of_eq ?_⟩
  intro s hs
  exact ((H.holomorphic L).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hp.analyticOnNhd ho) hc hz he (show s ∈ {s : ℂ | InCriticalStrip s} from hs)

theorem primitive_class_field (G : LanglandsFamily) :
    Sector WX03.Cyclotomic.primitiveSector G :=
  O04.sector_of_class_field WX03.Cyclotomic.primitiveProduct

theorem empty_of_presented {H : StripLFamily} (p : ∀ L, Presented (H.value L)) :
    IsEmpty (remainder H).Object := by
  constructor
  intro L
  change {L : H.Object // ¬ Presented (H.value L)} at L
  exact L.property (p L.val)

theorem no_twists_remaining : IsEmpty (remainder WX01.twistedCharacters).Object :=
  empty_of_presented (H := WX01.twistedCharacters) presented_twist

theorem no_characters_remaining (q : ℕ) [NeZero q] :
    IsEmpty (remainder (characterFamily q)).Object :=
  empty_of_presented (H := characterFamily q) (fun L =>
    presented_of_rational (H := characterFamily q) (L := L)
      ((rational_model_iff (characterFamily q)).mp (character_model q) L))

/-- The two rows modulo five illustrate a genuine product case. -/
theorem paired_five (e : Fin 2 × Fin 2 ≃ WX03.Pairs.G) :
    IsEmpty (remainder (WX03.Pairs.family e)).Object ∧
    ¬ Nonempty (WX03.DirichletModel (WX03.Pairs.family e)) :=
  ⟨empty_of_presented (H := WX03.Pairs.family e)
    (presented_of_blocks (WX03.Pairs.model e)), WX03.Pairs.no_single_model e⟩

theorem off_line_survives : ¬ Presented (Scope.bad.value ()) := by
  intro hit
  have h := hit.line (s := (1 : ℂ)/4) Scope.bad_mark.1 Scope.bad_mark.2
  norm_num at h

theorem bad_remainder_nonempty : Nonempty (remainder Scope.bad).Object :=
  ⟨⟨(), off_line_survives⟩⟩

variable {T : Tower} {U : GrandRHArithmeticSkeleton.AutomorphicUniverse} {M : StripLFamily}

theorem O04_of_remainder (h : O04.GL1Model (remainder selectedFamilies.hecke) U)
    (cx : O04.GL1_GRH U) : Sector selectedFamilies.hecke selectedFamilies.grand :=
  sector_of_remainder selectedFamilies.grand h cx

theorem O05_of_remainder (f : O04.GL1Model (remainder selectedFamilies.finiteHecke) U)
    (cx : O04.GL1_GRH U) : Sector selectedFamilies.finiteHecke selectedFamilies.grand :=
  sector_of_remainder selectedFamilies.grand f cx

theorem URH_iff_remainders (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily)
    (g : GrandData selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal ↔
      (remainder selectedFamilies.hecke).RH ∧ (remainder selectedFamilies.finiteHecke).RH :=
  canonical_iff_remainders selectedFamilies hd g m

/-- An arithmetic presentation of every selected row would settle both
Hecke sectors outright. The hypotheses here are value identities. -/
theorem URH_of_presented_hecke
    (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily)
    (g : GrandData selectedFamilies.grand)
    (h : ∀ L, Presented (selectedFamilies.hecke.value L))
    (f : ∀ L, Presented (selectedFamilies.finiteHecke.value L))
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  universal_of_literal selectedFamilies hd g
    (sector_of_presented (H := selectedFamilies.hecke) selectedFamilies.grand h)
    (sector_of_presented (H := selectedFamilies.finiteHecke) selectedFamilies.grand f) m

theorem URH_of_six_remainders (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand)
    (h : O04.GL1Model (remainder selectedFamilies.hecke) U)
    (f : O04.GL1Model (remainder selectedFamilies.finiteHecke) U)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) (cx : O04.GL1_GRH U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data prime g (O04_of_remainder h cx) (O05_of_remainder f cx) m

theorem URH_of_cofinal_remainders
    (factors : O01.TailFactors T) (models : O01.CofinalMatches T U)
    (grand : O03.ResidualProducts selectedFamilies.grand U)
    (h : O04.GL1Model (remainder selectedFamilies.hecke) U)
    (f : O04.GL1Model (remainder selectedFamilies.finiteHecke) U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  canonical_of_cofinal selectedFamilies factors models grand h f motivic products cx

#print axioms rational_grand
#print axioms rational_model_iff
#print axioms primitive_model
#print axioms character_omission
#print axioms character_model
#print axioms rational_sector
#print axioms character_sector
#print axioms rational_fixed_cover
#print axioms translatedCoeff_norm
#print axioms translatedCoeff_power
#print axioms translate_omissions
#print axioms primitive_twist_model
#print axioms translated_degree
#print axioms translated_grand
#print axioms translated_gl1
#print axioms translated_model
#print axioms translated_sector
#print axioms Presented.line
#print axioms presented_single
#print axioms presented_twist
#print axioms presented_of_rational
#print axioms presented_of_blocks
#print axioms line_iff_remainder
#print axioms line_of_presented
#print axioms sector_of_presented
#print axioms remainder_model_iff
#print axioms restrict_model
#print axioms sector_of_remainder
#print axioms hecke_pair_of_remainders
#print axioms sector_iff_remainder
#print axioms canonical_iff_remainders
#print axioms canonical_of_six
#print axioms canonical_of_cofinal
#print axioms Scope.bad_mark
#print axioms Scope.bad_not_rh
#print axioms Scope.bad_no_gl1
#print axioms Scope.replace_hecke
#print axioms Scope.replace_finite_hecke
#print axioms twist_zero_iff
#print axioms twist_cover_iff_line
#print axioms twist_model_hits_line
#print axioms weaker_model_of_missed_point
#print axioms primitive_misses_point
#print axioms single_grand
#print axioms strict_for_single
#print axioms rational_to_translated
#print axioms common_models
#print axioms concrete_pair
#print axioms presented_of_samples
#print axioms primitive_class_field
#print axioms empty_of_presented
#print axioms no_twists_remaining
#print axioms no_characters_remaining
#print axioms paired_five
#print axioms off_line_survives
#print axioms bad_remainder_nonempty
#print axioms O04_of_remainder
#print axioms O05_of_remainder
#print axioms URH_iff_remainders
#print axioms URH_of_presented_hecke
#print axioms URH_of_six_remainders
#print axioms URH_of_cofinal_remainders

end Secondgen.Admission.OddURH.R03

end
