import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main

/-!
The split-prime estimate has only one use in the URH receiver. It
provides the zero law for every represented Dedekind continuation.
One cofinal family of zero laws has the same consequence under O01.
No prime estimate is inferred from this descent.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open SplitPNT Infrastructure TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

variable {T : Tower}

def StripLaw (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ D : DedekindContinuation K, ∀ s : ℂ, InCriticalStrip s →
    D.value s = 0 → s.re = (1:ℝ)/2

def CofinalLaw (T : Tower) : Prop :=
  UnboundedLevels (fun j => StripLaw (T.stage j).K)

/-- Continuations are quantified here. The literal conjecture also
supplies their existence. -/
theorem cofinalLaw_of_grh (T : Tower) (grh : GALOIS_DEDEKIND_RH) : CofinalLaw T := by
  intro J
  let j := max J 3
  exact ⟨j, le_max_left _ _, le_max_right _ _, (grh (T.stage j).K (T.stage j).gal).2⟩

theorem cofinalLaw_of_O02 (data : TowerBackground T)
    (prime : CX_PNT_SPLIT_FOURTH T) : CofinalLaw T := by
  intro J
  refine ⟨max J 3, le_max_left _ _, le_max_right _ _, ?_⟩
  intro D s hs hz
  exact represented_line data (fourth_levels prime) D s hs hz

/-- Choose one level after the embedding and quotient thresholds.
The transfer multiplies by a holomorphic factor and permits common
zeros. There is no quantitative estimate in this argument. -/
theorem stripLaw_of_cofinal (data : TowerBackground T) (good : CofinalLaw T)
    (K : Type) [Field K] [NumberField K] : StripLaw K := by
  intro D s hs hz
  by_cases hem : Embedded K
  · exact (Embedded.field hem).2 D s hs hz
  obtain ⟨A, tail⟩ := data K hem ⟨D⟩
  obtain ⟨B, covers⟩ := T.covers K
  obtain ⟨j, hj, _, law⟩ := good (max A B)
  obtain ⟨i⟩ := covers j ((le_max_right A B).trans hj)
  obtain ⟨⟨F⟩, fac⟩ := tail j ((le_max_left A B).trans hj) i
  exact law F.continuation s hs (transfer_of_factor fac D F.continuation hs hz)

/-- This equivalence keeps the existence clause of literal GRH explicit. -/
theorem grh_iff_continuations_and_cofinal (data : TowerBackground T) :
    GALOIS_DEDEKIND_RH ↔ O02.GaloisContinuations ∧ CofinalLaw T := by
  constructor
  · intro grh
    refine ⟨?_, cofinalLaw_of_grh T grh⟩
    intro K fld nf gal
    exact (grh K gal).1
  · rintro ⟨ex, good⟩ K fld nf gal
    letI : IsGalois ℚ K := gal
    exact ⟨ex K, stripLaw_of_cofinal data good K⟩

theorem literal_of_cofinal (data : TowerBackground T) (good : CofinalLaw T) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily := by
  intro L s hz
  change InCriticalStrip s ∧ L.val s = 0 at hz
  obtain ⟨K, f, nf, D, hD⟩ := L.property
  letI : Field K := f
  letI : NumberField K := nf
  apply stripLaw_of_cofinal data good K D s hz.1
  rw [hD]
  exact hz.2

theorem literal_of_galois_grh (data : TowerBackground T) (grh : GALOIS_DEDEKIND_RH) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily :=
  literal_of_cofinal data (cofinalLaw_of_grh T grh)

/-- The receiver works for any family datum. The only replaced
argument is the source of the literal Dedekind zero law. -/
theorem universal_of_galois_grh (F : RHFamilyData) (data : TowerBackground T)
    (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData F.grand) (h : Sector F.hecke F.grand)
    (f : Sector F.finiteHecke F.grand) (m : Sector F.motivic F.grand) :
    UNIVERSAL_RH (canonicalFamily F) :=
  universal_of_literal F (literal_of_galois_grh data grh) g h f m

end Secondgen.Admission.OddURH.O02Riesz

end
