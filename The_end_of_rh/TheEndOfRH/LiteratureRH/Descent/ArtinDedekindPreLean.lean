import TheEndOfRH.LiteratureRH.Descent.ArtinNativePair
import TheEndOfRH.LiteratureRH.Descent.DedekindSignedProducts
import TheEndOfRH.LiteratureRH.Descent.ArtinSignedProducts
import TheEndOfRH.LiteratureRH.Descent.DirichletAllLevels
import TheEndOfRH.LiteratureRH.Descent.DirichletProductTransfer
import TheEndOfRH.LiteratureRH.Descent.ArtinVariation
import Mathlib.NumberTheory.LSeries.Injectivity

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinDedekindPreLean
open Filter CanonicalProviders ProviderRH08Dirichlet

theorem variesAbove {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (R : ℝ) :
    ∃ x : ℝ, max 1 R < x ∧ DirichletCharacter.LFunction χ x ≠ 1 := by
  by_contra! h
  let f : ℕ → ℂ := fun n => χ n
  have hf : LSeries.abscissaOfAbsConv f < ⊤ := by
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ?_) (by simp)
    exact ⟨1, fun n _ => χ.norm_le_one n⟩
  have hd : LSeries.abscissaOfAbsConv LSeries.delta < ⊤ := by
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ?_) (by simp)
    refine ⟨1, ?_⟩
    intro n _
    by_cases hn : n = 1 <;> simp [LSeries.delta, hn]
  have he : (fun x : ℝ => LSeries f x) =ᶠ[atTop] fun x => LSeries LSeries.delta x := by
    filter_upwards [eventually_gt_atTop (max 1 R)] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    rw [LSeries_delta, Pi.one_apply]
    exact (DirichletCharacter.LFunction_eq_LSeries χ (s := x) (by simpa using hx1)).symm.trans
      (h x hx)
  have hc := LSeries.eq_of_LSeries_eventually_eq hf hd he (n := q + 1) (Nat.succ_ne_zero q)
  have hq : q + 1 ≠ 1 := by
    have hq0 := NeZero.ne q
    omega
  have hdq : LSeries.delta (q + 1) = 0 := by
    unfold LSeries.delta
    rw [if_neg hq]
  rw [hdq] at hc
  change χ ((q + 1 : ℕ) : ZMod q) = 0 at hc
  have hcast : ((q + 1 : ℕ) : ZMod q) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  rw [hcast, map_one] at hc
  exact one_ne_zero hc

variable {H : StripLFamily} {B : NativeArtinMeromorphicFamily}

/-- One represented character, with agreement only on a real tail. -/
structure Tail (B : NativeArtinMeromorphicFamily) where
  b : B.Object
  D : Label
  cutoff : ℝ
  agrees : ∀ x : ℝ, cutoff < x → B.value b x = value D x

theorem finiteWitness (E : ProviderRH07Euler.Euler H B) (T : Tail B) :
    Nonempty H.Object := by
  letI := T.D.positive
  obtain ⟨x, hx, hn⟩ := variesAbove T.D.χ T.cutoff
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxR : T.cutoff < x := lt_of_le_of_lt (le_max_right _ _) hx
  by_contra hempty
  have he : (∏ i : Fin (E.count T.b),
      (H.value (E.factors T.b i)) ^ (E.exponent T.b i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact (hempty ⟨E.factors T.b i⟩).elim
  apply hn
  exact (T.agrees x hxR).symm.trans
    ((E.agreement T.b (x : ℂ) (by simpa using hx1)).trans (congrFun he (x : ℂ)))

theorem represented (F : RHFamilyData) (E : ProviderRH07Euler.Euler F.finiteHecke B)
    (T : Tail B) (eq : F.artin = ArtinIntrinsic.orders B)
    (hu : UNIVERSAL_RH (root F)) :
    CX_RH06 F.finiteHecke ∧ CX_RH07 F.artin :=
  ⟨URH_to_CX_RH06 ((finite_iff F).2 (finiteWitness E T)) hu,
    ArtinIntrinsic.matched F E eq ⟨T.b⟩ hu⟩

/-- A represented Dirichlet character supplies the tail without a separate
nonemptiness or nonconstant-value hypothesis. -/
theorem nativeDirichlet (F : RHFamilyData)
    (P : ArtinNativePair.Data F.finiteHecke ProviderRH08Dirichlet.family B)
    (eq : F.artin = ArtinIntrinsic.orders B)
    (hu : UNIVERSAL_RH (root F)) :
    CX_RH06 F.finiteHecke ∧ CX_RH07 F.artin ∧ CX_RH08 ProviderRH08Dirichlet.family := by
  obtain ⟨D, hD⟩ := P.witness
  let T : Tail B := {
    b := P.index D
    D := D
    cutoff := 1
    agrees := fun x hx => (P.right D hD (x : ℂ) (by simpa using hx)).2 }
  have pair := represented F P.E T eq hu
  exact ⟨pair.1, pair.2, ProviderRH08Dirichlet.entire⟩

/-- Only the explicit Dirichlet families occur here. -/
theorem dirichletCase (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    CX_RH06 DirichletAllLevels.allLevels ∧
    CX_RH07 (ArtinIntrinsic.orders (ArtinSignedProducts.products DirichletAllLevels.allLevels)) ∧
    CX_RH08 ProviderRH08Dirichlet.family := by
  have h := (CanonicalProviders.direct F hu).2.1
  exact ⟨DirichletProductTransfer.levels_iff.mpr h,
    (DirichletProductTransfer.signed h).2, ProviderRH08Dirichlet.entire⟩

theorem factoredField {K : Type} [Field K] [NumberField K]
    (P : DedekindSignedProducts.Factors K) (F : RHFamilyData)
    (hu : UNIVERSAL_RH (root F)) : DedekindFieldRH K :=
  DirichletProductTransfer.dedekind P (CanonicalProviders.direct F hu).2.1

#print axioms variesAbove
#print axioms finiteWitness
#print axioms represented
#print axioms nativeDirichlet
#print axioms dirichletCase
#print axioms factoredField
end TheEndOfRH.LiteratureRH.Descent.ArtinDedekindPreLean
