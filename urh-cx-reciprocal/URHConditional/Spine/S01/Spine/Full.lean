import URHConditional.Spine.S01.Spine.Registry
import UniversalRH.CanonicalFamily
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
The project canonical family, parameterized by the represented data.
The literal character and literal field rows use their own arithmetic.
Only the four abstract sectors need providers of local factors.
This file makes no analytic identification or line-law assumption.
-/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.Full
open LanglandsAssembly TheEndOfRH
open scoped Classical

/-- Each address q is a norm. Concatenate the local parameters of all
places of norm q. Include ramified parameters. An empty list contributes 0. -/
structure LocalFactors where
  roots : ℕ → List ℂ
  poleOrder : ℕ
  degreeBound : ℕ
  conductor : ℕ
  archBound : ℕ

def LocalFactors.coefficient (L : LocalFactors) (a : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
    if q^e = a then Real.log q * ((L.roots q).map (fun z => (z^e).re)).sum
    else 0

def LocalFactors.profile (L : LocalFactors) : EulerData where
  bias := 32 * (L.degreeBound + L.conductor + L.archBound + 1)
  pole := L.poleOrder
  bound := L.degreeBound + 1
  coeff := L.coefficient

def character (D : PrimitiveDirichletFactor) : EulerData where
  bias := 32 * (D.modulus + 2)
  pole := if D.modulus = 1 then 1 else 0
  bound := 1
  coeff a := (D.character (a : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt a

/-- Recover a field presentation from genuine continuation data. -/
structure Model (x : LiteralDedekindValue) where
  K : Type
  fieldInst : Field K
  numberInst : @NumberField K fieldInst
  continuation : @DedekindContinuation K fieldInst numberInst
  agrees : @DedekindContinuation.value K fieldInst numberInst continuation = x.val

theorem hasModel (x : LiteralDedekindValue) : Nonempty (Model x) := by
  obtain ⟨K, f, nf, c, hc⟩ := x.property
  exact ⟨⟨K, f, nf, c, hc⟩⟩

def primePlaces (K : Type) [Field K] [NumberField K] (q : ℕ) : ℕ :=
  Nat.card {J : Ideal (NumberField.RingOfIntegers K) //
    J.IsPrime ∧ Ideal.absNorm J = q}

def fieldData (K : Type) [Field K] [NumberField K] : EulerData where
  bias := 32 * (Module.finrank ℚ K + (NumberField.discr K).natAbs + 1)
  pole := 1
  bound := Module.finrank ℚ K + 1
  coeff a := ∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
    if q^e = a then (primePlaces K q : ℝ) * Real.log q else 0

def fieldRow (x : LiteralDedekindValue) : EulerData :=
  let w := Classical.choice (hasModel x)
  @fieldData w.K w.fieldInst w.numberInst

/-- Apply the exact Dedekind replacement used in selectedFamilies.
F is a parameter. No global selection assumption is imported. -/
def actual (F : RHFamilyData) : RHFamilyData :=
  { F with dedekind := literalDedekindFamily }

def family (F : RHFamilyData) : UniversalCompletedLFamily :=
  canonicalDownwardFamily literalDirichletFamily (actual F)

structure Providers (F : RHFamilyData) where
  grand : F.grand.Datum → LocalFactors
  generalHecke : F.hecke.Object → LocalFactors
  finiteHecke : F.finiteHecke.Object → LocalFactors
  motivic : F.motivic.Object → LocalFactors

def byTag {F : RHFamilyData} (P : Providers F) :
    (i : DownwardFamilyTag) →
    (downwardTagFamily literalDirichletFamily (actual F) i).Object → EulerData
  | .original => character
  | .grand => fun x => (P.grand x).profile
  | .generalHecke => fun x => (P.generalHecke x).profile
  | .representedDedekind => fieldRow
  | .literalDedekind => fieldRow
  | .finiteHecke => fun x => (P.finiteHecke x).profile
  | .dirichlet => character
  | .motivic => fun x => (P.motivic x).profile

def profile {F : RHFamilyData} (P : Providers F) (x : (family F).Object) : EulerData :=
  byTag P x.1 x.2

def principal : PrimitiveDirichletFactor :=
  ⟨1, inferInstance, 1, DirichletCharacter.isPrimitive_one_level_one⟩

def first (F : RHFamilyData) : (family F).Object :=
  taggedFamilyInclusion (downwardTagFamily literalDirichletFamily (actual F))
    .dirichlet principal

def catalogue {F : RHFamilyData} (P : Providers F) : Catalogue (family F).Object :=
  Catalogue.ofEuler (first F) (profile P)

def C₀ {F : RHFamilyData} (P : Providers F) : ℕ → Code := (catalogue P).registry

theorem covers_all_grids {F : RHFamilyData} (P : Providers F)
    (x : (family F).Object) (m : ℕ) :
    ∃ k, (profile P ((catalogue P).pick k)).bound = (profile P x).bound ∧
      ∀ i j : Fin m, grid (C₀ P k) m i.val j.val =
        grid (profile P x).toCode m i.val j.val :=
  (catalogue P).covers_grid x m

end URHConditional.S01Core.Full
end

#print axioms URHConditional.S01Core.Full.covers_all_grids
