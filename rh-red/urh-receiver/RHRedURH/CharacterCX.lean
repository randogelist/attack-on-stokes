import RHRedURH
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.main

/-!
The degree-one supplier is the project's universe of translated primitive
characters. All arithmetic identities are fixed before the evaluation point.
No claim is made about Grand RH for a larger universe.
-/

set_option autoImplicit false
noncomputable section

namespace RHRedURH

open LanglandsAssembly TheEndOfRH
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.Infrastructure
open Secondgen.Admission.OddURH.SplitPNT

/-- O03 uses the finite part. The existing entire completion uses the
primitive twist marks. Transport their predicates in both directions. -/
def translatedFactor (d : PrimitiveDirichletFactor) (t : ℝ) :
    O03.Factor R03.translated where
  K := ()
  degree := 1
  positive := Nat.zero_lt_one
  rep := ⟨(d, t), rfl⟩
  completed := by
    have eq : (fun s => InCriticalStrip s ∧ d.value (WX01.twistPoint t s) = 0) =
        WX01.twistedPrimitiveMarks.nontrivialZero (d, t) := by
      funext s
      apply propext
      change (InCriticalStrip s ∧ d.value (WX01.twistPoint t s) = 0) ↔
        InCriticalStrip s ∧ WX01.twistedCompletion d t s = 0
      exact ⟨fun h => ⟨h.1, (WX01.twistedCompletion_zero_iff d t h.1).mpr h.2⟩,
        fun h => ⟨h.1, (WX01.twistedCompletion_zero_iff d t h.1).mp h.2⟩⟩
    change GrandReadout.Completed (fun s =>
      InCriticalStrip s ∧ d.value (WX01.twistPoint t s) = 0)
    rw [eq]
    exact GrandReadout.Primitive.object d t

/-- Each finite list of actual translated factors supplies O03 directly. -/
theorem translatedProduct {n : ℕ} (d : Fin n → PrimitiveDirichletFactor) (t : Fin n → ℝ) :
    Supplied (fun s => ∃ i, (translatedFactor (d i) (t i)).mark s) := by
  have p : O03.ProductAt R03.translated
      (fun s => ∃ i, (translatedFactor (d i) (t i)).mark s) :=
    ⟨n, fun i => translatedFactor (d i) (t i), fun _ => Iff.rfl⟩
  exact p.input R03.translated_grand

/-- The factor on the right can have fewer zeros than the product.
The multiplier needs no nonvanishing hypothesis. -/
def TwistDivisor (F : ℂ → ℂ) : Prop :=
  ∃ (r : ℕ) (T : Fin r → WX01.DirichletTwist) (q : ℂ → ℂ),
    DifferentiableOn ℂ q {s | InCriticalStrip s} ∧
    ∀ s, InCriticalStrip s → (∏ i : Fin r, (T i).value s) = q s * F s

theorem TwistDivisor.line {F : ℂ → ℂ} (p : TwistDivisor F)
    {s : ℂ} (hs : InCriticalStrip s) (hz : F s = 0) : s.re = (1 : ℝ) / 2 := by
  obtain ⟨r, T, q, _, eq⟩ := p
  have hp : (∏ i : Fin r, (T i).value s) = 0 := by rw [eq s hs, hz, mul_zero]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact O04.line_of_gl1 R03.translated_model R03.translated_gl1 (T i) s ⟨hs, hi⟩

theorem productDivisor {n : ℕ} (T : Fin n → WX01.DirichletTwist) :
    TwistDivisor (fun s => ∏ i : Fin n, (T i).value s) :=
  ⟨n, T, fun _ => 1, differentiableOn_const _, fun _ _ => (one_mul _).symm⟩

/-- A completed row must also exclude boundary marks. A strip identity
alone would not guarantee anything at a zero outside the open strip. -/
def DivisorRow (Z : ℂ → Prop) : Prop :=
  ∃ A : GrandReadout.Completed Z, (∀ s, Z s → InCriticalStrip s) ∧ TwistDivisor A.value

theorem divisorInput {Z : ℂ → Prop} (p : DivisorRow Z) : Supplied Z := by
  obtain ⟨A, strip, div⟩ := p
  exact ⟨A, (O03.input_iff_line A).mpr
    (fun s hs => div.line (strip s hs) ((A.marks s).mp hs))⟩

theorem attachedGrand {G : LanglandsFamily} (rows : Mixed G DivisorRow) :
    GrandData G :=
  grand RHRed.RadialCheck.radialRH rows (fun _ p => divisorInput p)

/-- After the already recognized R03 products, a row may use the
unconditional character input or an existing arithmetic strip test. -/
def Remaining (H : StripLFamily) (G : LanglandsFamily) : Prop :=
  ∀ L : H.Object, ¬ R03.Presented (H.value L) →
    TwistDivisor (H.value L) ∨ StripTest H G L

theorem attachedSector {H : StripLFamily} {G : LanglandsFamily}
    (rows : Remaining H G) : Sector H G := by
  refine Or.inr (Or.inl ?_)
  intro L outside
  obtain ⟨s, hs, hz, off⟩ := (O04.outside_iff_off_line _).mp outside
  have unrecognized : ¬ R03.Presented (H.value L) :=
    fun p => off (p.line hs hz)
  rcases rows L unrecognized with div | test
  · exact (off (div.line hs hz)).elim
  · exact test

/-- A fixed standard product with a holomorphic cofactor also suffices
for an entire residual sector. -/
theorem sectorOfResidualProducts {H : StripLFamily} (G : LanglandsFamily)
    (products : O04.StandardProducts (R03.remainder H) R03.translated) :
    Sector H G :=
  O04.sector_of_line ((R03.line_iff_remainder H).mpr
    (O04.line_of_products products R03.translated_grand))

/-- The selected families are fixed before supplying any row evidence. -/
structure UpperRows (F : RHFamilyData) : Prop where
  grandRows : Mixed F.grand DivisorRow
  general : Remaining F.hecke F.grand
  finite : Remaining F.finiteHecke F.grand
  motivic : Remaining F.motivic F.grand

theorem withLiteral {F : RHFamilyData} (rows : UpperRows F)
    (fields : REPRESENTED_DEDEKIND_RH literalDedekindFamily) :
    UNIVERSAL_RH (canonicalFamily F) :=
  universal_of_literal F fields (attachedGrand rows.grandRows)
    (attachedSector rows.general) (attachedSector rows.finite) (attachedSector rows.motivic)

#print axioms translatedProduct
#print axioms TwistDivisor.line
#print axioms attachedGrand
#print axioms attachedSector
#print axioms sectorOfResidualProducts
#print axioms withLiteral

end RHRedURH

end
