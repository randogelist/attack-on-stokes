import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.Spine.Primitive
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cover
import LanglandsAssembly.GrandRHArithmeticSkeleton

/-!
Entries from an independently specified automorphic universe.
The matches below concern values of functions before any zero is chosen.
The theorem for the abstract universe does not construct its arithmetic model.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O04

open TheEndOfRH Infrastructure
open LanglandsAssembly.GrandRHArithmeticSkeleton

variable {U : AutomorphicUniverse} {H M : StripLFamily} {G : LanglandsAssembly.LanglandsFamily}

/-- The degree-one restriction of GRAND_RH_on. -/
def GL1_GRH (U : AutomorphicUniverse) : Prop :=
  ∀ (K : U.NumberField) (π : U.Cuspidal K 1) (s : ℂ),
    InCriticalStrip s → U.standardL K 1 π s = 0 → s.re = (1 : ℝ) / 2

theorem gl1_of_grand (cx : GRAND_RH_on U) : GL1_GRH U :=
  fun K π s hs hz => cx K 1 Nat.zero_lt_one π s hs.1 hs.2 hz

/-- Finite Euler deletions of norm at most one are allowed. -/
def GL1Model (H : StripLFamily) (U : AutomorphicUniverse) : Prop :=
  ∀ L : H.Object, ∃ K : U.NumberField, ∃ π : U.Cuspidal K 1,
    WX01.OmitsFactors (H.value L) (U.standardL K 1 π)

theorem line_of_gl1 (model : GL1Model H U) (cx : GL1_GRH U) : H.RH := by
  intro L s hz
  change InCriticalStrip s ∧ H.value L s = 0 at hz
  obtain ⟨K, π, matchL⟩ := model L
  exact cx K π s hz.1 ((matchL.zero_iff hz.1).mp hz.2)

theorem sector_of_gl1 (model : GL1Model H U) (cx : GL1_GRH U) :
    Sector H G :=
  sector_of_line (line_of_gl1 model cx)

/-- A finite-order family can also be handled by the known product
interface alone. The class-field product must actually be provided. -/
theorem sector_of_class_field
    (p : FiniteHeckeDedekindProduct literalDedekindFamily H) : Sector H G :=
  Or.inr (Or.inr ((WX03.cover_iff_other_zeros H).mp (WX03.fixed_of_product p).cover))

/-- The arithmetic model M is separate from the selected family H.
Both arguments are already in the unitary coordinate. -/
def Identifies (H M : StripLFamily) : Prop :=
  ∀ L : H.Object, ∃ m : M.Object, ∀ s, InCriticalStrip s → M.value m s = H.value L s

theorem line_of_identification (model : Identifies H M) (cx : M.RH) : H.RH := by
  intro L s hz
  change InCriticalStrip s ∧ H.value L s = 0 at hz
  obtain ⟨m, hm⟩ := model L
  exact cx m s ⟨hz.1, (hm s hz.1).trans hz.2⟩

/-- The strip consequence needed from normalized motivic automorphy.
One product per object, over its own field. A holomorphic multiplier
keeps local corrections visible, without any zero-line assumption. -/
def StandardProducts (M : StripLFamily) (U : AutomorphicUniverse) : Prop :=
  ∀ m : M.Object, ∃ (K : U.NumberField) (r : ℕ) (n : Fin r → ℕ)
    (π : ∀ i, U.Cuspidal K (n i)) (q : ℂ → ℂ),
    (∀ i, 0 < n i) ∧ DifferentiableOn ℂ q {s | InCriticalStrip s} ∧
    ∀ s, InCriticalStrip s →
      (∏ i : Fin r, U.standardL K (n i) (π i) s) = q s * M.value m s

theorem line_of_products (products : StandardProducts M U)
    (cx : GRAND_RH_on U) : M.RH := by
  intro m s hz
  change InCriticalStrip s ∧ M.value m s = 0 at hz
  obtain ⟨K, r, n, π, q, pos, _, fact⟩ := products m
  have hp : (∏ i : Fin r, U.standardL K (n i) (π i) s) = 0 := by
    rw [fact s hz.1, hz.2, mul_zero]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact cx K (n i) (pos i) (π i) s hz.1.1 hz.1.2 hi

theorem sector_of_automorphy (model : Identifies H M)
    (products : StandardProducts M U) (cx : GRAND_RH_on U) : Sector H G :=
  sector_of_line (line_of_identification model (line_of_products products cx))

/-- A common realization of both Hecke sectors needs only one GL(1)
hypothesis. This does not assume any inclusion between arbitrary labels. -/
theorem hecke_pair {F : StripLFamily} (h : GL1Model H U)
    (f : GL1Model F U) (cx : GL1_GRH U) :
    Sector H G ∧ Sector F G :=
  ⟨sector_of_gl1 h cx, sector_of_gl1 f cx⟩

end Secondgen.Admission.OddURH.O04

end
