import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeLog

/-!
R03. Remove functions with a fixed arithmetic presentation before
asking for further automorphic matches. The product test concerns
values throughout the strip and does not mention a zero or a line law.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03

open LanglandsAssembly TheEndOfRH Infrastructure

def Presented (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (T : Fin n → WX01.DirichletTwist),
    WX01.OmitsFactors f (fun s => ∏ i, (T i).value s)

theorem Presented.line {f : ℂ → ℂ} (h : Presented f) {s : ℂ}
    (hs : InCriticalStrip s) (hz : f s = 0) : s.re = (1 : ℝ) / 2 := by
  obtain ⟨_, T, hT⟩ := h
  by_contra off
  exact WX01.product_not_outside T hT
    ((O04.outside_iff_off_line f).mpr ⟨s, hs, hz, off⟩)

theorem presented_single {f : ℂ → ℂ} (T : WX01.DirichletTwist)
    (h : WX01.OmitsFactors f T.value) : Presented f := by
  refine ⟨1, fun _ => T, ?_⟩
  simpa only [Fin.prod_univ_one] using h

theorem presented_twist (T : WX01.DirichletTwist) : Presented T.value :=
  presented_single T (WX01.OmitsFactors.of_eq (fun _ _ => rfl))

variable {H : StripLFamily} {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}

theorem presented_of_rational {L : H.Object} (h : WX03.RationalAt H L) :
    Presented (H.value L) := by
  obtain ⟨d, hd⟩ := h
  let T : WX01.DirichletTwist := ⟨d.modulus, d.nonzero, d.character, 0⟩
  apply presented_single T
  have he : T.value = d.value := by
    funext s
    let _ : NeZero d.modulus := d.nonzero
    change d.character.LFunction (s + ((0 : ℝ) : ℂ) * Complex.I) = d.character.LFunction s
    simp
  rw [he]
  exact hd

/-- The arithmetic block interface already gives a presentation by taking
every imaginary translation to be zero. -/
theorem presented_of_blocks (M : WX03.BlockModel H) (L : H.Object) :
    Presented (H.value L) := by
  let T : Fin (M.width L) → WX01.DirichletTwist := fun j =>
    ⟨(M.labels L j).q, (M.labels L j).nz, (M.labels L j).χ, 0⟩
  refine ⟨M.width L, T, WX01.OmitsFactors.of_eq ?_⟩
  intro s hs
  rw [M.value L hs]
  apply Finset.prod_congr rfl
  intro j _
  simp [T, WX01.DirichletTwist.value, WX01.twistPoint, WX03.Label.value]

/-- A subfamily with the original values and analytic data. -/
def remainder (H : StripLFamily) : StripLFamily where
  Object := {L : H.Object // ¬ Presented (H.value L)}
  value L := H.value L.val
  holomorphic L := H.holomorphic L.val
  nonzero L := H.nonzero L.val

theorem line_iff_remainder (H : StripLFamily) : H.RH ↔ (remainder H).RH := by
  constructor
  · intro h L s hs
    change {L : H.Object // ¬ Presented (H.value L)} at L
    exact h L.val s hs
  · intro h L s hs
    change InCriticalStrip s ∧ H.value L s = 0 at hs
    by_cases hit : Presented (H.value L)
    · exact hit.line hs.1 hs.2
    · exact h ⟨L, hit⟩ s hs

theorem line_of_presented (h : ∀ L, Presented (H.value L)) : H.RH := by
  intro L s hs
  change InCriticalStrip s ∧ H.value L s = 0 at hs
  exact (h L).line hs.1 hs.2

theorem sector_of_presented (G : LanglandsFamily)
    (h : ∀ L, Presented (H.value L)) : Sector H G :=
  O04.sector_of_line (line_of_presented (H := H) h)

theorem remainder_model_iff (H : StripLFamily)
    (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) :
    O04.GL1Model (remainder H) U ↔
      ∀ L : H.Object, ¬ Presented (H.value L) → ∃ K : U.NumberField, ∃ π : U.Cuspidal K 1,
        WX01.OmitsFactors (H.value L) (U.standardL K 1 π) := by
  constructor
  · exact fun model L h => model ⟨L, h⟩
  · intro h L
    change {L : H.Object // ¬ Presented (H.value L)} at L
    exact h L.val L.property

theorem restrict_model (model : O04.GL1Model H U) :
    O04.GL1Model (remainder H) U :=
  (remainder_model_iff H U).mpr (fun L _ => model L)

theorem sector_of_remainder (G : LanglandsFamily)
    (model : O04.GL1Model (remainder H) U) (cx : O04.GL1_GRH U) : Sector H G :=
  O04.sector_of_line ((line_iff_remainder H).mpr (O04.line_of_gl1 model cx))

theorem hecke_pair_of_remainders {F : StripLFamily} (G : LanglandsFamily)
    (h : O04.GL1Model (remainder H) U) (f : O04.GL1Model (remainder F) U)
    (cx : O04.GL1_GRH U) : Sector H G ∧ Sector F G :=
  ⟨sector_of_remainder G h cx, sector_of_remainder G f cx⟩

end Secondgen.Admission.OddURH.R03

end
