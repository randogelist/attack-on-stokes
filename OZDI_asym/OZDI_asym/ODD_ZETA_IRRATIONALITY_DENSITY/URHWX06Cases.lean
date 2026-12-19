import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Image
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# WX-06, stage 3. Remove matched objects before the prime estimate

An entire completion that agrees locally with a nonzero constant times
a character completion agrees everywhere. The principal case needs the
actual germ and a zero map, but no family reconstruction or test limits.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open scoped Topology

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

/-- The shift converts the centered coordinate back to the original one. -/
def CharacterGerm (Z : ℂ → Prop) : Prop :=
  ∃ (q : ℕ) (hq : NeZero q),
    letI : NeZero q := hq
    ∃ (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) (z₀ c : ℂ),
      c ≠ 0 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, Z s → 1/2 < s.re → F (PoissonLelong.center s) = 0) ∧
      F =ᶠ[𝓝 z₀] (fun z => c * AHVR.Character.completion χ (z + 1/2))

theorem budget_of_character_germ (W : AxisReadout Z B R A) (h : CharacterGerm Z) :
    Budget B R A := by
  obtain ⟨q, hq, χ, F, z₀, c, hc, hF, read, he⟩ := h
  let _ : NeZero q := hq
  have shift : Differentiable ℂ (fun z : ℂ => z + 1/2) :=
    differentiable_id.add (differentiable_const _)
  have hh : Differentiable ℂ (fun z : ℂ => c * AHVR.Character.completion χ (z + 1/2)) :=
    (differentiable_const c).mul ((AHVR.Character.completion_differentiable χ).comp shift)
  have eq := (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hh.differentiableOn.analyticOnNhd isOpen_univ) he
  unfold Budget
  apply W.sparse_iff_no_right.mpr
  intro s hs hp
  have back : PoissonLelong.center s + 1/2 = s := by
    apply Complex.ext <;> norm_num [PoissonLelong.center] <;> ring
  have ev := congrFun eq (PoissonLelong.center s)
  change F (PoissonLelong.center s) =
    c * AHVR.Character.completion χ (PoissonLelong.center s + 1/2) at ev
  rw [back, read s hs hp] at ev
  exact AHVR.Character.completion_ne_zero_right χ hp ((mul_eq_zero.mp ev.symm).resolve_left hc)

/-- One actual principal germ suffices at the indicated centered datum. -/
theorem characterGerm_of_xi {D : PoissonLelong.Datum} {j : ℕ}
    (ha : Differentiable ℂ D.F)
    (read : ∀ s, Z s → D.F (PoissonLelong.center s) = 0)
    (xi : XiGerm D j) : CharacterGerm Z := by
  obtain ⟨c, hc, he⟩ := xi
  have heq : AHVR.Character.completion (1 : DirichletCharacter ℂ 1) =
      OverflowResidueRH.entireRiemannXi := by
    funext z
    simp [AHVR.Character.completion]
  refine ⟨1, inferInstance, (1 : DirichletCharacter ℂ 1), D.F, (oddAnchor j : ℂ), c,
    hc, ha, fun s hs _ => read s hs, ?_⟩
  rw [heq]
  exact he

/-- This covers signed products and the existing residual mass or panel proofs. -/
def RemovalCase (Z : ℂ → Prop) : Prop :=
  ∃ F : ℂ → ℂ, RegularRight F ∧ AfterRemoval F ∧
    ∀ s : ℂ, Z s → 1/2 < s.re → s ≠ 1 ∧ F s = 0

theorem removal_of_signed {D : ℂ → ℂ} (hd : DirichletPart D)
    (read : ∀ s : ℂ, Z s → 1/2 < s.re → s ≠ 1 ∧ D s = 0) :
    RemovalCase Z :=
  ⟨D, hd.rightData, hd.afterRemoval, read⟩

theorem budget_of_removal (W : AxisReadout Z B R A) (h : RemovalCase Z) :
    Budget B R A := by
  obtain ⟨F, reg, rem, read⟩ := h
  exact (budget_iff_line W).mpr (W.reflectLeft.line_of_removal reg rem read)

/-- This disjunction is per Grand object. The first three cases can be
checked without mapping that object to an auxiliary arithmetic model. -/
def CasesFor (Z : ℂ → Prop) (B R A : ℕ → ℝ) (T : AutomorphicData)
    (I : Set T.Datum) : Prop :=
  CharacterGerm Z ∨ RemovalCase Z ∨ MeanTest B R A ∨ RightImage Z T I

theorem budget_of_cases (W : AxisReadout Z B R A)
    {T : AutomorphicData} {I : Set T.Datum}
    (classify : CasesFor Z B R A T I)
    (tail : ExponentialTail T) (obs : TaylorObstruction T)
    (estimate : ImageEstimate T I) : Budget B R A := by
  unfold CasesFor at classify
  rcases classify with germ | removal | test | image
  · exact budget_of_character_germ W germ
  · exact budget_of_removal W removal
  · exact (budget_iff_meanTest W).mpr test
  · exact budget_of_image W image tail obs estimate

end Secondgen.Admission.OddURH.WX06

end
