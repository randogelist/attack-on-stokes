import URHConditional.Spine.S01.Spine.Full
import URHConditional.Spine.S01.Spine.Stability
import URHConditional.Spine.S01.Spine.Descent
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
URH S01. Recover *every* original grid from a countable table of whole
rows. The analytic properties of the family are never used as hypotheses.
The all-row inequality below is the outstanding arithmetic obligation.
-/

set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core
open TheEndOfRH

def EulerData.Bounded (e : EulerData) : Prop :=
  1 ≤ e.bound ∧ ∀ a : ℕ, 2 ≤ a → |e.coeff a| ≤ (e.bound : ℝ) * a

theorem EulerData.rounding_bound (e : EulerData) (m a : ℕ) (hm : 0 < m) :
    |(digitQ e.toCode m a : ℝ) - e.coeff a| ≤ (err m : ℝ) := by
  have hp : (0 : ℝ) < (m : ℝ)^4 := by positivity
  have h1 := Int.floor_le ((m : ℝ)^4 * e.coeff a)
  have h2 := Int.lt_floor_add_one ((m : ℝ)^4 * e.coeff a)
  unfold digitQ err
  push_cast
  change |(⌊(m : ℝ)^4 * e.coeff a⌋ : ℝ) / (m : ℝ)^4 - e.coeff a| ≤ 1 / (m : ℝ)^4
  have eq (z : ℝ) : z / (m : ℝ)^4 - e.coeff a = (z - (m : ℝ)^4 * e.coeff a) / (m : ℝ)^4 := by
    field_simp <;> ring
  rw [eq, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hp.le

theorem EulerData.controlled (e : EulerData) (h : e.Bounded) :
    Controlled e.toCode e.bound := by
  refine ⟨h.1, ?_, ?_⟩
  · intro m a ha ham
    have ha' := h.2 a ha
    have er := e.rounding_bound m a (by omega)
    have ht : |(digitQ e.toCode m a : ℝ)| ≤ (e.bound : ℝ) * a + (err m : ℝ) := by
      have hh := abs_le.mp ha'
      have he := abs_le.mp er
      rw [abs_le]
      constructor <;> linarith
    exact_mod_cast ht
  · intro m n a ha ham hmn
    have hm := abs_le.mp (e.rounding_bound m a (by omega))
    have hn := abs_le.mp (e.rounding_bound n a (by omega))
    have ht : |(digitQ e.toCode m a : ℝ) - (digitQ e.toCode n a : ℝ)| ≤
        (err m : ℝ) + (err n : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    exact_mod_cast ht

theorem Full.character_bounded (D : PrimitiveDirichletFactor) :
    (Full.character D).Bounded := by
  refine ⟨le_rfl, ?_⟩
  intro a ha
  change |(D.character (a : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt a| ≤
    ((1 : ℕ) : ℝ) * (a : ℝ)
  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Nat.cast_one, one_mul]
  have h1 := (Complex.abs_re_le_norm (D.character (a : ZMod D.modulus))).trans
    (D.character.norm_le_one _)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  calc
    _ ≤ 1 * ArithmeticFunction.vonMangoldt a :=
      mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (a : ℝ) := by
      rw [one_mul]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))

variable {I : Type}

def Catalogue.AllGrids (R : Catalogue I) : Prop :=
  ∀ x m, 2 ≤ m → R.cutoff x ≤ m → Strict (R.row x) m

theorem Catalogue.lossless (R : Catalogue I)
    (bounds : ∀ x, Controlled (R.row x) (R.cutoff x)) :
    PartA R.registry ↔ R.AllGrids := by
  constructor
  · intro h x m hm hd
    obtain ⟨k, hk, same⟩ := R.covers_grid x m
    obtain ⟨n, hn, hp⟩ := h k (4*m)
    have hak : R.cutoff (R.pick k) ≤ m := hk.trans_le hd
    have he := stable_samples (bounds (R.pick k)) m n hm hak hn
    have ht := descending (R.registry k) m n hm hn he
      (block_nonneg hp (show m ≤ n by omega))
    refine ⟨ht.1, ?_⟩
    intro v hv
    have hpos := ht.2 v hv
    unfold form at hpos
    simp_rw [same] at hpos
    exact hpos
  · intro h
    apply R.partA_of_all
    intro x M
    let m := max M (max 2 (R.cutoff x))
    have hlow : max 2 (R.cutoff x) ≤ m := le_max_right _ _
    have hm : 2 ≤ m := (le_max_left _ _).trans hlow
    have hd : R.cutoff x ≤ m := (le_max_right _ _).trans hlow
    exact ⟨m, le_max_left _ _, (pass_iff_strict _ _).mpr (h x m hm hd)⟩

theorem Catalogue.iff_all_sources (R : Catalogue I)
    (bounds : ∀ x, Controlled (R.row x) (R.cutoff x)) :
    PartA R.registry ↔ CX_PICK R.row := by
  refine ⟨?_, R.partA_of_all⟩
  intro h x M
  have all := (R.lossless bounds).mp h
  let m := max M (max 2 (R.cutoff x))
  have hl : max 2 (R.cutoff x) ≤ m := le_max_right _ _
  exact ⟨m, le_max_left _ _, (pass_iff_strict _ _).mpr
    (all x m ((le_max_left _ _).trans hl) ((le_max_right _ _).trans hl))⟩

namespace Full

variable {F : RHFamilyData}

theorem stage01_iff (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    PartA (C₀ P) ↔ (catalogue P).AllGrids :=
  (catalogue P).lossless (fun x => (profile P x).controlled (size x))

theorem all_objects_iff (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    PartA (C₀ P) ↔ CX_PICK (fun x => (profile P x).toCode) :=
  (catalogue P).iff_all_sources (fun x => (profile P x).controlled (size x))


/-- Failure of the arithmetic endpoint is witnessed in one *original*
object, one finite dimension and one nonzero rational vector. -/
theorem finite_failure_iff (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    ¬ PartA (C₀ P) ↔
      ∃ (x : (family F).Object) (m : ℕ), 2 ≤ m ∧ (profile P x).bound ≤ m ∧
        ∃ v : Fin m → ℚ, v ≠ 0 ∧ form (profile P x).toCode m v ≤ 0 := by
  rw [stage01_iff P size]
  constructor
  · intro hn
    by_contra bad
    apply hn
    intro x m hm hd
    refine ⟨lt_of_lt_of_le (by decide : 0 < 2) hm, ?_⟩
    intro v hv
    exact lt_of_not_ge (fun h => bad ⟨x, m, hm, hd, v, hv, h⟩)
  · rintro ⟨x, m, hm, hd, v, hv, h⟩ all
    exact (not_lt_of_ge h) ((all x m hm hd).2 v hv)

/-- This implication has the actual arithmetic estimate as a premise. -/
theorem stage01_of_forms (P : Providers F)
    (estimate : ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
      (profile P x).bound ≤ m → ∀ v : Fin m → ℚ, v ≠ 0 →
        0 < form (profile P x).toCode m v) :
    PartA (C₀ P) := by
  apply (catalogue P).partA_of_all
  intro x M
  let m := max M (max 2 (profile P x).bound)
  have hl : max 2 (profile P x).bound ≤ m := le_max_right _ _
  have hm : 2 ≤ m := (le_max_left _ _).trans hl
  have hd : (profile P x).bound ≤ m := (le_max_right _ _).trans hl
  exact ⟨m, le_max_left _ _, pass_of_positive (profile P x).toCode m
    (lt_of_lt_of_le (by decide : 0 < 2) hm) (estimate x m hm hd)⟩

/-- This includes the actual primitive characters, with no truncation
of their prime support. -/
theorem primitive_rows (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) (h : PartA (C₀ P)) :
    CX_PICK (fun D : PrimitiveDirichletFactor => (character D).toCode) := by
  intro D M
  let x : (family F).Object := taggedFamilyInclusion
    (downwardTagFamily literalDirichletFamily (actual F)) .dirichlet D
  exact (all_objects_iff P size).mp h x M

end Full
end URHConditional.S01Core
end

#print axioms URHConditional.S01Core.Full.character_bounded
#print axioms URHConditional.S01Core.Full.covers_all_grids
#print axioms URHConditional.S01Core.Full.stage01_iff
#print axioms URHConditional.S01Core.Full.all_objects_iff
#print URHConditional.S01Core.Full.stage01_iff
#print axioms URHConditional.S01Core.Full.primitive_rows
#print axioms URHConditional.S01Core.Full.finite_failure_iff
#print axioms URHConditional.S01Core.Full.stage01_of_forms
