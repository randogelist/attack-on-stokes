import URHConditional.Spine.S01.Spine.Arithmetic
import URHConditional.Spine.S01.Spine.Places
import URHConditional.Spine.S01.Spine.Growth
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
    field_simp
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

/-- The arithmetic test may use a different n for each v. The sign of
the block itself is unrestricted up to the displayed error. -/
def SignedTest (P : Providers F) : Prop :=
  ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m → (profile P x).bound ≤ m →
    ∀ v : Fin m → ℚ, v ≠ 0 → ∃ n : ℕ, 2*m ≤ n ∧
      0 ≤ block (profile P x).toCode n v + ((m : ℚ)⁻¹)^2 / 3 * ∑ i, (v i)^2

theorem signed_iff (P : Providers F) (size : ∀ x, (profile P x).Bounded) :
    PartA (C₀ P) ↔ SignedTest P := by
  constructor
  · intro h x m hm hd v _
    obtain ⟨n, hn, hp⟩ := (all_objects_iff P size).mp h x (2*m)
    refine ⟨n, hn, ?_⟩
    exact add_nonneg (block_nonneg hp (by omega : m ≤ n) v)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  · intro h
    apply stage01_of_forms
    intro x m hm hd v hv
    obtain ⟨n, hn, hl⟩ := h x m hm hd v hv
    exact signed_descent _ m n hm hn
      (stable_samples_twice ((profile P x).controlled (size x)) m n hm hd hn) v hv hl

/-- Alternatively the same size, twice the dimension, works for every v. -/
theorem twice_iff (P : Providers F) (size : ∀ x, (profile P x).Bounded) :
    PartA (C₀ P) ↔ ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
      (profile P x).bound ≤ m → ∀ v : Fin m → ℚ, 0 ≤ block (profile P x).toCode (2*m) v := by
  constructor
  · intro h x m hm hd v
    have hs : Strict (profile P x).toCode (2*m) :=
      (stage01_iff P size).mp h x (2*m) (by omega)
        (show (profile P x).bound ≤ 2*m by omega)
    exact block_nonneg ((pass_iff_strict _ _).mpr hs) (by omega : m ≤ 2*m) v
  · intro h
    apply (signed_iff P size).mpr
    intro x m hm hd v _
    refine ⟨2*m, le_rfl, ?_⟩
    exact add_nonneg (h x m hm hd v)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _))

private theorem clear_denominators {m : ℕ} (v : Fin m → ℚ) :
    ∃ (d : ℚ) (w : Fin m → ℤ), 0 < d ∧ ∀ i, (w i : ℚ) = d * v i := by
  let D := ∏ i : Fin m, (v i).den
  have hp : 0 < D := Finset.prod_pos fun i _ => (v i).den_pos
  have ex (i : Fin m) : ∃ w : ℤ, (w : ℚ) = (D : ℚ) * v i := by
    let k := ∏ j ∈ Finset.univ.erase i, (v j).den
    have hk : D = (v i).den * k :=
      (Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)).symm
    refine ⟨(k : ℤ) * (v i).num, ?_⟩
    have pos : (0 : ℚ) < (v i).den := by exact_mod_cast (v i).den_pos
    have he := (div_eq_iff pos.ne').mp (v i).num_div_den
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, he]
    ring
  exact ⟨D, fun i => Classical.choose (ex i), by exact_mod_cast hp,
    fun i => Classical.choose_spec (ex i)⟩

private theorem integer_test (c : Code) (m n : ℕ) :
    (∀ v : Fin m → ℚ, 0 ≤ block c n v) ↔
    (∀ w : Fin m → ℤ, 0 ≤ block c n (fun i => (w i : ℚ))) := by
  constructor
  · exact fun h w => h (fun i => (w i : ℚ))
  · intro h v
    obtain ⟨d,w,hd,hw⟩ := clear_denominators v
    have eq : block c n (fun i => (w i : ℚ)) = d^2 * block c n v := by
      unfold block
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hw]
      ring
    have hn := h w
    rw [eq] at hn
    exact le_of_not_gt fun hneg => (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (pow_pos hd 2) hneg)

/-- A fixed-size arithmetic test, with no rational factorization or
search for a larger dimension in the assertion. -/
theorem integer_iff (P : Providers F) (size : ∀ x, (profile P x).Bounded) :
    PartA (C₀ P) ↔ ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
      (profile P x).bound ≤ m → ∀ w : Fin m → ℤ,
        0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ)) := by
  rw [twice_iff P size]
  exact ⟨fun h x m hm hd => (integer_test _ m (2*m)).mp (h x m hm hd),
    fun h x m hm hd => (integer_test _ m (2*m)).mpr (h x m hm hd)⟩


theorem fieldRow_bounded_of_places
    (places : ∀ (K : Type) [Field K] [NumberField K], ∀ q : ℕ, 2 ≤ q →
      primePlaces K q ≤ Module.finrank ℚ K)
    (x : LiteralDedekindValue) :
    (fieldRow x).Bounded := by
  let w := Classical.choice (hasModel x)
  letI : Field w.K := w.fieldInst
  letI : NumberField w.K := w.numberInst
  change (fieldData w.K).Bounded
  exact ⟨Nat.succ_pos _, field_bound_of_places w.K (places w.K)⟩

theorem LocalFactors.bounded (L : LocalFactors) (h : L.TraceBound) : L.profile.Bounded :=
  ⟨Nat.succ_pos _, L.bound_of_trace h⟩

theorem fieldRow_bounded (x : LiteralDedekindValue) :
    (fieldRow x).Bounded :=
  fieldRow_bounded_of_places primePlaces_le_finrank x

/-- The arithmetic conditions for the abstract sectors can differ even
between objects of one sector. None involves a marked zero. -/
def LocalFactors.Admissible (L : LocalFactors) : Prop :=
  L.Growth ∨ L.TraceBound ∨ L.profile.Bounded

theorem LocalFactors.bounded_of_admissible (L : LocalFactors) (h : L.Admissible) :
    L.profile.Bounded := by
  rcases h with g | t | b
  · exact ⟨Nat.succ_pos _, L.bound_of_growth g⟩
  · exact L.bounded t
  · exact b

structure ArithmeticInputs (F : RHFamilyData) where
  data : Providers F
  grand : ∀ x, (data.grand x).Admissible
  generalHecke : ∀ x, (data.generalHecke x).Admissible
  finiteHecke : ∀ x, (data.finiteHecke x).Admissible
  motivic : ∀ x, (data.motivic x).Admissible

theorem ArithmeticInputs.sizes (A : ArithmeticInputs F) :
    ∀ x, (profile A.data x).Bounded := by
  rintro ⟨tag,x⟩
  cases tag with
  | original => exact character_bounded x
  | grand => exact (A.data.grand x).bounded_of_admissible (A.grand x)
  | generalHecke => exact (A.data.generalHecke x).bounded_of_admissible (A.generalHecke x)
  | representedDedekind => exact fieldRow_bounded x
  | literalDedekind => exact fieldRow_bounded x
  | finiteHecke => exact (A.data.finiteHecke x).bounded_of_admissible (A.finiteHecke x)
  | dirichlet => exact character_bounded x
  | motivic => exact (A.data.motivic x).bounded_of_admissible (A.motivic x)

theorem arithmetic_criterion (A : ArithmeticInputs F) :
    PartA (C₀ A.data) ↔ ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
      (profile A.data x).bound ≤ m → ∀ w : Fin m → ℤ,
        0 ≤ block (profile A.data x).toCode (2*m) (fun i => (w i : ℚ)) :=
  integer_iff A.data A.sizes

theorem LocalFactors.bias_bound (L : LocalFactors) : L.profile.bound ≤ L.profile.bias := by
  change L.degreeBound + 1 ≤ 32 * (L.degreeBound + L.conductor + L.archBound + 1)
  omega

theorem field_bias (x : LiteralDedekindValue) : (fieldRow x).bound ≤ (fieldRow x).bias := by
  let w := Classical.choice (hasModel x)
  letI : Field w.K := w.fieldInst
  letI : NumberField w.K := w.numberInst
  change Module.finrank ℚ w.K + 1 ≤ 32 * (Module.finrank ℚ w.K + (NumberField.discr w.K).natAbs + 1)
  omega

theorem character_bias (x : PrimitiveDirichletFactor) :
    (character x).bound ≤ (character x).bias := by
  change 1 ≤ 32 * (x.modulus + 2)
  omega

theorem bias_bound (P : Providers F) :
    ∀ x, (profile P x).bound ≤ (profile P x).bias := by
  rintro ⟨tag,x⟩
  cases tag with
  | original => exact character_bias x
  | grand => exact (P.grand x).bias_bound
  | generalHecke => exact (P.generalHecke x).bias_bound
  | representedDedekind => exact field_bias x
  | literalDedekind => exact field_bias x
  | finiteHecke => exact (P.finiteHecke x).bias_bound
  | dirichlet => exact character_bias x
  | motivic => exact (P.motivic x).bias_bound

/-- All vectors with pairwise nonnegative products pass at every n ≥ 2. -/
theorem one_sign (P : Providers F) (x : (family F).Object)
    (h : (profile P x).Bounded) {m n : ℕ} (hn : 2 ≤ n) (w : Fin m → ℤ)
    (hw : ∀ i j, 0 ≤ w i * w j) :
    0 ≤ block (profile P x).toCode n (fun i => (w i : ℚ)) := by
  unfold block
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hg := grid_pos ((profile P x).controlled h) (bias_bound P x) n i.val j.val hn
  have hp : (0 : ℚ) ≤ (w i : ℚ) * (w j : ℚ) := by exact_mod_cast hw i j
  rw [mul_right_comm]
  exact mul_nonneg hp hg.le

/-- All eight sectors. The only remaining directions have both signs. -/
theorem mixed_sign_iff (P : Providers F) (size : ∀ x, (profile P x).Bounded) :
    PartA (C₀ P) ↔ ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
      (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
        0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ)) := by
  rw [integer_iff P size]
  constructor
  · exact fun h x m hm hd w _ => h x m hm hd w
  · intro h x m hm hd w
    by_cases hw : ∃ i j, w i * w j < 0
    · exact h x m hm hd w hw
    · exact one_sign P x (size x) (by omega : 2 ≤ 2*m) w
        (fun i j => le_of_not_gt (fun hl => hw ⟨i,j,hl⟩))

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

#print axioms URHConditional.S01Core.Full.signed_iff
#print axioms URHConditional.S01Core.Full.twice_iff
#print axioms URHConditional.S01Core.Full.integer_iff

#print axioms URHConditional.S01Core.Full.fieldRow_bounded
#print axioms URHConditional.S01Core.Full.ArithmeticInputs.sizes
#print axioms URHConditional.S01Core.Full.arithmetic_criterion

#print axioms URHConditional.S01Core.Full.one_sign
#print axioms URHConditional.S01Core.Full.mixed_sign_iff
