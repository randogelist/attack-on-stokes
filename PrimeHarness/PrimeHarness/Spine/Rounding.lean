import PrimeHarness.Spine.Criteria
import PrimeHarness.Spine.GapCore
import PrimeHarness.Spine.Uniform

/-!
The finite checker uses only integers. The real family and the 3/4 approximation
bound belong to its correctness proof. Indices must distinguish repeated values.
-/
set_option autoImplicit false

namespace PrimeHarness

/-- All distinct pairs must be separated in both circular directions.
In particular, two different indices with the same residue cause failure. -/
def gapCheck {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (u : ι → ℤ) : Bool :=
  decide (2 ≤ M ∧ ∀ a b : ι, a ≠ b → pairGap M (u a) (u b) = true)

theorem gapCheck_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (u : ι → ℤ) :
    gapCheck M u = true ↔
      2 ≤ M ∧ ∀ a b, a ≠ b → ∀ k : ℤ,
        (2 : ℤ) ≤ |u a - u b - (M : ℤ) * k| := by
  rw [gapCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨hM, h⟩
    exact ⟨hM, fun a b hab => ((pairGap_iff M (u a) (u b)).mp (h a b hab)).2⟩
  · rintro ⟨hM, h⟩
    exact ⟨hM, fun a b hab => (pairGap_iff M (u a) (u b)).mpr ⟨hM, h a b hab⟩⟩

def Separated {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ a b, a ≠ b → ∀ k : ℤ, v a - v b ≠ (k : ℝ)

/-- The only analytic obligation for the gap checker. The integer row may
be computed by any certified enclosure method. -/
structure Rounding {ι : ℕ → Type*} (v : (d : ℕ) → ι d → ℝ) where
  row : (d : ℕ) → ℕ → ι d → ℤ
  close : ∀ d M, 2 ≤ M → ∀ a : ι d,
    |(row d M a : ℝ) - (M : ℝ) * v d a| < (3 : ℝ) / 4

/-- Reference model using exact real floors. For computation supply an
integer algorithm with its own proof of Rounding.close. -/
noncomputable def nearest {ι : ℕ → Type*} (v : (d : ℕ) → ι d → ℝ) : Rounding v where
  row d M a := ⌊(M : ℝ) * v d a + 1/2⌋
  close d M _ a := by
    have hl := Int.floor_le ((M : ℝ) * v d a + 1/2)
    have hu := Int.lt_floor_add_one ((M : ℝ) * v d a + 1/2)
    exact abs_lt.mpr ⟨by linarith only [hu], by linarith only [hl]⟩

namespace Rounding
variable {ι : ℕ → Type*} {v : (d : ℕ) → ι d → ℝ}
variable [∀ d, Fintype (ι d)] [∀ d, DecidableEq (ι d)]
variable (R : Rounding v)

def test : Test := fun d M => gapCheck M (R.row d M)

/-- A success gives a numerical margin for every possible integer offset. -/
theorem margin (d M : ℕ) (h : R.test d M = true)
    (a b : ι d) (hab : a ≠ b) (k : ℤ) :
    (1 : ℝ) / 2 < (M : ℝ) * |v d a - v d b - (k : ℝ)| := by
  obtain ⟨hM, hg⟩ := (gapCheck_iff M (R.row d M)).mp h
  have ha := abs_lt.mp (R.close d M hM a)
  have hb := abs_lt.mp (R.close d M hM b)
  have hr : (2 : ℝ) ≤
      |(R.row d M a : ℝ) - (R.row d M b : ℝ) - (M : ℝ) * (k : ℝ)| := by
    exact_mod_cast hg a b hab k
  by_contra! hsmall
  have ht : |(M : ℝ) * (v d a - v d b - (k : ℝ))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    exact hsmall
  rw [mul_sub, mul_sub] at ht
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  apply not_lt_of_ge hr
  apply abs_lt.mpr
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hl, hu]

theorem sound (d M : ℕ) (h : R.test d M = true) : Separated (v d) := by
  intro a b hab k he
  have hgap := R.margin d M h a b hab k
  rw [he] at hgap
  norm_num at hgap

/-- A fixed separated finite list stays accepted at every sufficiently large
modulus. No relation between approximations at different moduli is needed. -/
theorem eventual (d : ℕ) (h : Separated (v d)) :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → R.test d M = true := by
  obtain ⟨δ, hδ, hgap⟩ := uniform_gap (v d) h
  obtain ⟨B, hB⟩ := exists_nat_gt (4 / δ)
  refine ⟨max 2 B, ?_⟩
  intro M hM
  obtain ⟨hm, hbm⟩ := max_le_iff.mp hM
  have hBM : (B : ℝ) ≤ (M : ℝ) := by exact_mod_cast hbm
  apply (gapCheck_iff M (R.row d M)).mpr
  refine ⟨hm, ?_⟩
  intro a b hab k
  have ha := abs_lt.mp (R.close d M hm a)
  have hb := abs_lt.mp (R.close d M hm b)
  have hlarge : (4 : ℝ) < |(M : ℝ) * (v d a - v d b - (k : ℝ))| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    exact lt_of_lt_of_le ((div_lt_iff₀ hδ).mp hB)
      (mul_le_mul hBM (hgap a b hab k) hδ.le (Nat.cast_nonneg M))
  rw [mul_sub, mul_sub] at hlarge
  have hr : (2 : ℝ) ≤
      |(R.row d M a : ℝ) - (R.row d M b : ℝ) - (M : ℝ) * (k : ℝ)| := by
    by_contra! hsmall
    obtain ⟨hl, hu⟩ := abs_lt.mp hsmall
    apply not_lt_of_ge hlarge.le
    apply abs_lt.mpr
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hl, hu]
  exact_mod_cast hr

def harness : Harness where
  check := R.test
  Valid d := Separated (v d)
  sound := R.sound
  eventual := R.eventual

end Rounding
end PrimeHarness
