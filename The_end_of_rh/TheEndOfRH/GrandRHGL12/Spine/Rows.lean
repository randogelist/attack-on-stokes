import TheEndOfRH.GrandRHGL12.Spine.Arithmetic
import TheEndOfRH.GrandRHGL12.Spine.Fourier

/-!
The explicit formulas below use actual zero occurrences before any
restriction to the critical line. Both rank estimates are conditional
on the named arithmetic inputs and selected-family coverage.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate

namespace GrandRHGL12.Arithmetic.PreLean

open MeasureTheory TheEndOfRH TheEndOfRH.RHAxioms GrandRHFourier

universe u

/-- All indices on the arithmetic side are actual occurrences. -/
def fullZ (A : Profile) (W : Window) (X : ℝ) (ℓ i : ℕ) : ℂ :=
  if i = 0 then 0 else
    ∑' z : Occurrence (A.row ℓ i),
      W.mellin (point z) * (X : ℂ) ^ (point z - (1 / 2 : ℂ))

structure Good (A : Profile) (X : ℝ) (ℓ : ℕ) : Prop where
  large : 4 < X
  prime : ℓ.Prime
  active : A.cutoff < ℓ
  lower : 5 * X < (ℓ : ℝ)
  upper : (ℓ : ℝ) < 10 * X

variable {A : Profile} {W : Window} {X : ℝ} {ℓ : ℕ}

theorem Good.count_pos (g : Good A X ℓ) : 0 < twistCount ℓ := by
  have he : (3 : ℝ) < (ℓ : ℝ) := by linarith [g.lower, g.large]
  have hl : 3 < ℓ := by exact_mod_cast he
  unfold twistCount
  omega

theorem Good.count_le (g : Good A X ℓ) : (twistCount ℓ : ℝ) ≤ 5 * X := by
  have hn : 2 * twistCount ℓ ≤ ℓ := by unfold twistCount; omega
  have hr : 2 * (twistCount ℓ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hn
  linarith [g.upper]

/-- The only use of selected GrandRH. The principal term stays zero. -/
theorem fullZ_eq (h : Ready A) (hg : GRAND_RH selectedFamilies.grand)
    (g : Good A X ℓ) (i : ℕ) (hi : i < twistCount ℓ) :
    fullZ A W X ℓ i = Z (toTwistZeros h) W X ℓ i := by
  by_cases hi₀ : i = 0
  · simp [fullZ, Z, hi₀]
  have a : Active A ℓ i := ⟨g.prime, g.active, Nat.pos_of_ne_zero hi₀, hi⟩
  rw [Z_eq_occurrences h W X a, fullZ, if_neg hi₀]
  apply tsum_congr
  intro z
  have he := Complex.re_add_im (point z)
  rw [covered_line h.cover hg a z] at he
  push_cast at he
  have hp : point z - (1 / 2 : ℂ) = ((point z).im : ℂ) * Complex.I := by
    linear_combination -he
  rw [hp, zeroTerm, he]

abbrev Rows (ℓ : ℕ) := Fin (twistCount ℓ)

/-- Representatives of the even residue classes are 1,...,(ℓ−1)/2. -/
def root (ℓ : ℕ) (a : Rows ℓ) : ℂ := chi ℓ 1 (a.val + 1)

def matrix (ℓ : ℕ) (i : ℕ) (a : Rows ℓ) : ℂ := root ℓ a ^ i

/-- A character of full order separates the units. We use every
Dirichlet character only for this elementary separation argument. -/
theorem generator_separates (hp : ℓ.Prime) {x y : ZMod ℓ}
    (hx : IsUnit x) (hy : IsUnit y)
    (he : (generator ℓ hp).val x = (generator ℓ hp).val y) : x = y := by
  letI : NeZero ℓ := ⟨hp.ne_zero⟩
  let ξ := (generator ℓ hp).val
  have ht : Subgroup.zpowers ξ = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ ℓ, Nat.totient_prime hp]
    exact (generator ℓ hp).property
  have hall (χ : DirichletCharacter ℂ ℓ) : χ x = χ y := by
    have hm : χ ∈ Subgroup.zpowers ξ := by rw [ht]; exact Subgroup.mem_top _
    have hn : χ ∈ Submonoid.powers ξ := mem_powers_iff_mem_zpowers.mpr hm
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff χ ξ).mp hn
    rw [← hk]
    calc
      _ = ξ x ^ k := MulChar.pow_apply_coe ξ k hx.unit
      _ = ξ y ^ k := congrArg (fun z : ℂ => z ^ k) he
      _ = _ := (MulChar.pow_apply_coe ξ k hy.unit).symm
  apply (ZMod.inv_mul_eq_one_of_isUnit hx y).mp
  by_contra hn
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hn
  apply hχ
  rw [map_mul, ← hall χ, ← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hx x).mpr rfl, map_one]

def residue (ℓ : ℕ) (a : Rows ℓ) : ZMod ℓ := ↑(a.val + 1)

theorem residue_val (a : Rows ℓ) : (residue ℓ a).val = a.val + 1 := by
  have ha : a.val < (ℓ - 1) / 2 := a.isLt
  exact ZMod.val_natCast_of_lt (by omega : a.val + 1 < ℓ)

theorem Good.residue_unit (g : Good A X ℓ) (a : Rows ℓ) : IsUnit (residue ℓ a) := by
  letI : Fact ℓ.Prime := ⟨g.prime⟩
  apply isUnit_iff_ne_zero.mpr
  intro h
  have ha := residue_val a
  rw [h, ZMod.val_zero] at ha
  omega

theorem root_as_square (hp : ℓ.Prime) (a : Rows ℓ) :
    root ℓ a = (generator ℓ hp).val (residue ℓ a) ^ 2 := by
  rw [root, chi, evenTwist, dif_pos hp, mul_one,
    MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0)]
  <;> rfl

theorem Good.root_injective (g : Good A X ℓ) : Function.Injective (root ℓ) := by
  letI : Fact ℓ.Prime := ⟨g.prime⟩
  intro a c he
  rw [root_as_square g.prime a, root_as_square g.prime c, ← map_pow, ← map_pow] at he
  have hs := generator_separates g.prime ((g.residue_unit a).pow 2)
    ((g.residue_unit c).pow 2) he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with eq | eq
  · apply Fin.ext
    have hv := congrArg ZMod.val eq
    rw [residue_val, residue_val] at hv
    omega
  · have ha : a.val < (ℓ - 1) / 2 := a.isLt
    have hc : c.val < (ℓ - 1) / 2 := c.isLt
    have hz : (↑((a.val + 1) + (c.val + 1)) : ZMod ℓ) = 0 := by
      rw [Nat.cast_add]
      change residue ℓ a + residue ℓ c = 0
      rw [eq, neg_add_cancel]
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : a.val + 1 + (c.val + 1) < ℓ), ZMod.val_zero] at hv
    omega

theorem Good.root_period (g : Good A X ℓ) (a : Rows ℓ) :
    root ℓ a ^ twistCount ℓ = 1 := by
  have hc := g.count_pos
  unfold twistCount at hc
  obtain ⟨d, hd⟩ := g.prime.odd_of_ne_two (by omega)
  have he : 2 * twistCount ℓ = orderOf (generator ℓ g.prime).val := by
    rw [(generator ℓ g.prime).property, twistCount]
    omega
  rw [root_as_square g.prime, ← pow_mul, he]
  exact (MulChar.pow_apply_coe (generator ℓ g.prime).val
    (orderOf (generator ℓ g.prime).val) (g.residue_unit a).unit).symm.trans
      (by rw [pow_orderOf_eq_one, MulChar.one_apply_coe])

theorem Good.root_unit (g : Good A X ℓ) (a : Rows ℓ) :
    conj (root ℓ a) * root ℓ a = 1 := by
  have hn : ‖root ℓ a‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) g.count_pos.ne').mp
    rw [← norm_pow, g.root_period a, norm_one]
  rw [Complex.conj_mul', hn]
  <;> simp

/-- Literal agreement with the twists used in the Euler germs. -/
theorem Good.matrix_eq (g : Good A X ℓ) (i : ℕ) (a : Rows ℓ) :
    matrix ℓ i a = chi ℓ i (a.val + 1) := by
  rw [matrix, root_as_square g.prime, ← pow_mul, chi, evenTwist, dif_pos g.prime]
  exact (MulChar.pow_apply_coe (generator ℓ g.prime).val (2 * i) (g.residue_unit a).unit).symm

theorem Good.orthogonal (g : Good A X ℓ) : Orthogonal (twistCount ℓ) (matrix ℓ) :=
  roots_orthogonal _ g.root_injective g.root_unit g.root_period

/-- The centered explicit formula for nonprincipal twists.
In particular the zero-side expression involves no critical-line substitution.
m is pinned down as the mean by the centering identity. -/
structure Formula (A : Profile) (W : Window) (X : ℝ) (ℓ : ℕ)
    (B : Rows ℓ → ℝ) (m : ℝ) : Prop where
  positive : ∀ a, 0 ≤ B a
  mean_nonneg : 0 ≤ m
  centered : ∑ a, (B a - m) = 0
  explicitFormula : ∀ i : ℕ, 0 < i → i < twistCount ℓ →
    (Real.sqrt X : ℂ) * fullZ A W X ℓ i =
      ∑ a, ((m - B a : ℝ) : ℂ) * chi ℓ i (a.val + 1)

variable {B : Rows ℓ → ℝ} {m : ℝ}

/-- The constant vector occupies the entire Parseval mass at frequency
zero. This gives cancellation of each nonprincipal character on the
chosen representatives without a separate assumption. -/
theorem Good.cancel (g : Good A X ℓ) {i : ℕ} (hi : 0 < i) (hi' : i < twistCount ℓ) :
    (∑ a : Rows ℓ, chi ℓ i (a.val + 1)) = 0 := by
  let T := transform (matrix ℓ) (fun _ => (1 : ℝ))
  have p : (∑ j ∈ Finset.range (twistCount ℓ), ‖T j‖ ^ 2) =
      (twistCount ℓ : ℝ) * (twistCount ℓ : ℝ) := by
    dsimp only [T]
    rw [parseval _ _ g.orthogonal]
    simp [Rows]
  have h₀ : T 0 = (twistCount ℓ : ℂ) := by
    simp [T, transform, matrix, Rows]
  have hz : 0 ∈ Finset.range (twistCount ℓ) := Finset.mem_range.mpr g.count_pos
  rw [← Finset.sum_erase_add _ (fun j => ‖T j‖ ^ 2) hz, h₀, Complex.norm_natCast, pow_two] at p
  have he : (∑ j ∈ (Finset.range (twistCount ℓ)).erase 0, ‖T j‖ ^ 2) = 0 := by
    linarith only [p]
  have hm : i ∈ (Finset.range (twistCount ℓ)).erase 0 :=
    Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_range.mpr hi'⟩
  have ht : ‖T i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (‖T j‖)).mp he i hm
  have hn : ‖T i‖ = 0 := sq_eq_zero_iff.mp ht
  simpa only [T, transform, Complex.ofReal_one, one_mul, g.matrix_eq] using norm_eq_zero.mp hn

/-- The uncentered arithmetic formula. B includes the gamma term in
the representative 1. No principal-twist formula is assumed. -/
structure Explicit (A : Profile) (W : Window) (X : ℝ) (ℓ : ℕ)
    (B : Rows ℓ → ℝ) : Prop where
  positive : ∀ a, 0 ≤ B a
  eqn : ∀ i : ℕ, 0 < i → i < twistCount ℓ →
    (Real.sqrt X : ℂ) * fullZ A W X ℓ i =
      -(∑ a, (B a : ℂ) * chi ℓ i (a.val + 1))

theorem Explicit.center (H : Explicit A W X ℓ B) (g : Good A X ℓ) :
    ∃ m : ℝ, Formula A W X ℓ B m := by
  let μ : ℝ := (∑ a, B a) / (twistCount ℓ : ℝ)
  have hc : (twistCount ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.count_pos.ne'
  refine ⟨μ, H.positive, div_nonneg (Finset.sum_nonneg fun a _ => H.positive a)
    (Nat.cast_nonneg _), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [μ]
    rw [mul_comm (twistCount ℓ : ℝ), div_mul_cancel₀ _ hc, sub_self]
  · intro i hi hi'
    rw [H.eqn i hi hi']
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, g.cancel hi hi', mul_zero, zero_sub]

theorem Formula.expand (F : Formula A W X ℓ B m) (h : Ready A)
    (hg : GRAND_RH selectedFamilies.grand) (g : Good A X ℓ)
    (i : ℕ) (hi : i < twistCount ℓ) :
    (Real.sqrt X : ℂ) * Z (toTwistZeros h) W X ℓ i =
      transform (matrix ℓ) (fun a => m - B a) i := by
  rw [← fullZ_eq h hg g i hi]
  by_cases hi₀ : i = 0
  · subst i
    have hc : (∑ a, (m - B a)) = 0 := by
      calc
        _ = ∑ a, -(B a - m) := Finset.sum_congr rfl fun a _ => (neg_sub _ _).symm
        _ = 0 := by rw [Finset.sum_neg_distrib, F.centered, neg_zero]
    have hz : fullZ A W X ℓ 0 = 0 := by simp [fullZ]
    rw [hz, mul_zero]
    simp only [transform, matrix, pow_zero, mul_one]
    rw [← Complex.ofReal_sum, hc, Complex.ofReal_zero]
  · simpa only [transform, g.matrix_eq] using F.explicitFormula i (Nat.pos_of_ne_zero hi₀) hi

/-- Exact normalization of the cyclic correlation, including the zero shift. -/
theorem Formula.transform_R (F : Formula A W X ℓ B m) (h : Ready A)
    (hg : GRAND_RH selectedFamilies.grand) (g : Good A X ℓ) (b : ℕ) :
    (X : ℂ) * R (toTwistZeros h) W X ℓ b =
      transform (matrix ℓ) (fun a => (m - B a) ^ 2) b := by
  let z := Z (toTwistZeros h) W X ℓ
  let t := fun a => m - B a
  have hm : (twistCount ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr g.count_pos.ne'
  have hu := g.orthogonal
  have hs : (Real.sqrt X : ℂ) ^ 2 = (X : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ X by linarith [g.large])]
  have he :
      (X : ℂ) * (∑ i ∈ Finset.range (twistCount ℓ),
        z ((b + i) % twistCount ℓ) * conj (z i)) =
      (twistCount ℓ : ℂ) * transform (matrix ℓ) (fun a => t a ^ 2) b := by
    rw [← shifted_sum (matrix ℓ) t hu (roots_shift _ g.root_period) b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hj := Nat.mod_lt (b + i) g.count_pos
    dsimp only [t, z]
    rw [← F.expand h hg g _ hj, ← F.expand h hg g _ hi', map_mul, Complex.conj_ofReal]
    rw [← hs]
    ring
  change (X : ℂ) * ((twistCount ℓ : ℂ)⁻¹ *
    (∑ i ∈ Finset.range (twistCount ℓ), z ((b + i) % twistCount ℓ) * conj (z i))) = _
  rw [mul_left_comm, he, inv_mul_cancel_left₀ hm]

/-- Exact first correlation identity. The omitted frequency has its
own explicit term on the left. -/
theorem Formula.correlation_identity (F : Formula A W X ℓ B m) (h : Ready A)
    (hg : GRAND_RH selectedFamilies.grand) (g : Good A X ℓ) :
    X ^ 2 * (correlation (toTwistZeros h) W X ℓ + ‖R (toTwistZeros h) W X ℓ 0‖ ^ 2) =
      (twistCount ℓ : ℝ) * ∑ a, (m - B a) ^ 4 := by
  let T := transform (matrix ℓ) (fun a => (m - B a) ^ 2)
  have hX : 0 ≤ X := by linarith [g.large]
  have hzero : 0 ∈ Finset.range (twistCount ℓ) := Finset.mem_range.mpr g.count_pos
  unfold correlation
  rw [Finset.sum_erase_add _ (fun b => ‖R (toTwistZeros h) W X ℓ b‖ ^ 2) hzero]
  calc
    _ = ∑ b ∈ Finset.range (twistCount ℓ), ‖T b‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [T]
      rw [← F.transform_R h hg g b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hX, mul_pow]
    _ = _ := by
      dsimp only [T]
      rw [parseval _ _ g.orthogonal]
      simp only [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl]

/-- Positivity of the rows suffices for the bound with constant one. -/
theorem Formula.correlation_le (F : Formula A W X ℓ B m) (h : Ready A)
    (hg : GRAND_RH selectedFamilies.grand) (g : Good A X ℓ) :
    X ^ 2 * correlation (toTwistZeros h) W X ℓ ≤
      (twistCount ℓ : ℝ) * ∑ a, B a ^ 4 := by
  calc
    _ ≤ X ^ 2 * (correlation (toTwistZeros h) W X ℓ + ‖R (toTwistZeros h) W X ℓ 0‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    _ = _ := F.correlation_identity h hg g
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (centered_fourth B m F.positive F.mean_nonneg F.centered) (Nat.cast_nonneg _)

/-- A common arithmetic sufficient condition for the two ranks. -/
def FourthRows (A : Profile) : Prop :=
  ∀ W : Window, ∃ C X₀ : ℝ, 0 < C ∧ 4 < X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ ℓ : ℕ, Good A X ℓ →
      ∃ (B : Rows ℓ → ℝ) (m : ℝ), Formula A W X ℓ B m ∧
        (∑ a, B a ^ 4) ≤ C * X * (Real.log X) ^ 4

theorem logFourth_of_rows (h : Ready A) (rows : FourthRows A)
    (hg : GRAND_RH selectedFamilies.grand) : LogFourth (toTwistZeros h) := by
  intro W
  obtain ⟨C, X₀, hc, h₀, H⟩ := rows W
  refine ⟨5 * C, X₀, by positivity, h₀, ?_⟩
  intro X hx ℓ hp ha hlow hupp
  have g : Good A X ℓ := ⟨h₀.trans_le hx, hp, ha, hlow, hupp⟩
  obtain ⟨B, m, F, hb⟩ := H X hx ℓ g
  have hX : 0 < X := by linarith [g.large]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hX)
  calc
    _ ≤ _ := F.correlation_le h hg g
    _ ≤ (5 * X) * (C * X * (Real.log X) ^ 4) :=
      mul_le_mul g.count_le hb (Finset.sum_nonneg fun a _ => by positivity) (by positivity)
    _ = _ := by ring

/-! ## GL₁. Pin both the finite coefficients and the gamma contribution. -/

open NumberField.InfinitePlace

/-- Prime-ideal logarithmic derivative, grouped by the integer norm.
For n > 1 the supporting pairs are finite. -/
def oneLogCoeff (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑' p : PrimePlace K × ℕ,
    if q p.1 ^ (p.2 + 1) = n then Real.log (q p.1 : ℝ) else 0

/-- The two real-gamma shifts occur r₁+r₂ and r₂ times respectively.
The apparent singularity at Xy = 1 is off the support for X > 4. -/
def oneGamma (K : Type u) [Field K] [NumberField K] (W : Window) (X : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), W.w y *
    ((nrRealPlaces K : ℝ) + (nrComplexPlaces K : ℝ) * (1 + (X * y)⁻¹)) /
      (1 - ((X * y)⁻¹) ^ 2) / y

def oneRow (K : Type u) [Field K] [NumberField K] (W : Window) (X : ℝ)
    (ℓ : ℕ) (a : Rows ℓ) : ℝ :=
  if a.val = 0 then oneGamma K W X else
    oneLogCoeff K (a.val + 1) * W.w (((a.val + 1 : ℕ) : ℝ) / X)

/-- Classical data to formalize. The coefficient, gamma integral, and
explicit formula here have no freely chosen residue row. -/
def OneRows (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ W : Window, ∃ C X₀ : ℝ, 0 < C ∧ 5 < X₀ ∧
    (∀ y, W.w y ≤ C) ∧
    (∀ n : ℕ, 1 < n → oneLogCoeff K n ≤ C * Real.log (n : ℝ)) ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ ℓ : ℕ, Good (oneProfile K) X ℓ →
      Explicit (oneProfile K) W X ℓ (oneRow K W X ℓ) ∧
        oneGamma K W X ≤ C * Real.log X

theorem one_fourth {K : Type u} [Field K] [NumberField K] (rows : OneRows K) :
    FourthRows (oneProfile K) := by
  intro W
  obtain ⟨C, X₀, hc, h₀, hw, hcoeff, H⟩ := rows W
  let L := C + 2 * C ^ 2
  have hl : 0 < L := by dsimp only [L]; positivity
  refine ⟨5 * L ^ 4, X₀, by positivity, by linarith, ?_⟩
  intro X hx ℓ g
  let B := oneRow K W X ℓ
  obtain ⟨H₀, hgamma⟩ := H X hx ℓ g
  have hX : 5 ≤ X := h₀.le.trans hx
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hb (a : Rows ℓ) : B a ≤ L * Real.log X := by
    dsimp only [B, oneRow]
    split_ifs with ha
    · exact hgamma.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * C ^ 2)) hlog)
    · have hna : 1 < a.val + 1 := by omega
      have hn : (1 : ℝ) < ((a.val + 1 : ℕ) : ℝ) := by exact_mod_cast hna
      have hsize : ((a.val + 1 : ℕ) : ℝ) ≤ X ^ 2 := by
        have hn' : ((a.val + 1 : ℕ) : ℝ) ≤ (twistCount ℓ : ℝ) := by
          exact_mod_cast (show a.val + 1 ≤ twistCount ℓ from a.isLt)
        have hsq : 5 * X ≤ X ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hX (by linarith)
        exact hn'.trans (g.count_le.trans hsq)
      have hln := Real.log_le_log (zero_lt_one.trans hn) hsize
      rw [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at hln
      have hnlog := Real.log_nonneg hn.le
      calc
        _ ≤ C * Real.log ((a.val + 1 : ℕ) : ℝ) * C :=
          mul_le_mul (hcoeff _ hna) (hw _) (W.nonneg _) (mul_nonneg hc.le hnlog)
        _ ≤ C * (2 * Real.log X) * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln hc.le) hc.le
        _ ≤ L * Real.log X := by
          dsimp only [L]
          nlinarith only [mul_nonneg hc.le hlog]
  obtain ⟨m, F⟩ := H₀.center g
  refine ⟨B, m, F, ?_⟩
  calc
    _ ≤ ∑ _a : Rows ℓ, (L * Real.log X) ^ 4 :=
      Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (F.positive a) (hb a) 4
    _ = (twistCount ℓ : ℝ) * (L * Real.log X) ^ 4 := by
      simp [Rows, nsmul_eq_mul]
    _ ≤ (5 * X) * (L * Real.log X) ^ 4 :=
      mul_le_mul_of_nonneg_right g.count_le (by positivity)
    _ = _ := by ring

/-! ## GL₂. Symmetric-power traces and the arithmetic row bound. -/

namespace LocalTwo


def symSquare (a b : ℂ) : ℂ := a ^ 2 + a * b + b ^ 2

def symFourth (a b : ℂ) : ℂ :=
  a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4

theorem fourth_decomposition (a b : ℂ) :
    (a + b) ^ 4 =
      symFourth a b + 3 * ((a * b) * symSquare a b) + 2 * (a * b) ^ 2 := by
  unfold symFourth symSquare
  ring

private theorem fourth_norm_le (a b : ℂ) (h : ‖a * b‖ = 1) :
    ‖a + b‖ ^ 4 ≤ ‖symFourth a b‖ + 3 * ‖symSquare a b‖ + 2 := by
  have h₃ : ‖(3 : ℂ) * ((a * b) * symSquare a b)‖ = 3 * ‖symSquare a b‖ := by
    rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_mul, h, one_mul]
  have h₂ : ‖(2 : ℂ) * (a * b) ^ 2‖ = 2 := by
    rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_pow, h, one_pow, mul_one]
  rw [← Complex.norm_pow, fourth_decomposition]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  apply le_of_eq
  rw [h₃, h₂]

private theorem three_squares (u v : ℝ) :
    (u + 3 * v + 2) ^ 2 ≤ 3 * (u ^ 2 + 9 * v ^ 2 + 4) := by
  nlinarith only [sq_nonneg (u - 3 * v), sq_nonneg (u - 2), sq_nonneg (3 * v - 2)]

theorem eighth_norm_le (a b : ℂ) (h : ‖a * b‖ = 1) :
    ‖a + b‖ ^ 8 ≤ 3 * (‖symFourth a b‖ ^ 2 + 9 * ‖symSquare a b‖ ^ 2 + 4) := by
  calc
    ‖a + b‖ ^ 8 = (‖a + b‖ ^ 4) ^ 2 := by rw [← pow_mul]
    _ ≤ (‖symFourth a b‖ + 3 * ‖symSquare a b‖ + 2) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (fourth_norm_le a b h) 2
    _ ≤ _ := three_squares _ _

/-- The same estimate at every power of the local Frobenius. -/
theorem power_eighth_norm_le (a b : ℂ) (h : ‖a * b‖ = 1) (k : ℕ) :
    ‖a ^ k + b ^ k‖ ^ 8 ≤
      3 * (‖symFourth (a ^ k) (b ^ k)‖ ^ 2 + 9 * ‖symSquare (a ^ k) (b ^ k)‖ ^ 2 + 4) := by
  apply eighth_norm_le
  rw [← mul_pow, Complex.norm_pow, h, one_pow]

/-- At each index one may choose a different place, power and nonnegative
weight. The constants are independent of all three choices. -/
theorem weighted_eighth_norm_le {ι : Type*} (s : Finset ι)
    (a b : ι → ℂ) (k : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i ∈ s, ‖a i * b i‖ = 1) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * ‖a i ^ k i + b i ^ k i‖ ^ 8) ≤
      3 * ((∑ i ∈ s, w i * ‖symFourth (a i ^ k i) (b i ^ k i)‖ ^ 2) +
        9 * (∑ i ∈ s, w i * ‖symSquare (a i ^ k i) (b i ^ k i)‖ ^ 2) +
        4 * (∑ i ∈ s, w i)) := by
  calc
    _ ≤ ∑ i ∈ s, w i * (3 * (‖symFourth (a i ^ k i) (b i ^ k i)‖ ^ 2 +
          9 * ‖symSquare (a i ^ k i) (b i ^ k i)‖ ^ 2 + 4)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (power_eighth_norm_le (a i) (b i) (hd i hi) (k i)) (hw i hi)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

end LocalTwo

open LocalTwo

section Packets

variable {K : Type u} [Field K] [NumberField K] {π : CuspTwo K}

/-- Finite indices above the rational integer a.val+1. The trace of each
pair is the normalized eigenvalue of the actual chosen representative.
There is no bound on either individual Satake radius. -/
structure Packet (π : CuspTwo K) (n : ℕ) where
  size : ℕ
  place : Fin size → PrimePlace K
  k : Fin size → ℕ
  α : Fin size → ℂ
  β : Fin size → ℂ
  good : ∀ i, place i ∉ (representative π).bad
  power : ∀ i, 0 < k i
  norm_pos : ∀ i, 1 ≤ q (place i)
  index_eq : ∀ i, q (place i) ^ k i = n
  unique : Function.Injective (fun i => (place i, k i))
  trace_eq : ∀ i, eigenvalue (representative π) (place i) = α i + β i
  det_unit : ∀ i, ‖α i * β i‖ = 1
  dual : ∀ i, conj (α i + β i) = (α i)⁻¹ + (β i)⁻¹

namespace Packet

variable {n : ℕ} (P : Packet π n)

def weight (W : Window) (X : ℝ) (i : Fin P.size) : ℝ :=
  Real.log (q (P.place i) : ℝ) * W.w ((n : ℝ) / X)

theorem weight_nonneg (W : Window) (X : ℝ) (i : Fin P.size) :
    0 ≤ P.weight W X i := by
  have hn : (1 : ℝ) ≤ (q (P.place i) : ℝ) := by exact_mod_cast P.norm_pos i
  exact mul_nonneg (Real.log_nonneg hn) (W.nonneg _)

def mass (W : Window) (X : ℝ) : ℝ := ∑ i, P.weight W X i

def raw (W : Window) (X : ℝ) : ℝ :=
  ∑ i, P.weight W X i * tensorTrace (eigenvalue (representative π) (P.place i)) (P.k i)

/-- The three summands correspond to Sym⁴, Sym² and the trivial representation. -/
def energy (W : Window) (X : ℝ) : ℝ :=
  3 * ((∑ i, P.weight W X i * ‖symFourth (P.α i ^ P.k i) (P.β i ^ P.k i)‖ ^ 2) +
    9 * (∑ i, P.weight W X i * ‖symSquare (P.α i ^ P.k i) (P.β i ^ P.k i)‖ ^ 2) +
    4 * P.mass W X)

theorem mass_nonneg (W : Window) (X : ℝ) : 0 ≤ P.mass W X :=
  Finset.sum_nonneg fun i _ => P.weight_nonneg W X i

theorem energy_nonneg (W : Window) (X : ℝ) : 0 ≤ P.energy W X := by
  unfold energy
  exact mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (P.weight_nonneg W X i) (sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (P.weight_nonneg W X i) (sq_nonneg _))))
    (mul_nonneg (by norm_num) (P.mass_nonneg W X)))

theorem raw_fourth (W : Window) (X : ℝ) :
    P.raw W X ^ 4 ≤ P.mass W X ^ 3 * P.energy W X := by
  have hraw : P.raw W X =
      ∑ i, P.weight W X i * ‖P.α i ^ P.k i + P.β i ^ P.k i‖ ^ 2 := by
    unfold raw
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.trace_eq i, tensorTrace_eq_norm _ _ (P.det_unit i) (P.dual i)]
  rw [hraw]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin P.size)), 0 ≤ P.weight W X i :=
    fun i _ => P.weight_nonneg W X i
  refine (weighted_fourth_holder Finset.univ (P.weight W X)
    (fun i => ‖P.α i ^ P.k i + P.β i ^ P.k i‖ ^ 2) hw).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (P.mass_nonneg W X) 3)
  simp only [← pow_mul, show 2 * 4 = (8 : ℕ) from rfl]
  simpa only [energy, mass] using weighted_eighth_norm_le Finset.univ P.α P.β P.k
    (P.weight W X) (fun i _ => P.det_unit i) hw

end Packet

/-- Exceptional rows pay their own fourth powers. At a good row use
the actual packet, and aggregate the three nonnegative Rankin–Selberg sums.
The exceptional budget includes the real archimedean row at index one. -/
def TwoRows (π : CuspTwo K) : Prop :=
  ∀ W : Window, ∃ (N : ℕ) (L C X₀ : ℝ), 0 < L ∧ 0 < C ∧ 4 < X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ ℓ : ℕ, Good (twoProfile π) X ℓ →
      ∃ (B : Rows ℓ → ℝ) (P : ∀ a : Rows ℓ, Packet π (a.val + 1))
        (S : Finset (Rows ℓ)) (E : Rows ℓ → ℝ),
        Explicit (twoProfile π) W X ℓ B ∧
        S.card ≤ N ∧ (∀ a, 0 ≤ E a) ∧
        (∀ a ∈ S, B a ^ 4 ≤ E a) ∧
        (∀ a ∉ S, B a = (P a).raw W X) ∧
        (∀ a ∉ S, W.w (((a.val + 1 : ℕ) : ℝ) / X) ≠ 0 →
          ∀ (v : PrimePlace K) (k : ℕ), v ∉ (representative π).bad →
            0 < k → q v ^ k = a.val + 1 →
            ∃ i, (P a).place i = v ∧ (P a).k i = k) ∧
        (∀ a, (P a).mass W X ≤ L * Real.log X) ∧
        (∑ a, (P a).energy W X) ≤ C * X * Real.log X ∧
        (∑ a, E a) ≤ C * X * (Real.log X) ^ 4

theorem two_fourth (rows : TwoRows π) : FourthRows (twoProfile π) := by
  intro W
  obtain ⟨N, L, C, X₀, hl, hc, h₀, H⟩ := rows W
  refine ⟨(L ^ 3 + 1) * C, X₀, by positivity, h₀, ?_⟩
  intro X hx ℓ g
  obtain ⟨B, P, S, E, H₀, _hcard, hE, hbad, hgood, _hall, hm, hs, he⟩ := H X hx ℓ g
  obtain ⟨m, F⟩ := H₀.center g
  refine ⟨B, m, F, ?_⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith [g.large])
  have hw : 0 ≤ (L * Real.log X) ^ 3 := by positivity
  have single (a : Rows ℓ) :
      B a ^ 4 ≤ (L * Real.log X) ^ 3 * (P a).energy W X + E a := by
    by_cases ha : a ∈ S
    · exact (hbad a ha).trans (le_add_of_nonneg_left (mul_nonneg hw ((P a).energy_nonneg W X)))
    · rw [hgood a ha]
      exact ((P a).raw_fourth W X).trans
        ((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ((P a).mass_nonneg W X) (hm a) 3)
          ((P a).energy_nonneg W X)).trans (le_add_of_nonneg_right (hE a)))
  calc
    _ ≤ ∑ a, ((L * Real.log X) ^ 3 * (P a).energy W X + E a) :=
      Finset.sum_le_sum fun a _ => single a
    _ = (L * Real.log X) ^ 3 * (∑ a, (P a).energy W X) + ∑ a, E a := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (L * Real.log X) ^ 3 * (C * X * Real.log X) + C * X * (Real.log X) ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hs hw) he
    _ = _ := by ring

end Packets

/-- GL₁ target in the original API. Analytic supply, selected coverage
and the arithmetic formula must be provided for every number field. -/
theorem GL1_FIRST_CORRELATION (h : OneInputs.{u})
    (rows : ∀ (K : Type u) [Field K] [NumberField K], OneRows K) :
    GL1_Arithmetic_P0 h := by
  intro hg
  apply (gl1_reduction h).mpr
  intro K _ _
  exact logFourth_of_rows (h K) (one_fourth (rows K)) hg

/-- GL₂ target in the original API. No selected GrandRH coverage of any
symmetric power twist is used in this reduction. -/
theorem GL2_FIRST_CORRELATION (h : TwoInputs.{u})
    (rows : ∀ (K : Type u) [Field K] [NumberField K] (π : CuspTwo K), TwoRows π) :
    GL2_Arithmetic_P0 h := by
  intro hg
  apply (gl2_reduction h).mpr
  intro K _ _ π
  exact logFourth_of_rows (h K π) (two_fourth (rows K π)) hg

end GrandRHGL12.Arithmetic.PreLean
end
