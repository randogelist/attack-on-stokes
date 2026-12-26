import MasterPackage.HardyLittlewood.RoughFourth.Spine.Atoms
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Window

/-!
# Positivity from two fixed prime intervals

The estimates in PrimeWindows involve ordinary primes only. There is no
roughness parameter in these three prime sums or products.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace MasterPackage.HardyLittlewood.RoughFourth

def rootSet (X : ℕ) : Finset ℕ :=
  (Finset.range (3*X+1)).filter (fun p => p.Prime ∧ p^2 ≤ 3*X)

def rootMass (X : ℕ) : ℝ :=
  Real.log (X : ℝ) * ∏ p ∈ rootSet X, (1 - 1 / (p : ℝ))

def early (X : ℕ) : Finset ℕ :=
  (rootSet X).filter (fun q =>
    X < q^6 ∧ 9/50 ≤ logScale X q ∧ logScale X q ≤ 3/10)

def late (X : ℕ) : Finset ℕ :=
  (rootSet X).filter (fun p => X < p^4 ∧ 3/10 < logScale X p)

structure PrimeWindows (X : ℕ) : Prop where
  lower : 1 ≤ rootMass X
  upper : rootMass X ≤ 6/5
  early_le : 9/20 ≤ odds (early X)
  late_le : 9/20 ≤ odds (late X)

private def smallSet (j X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun p => p.Prime ∧ p^j ≤ X)

theorem rootMass_eq {j X : ℕ} (hj : 2 ≤ j) :
    rootMass X = Real.log (X:ℝ) * smallProduct j X * law (modelPrimes j X) ∅ := by
  have hd : Disjoint (smallSet j X) (modelPrimes j X) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.2) (Finset.mem_filter.mp hq).2.2.1
  have hu : rootSet X = smallSet j X ∪ modelPrimes j X := by
    ext p
    simp only [rootSet, smallSet, modelPrimes, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hl, hp, hr⟩
      by_cases h : p^j ≤ X
      · have h₁ : p^1 ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
        rw [pow_one] at h₁
        exact Or.inl ⟨by omega, hp, h⟩
      · exact Or.inr ⟨hl, hp, lt_of_not_ge h, hr⟩
    · rintro (⟨hl, hp, hm⟩ | ⟨hl, hp, _, hr⟩)
      · have h₂ : p^2 ≤ p^j := Nat.pow_le_pow_right hp.pos hj
        exact ⟨by omega, hp, by omega⟩
      · exact ⟨hl, hp, hr⟩
  rw [rootMass, hu, Finset.prod_union hd]
  simp only [law, Finset.prod_empty, one_mul, Finset.sdiff_empty, smallProduct,
    smallSet, mul_assoc]

private theorem scale_nonneg {X : ℕ} (hX : 1 < X) (j : ℕ) :
    0 ≤ Real.log (X:ℝ) * smallProduct j X := by
  apply mul_nonneg (Real.log_pos (by exact_mod_cast hX)).le
  unfold smallProduct
  apply Finset.prod_nonneg
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hprime.one_le
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).2 (by simpa using hp₁))

private theorem early_sub {X j : ℕ} (hj : 6 ≤ j) : early X ⊆ modelPrimes j X := by
  intro q hq
  obtain ⟨hr, hq₆, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrg, hp, hrt⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hrg, hp, hq₆.trans_le (Nat.pow_le_pow_right hp.pos hj), hrt⟩

private theorem late_sub {X j : ℕ} (hj : 6 ≤ j) : late X ⊆ modelPrimes j X := by
  intro p hp
  obtain ⟨hr, hp₄, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hrg, hprime, hrt⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hrg, hprime,
    hp₄.trans_le (Nat.pow_le_pow_right hprime.pos (by omega)), hrt⟩

private theorem bands_lt {X : ℕ} (hX : 1 < X) :
    ∀ q ∈ early X, ∀ p ∈ late X, q < p := by
  intro q hq p hp
  have hu := (Finset.mem_filter.mp hq).2.2.2
  obtain ⟨hr, _, hl⟩ := Finset.mem_filter.mp hp
  have hprime : p.Prime := (Finset.mem_filter.mp hr).2.1
  by_contra! h
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hle : logScale X p ≤ logScale X q :=
    div_le_div_of_nonneg_right (Real.log_le_log hp0 (by exact_mod_cast h))
      (Real.log_pos (by exact_mod_cast hX)).le
  exact hl.not_ge (hle.trans hu)

private def debit (X : ℕ) (t : Finset ℕ) : ℝ :=
  (if t = ∅ then 1 else 0) - V X t

private theorem debit_eq (X : ℕ) (s : Finset ℕ) :
    expect s (debit X) = law s ∅ - expect s (V X) := by
  unfold debit expect
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp

theorem finite_w_lower {j X : ℕ} (hj : 6 ≤ j) (hX : 1 < X) :
    rootMass X * (1 + odds (late X)) - 1 ≤ w j X := by
  have hh : ∀ p ∈ late X, 1 ≤ U j X {p} :=
    fun p hp => (U_single_high j (Finset.mem_filter.mp hp).2.1).ge
  have hem : U j X ∅ = 1 := by simp [U, belowQuarter]
  have hw := expect_single_lower (model_gt_one (j := j) (X := X)) (late_sub hj)
    hem hh (fun t _ => U_nonneg j X t)
  rw [rootMass_eq (j := j) (by omega), mul_assoc, w]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hw (scale_nonneg hX j)) le_rfl

theorem finite_e_lower {j X : ℕ} (hj : 6 ≤ j) (hX : 1 < X) :
    1 - rootMass X + rootMass X * (odds (early X) * odds (late X)) ≤ e j X := by
  have hd : debit X ∅ = 0 := by simp [debit, V, belowRoot]
  have hpair : ∀ q ∈ early X, ∀ p ∈ late X, 1 ≤ debit X {q,p} := by
    intro q hq p hp
    have hq1 := model_gt_one q (early_sub hj hq)
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
    have hv := V_two_large hX hq1 (bands_lt hX q hq p hp) hp₂
      (Finset.mem_filter.mp hq).2.2.1
    simp [debit, hv]
  have hnn : ∀ t ∈ (modelPrimes j X).powerset, t ≠ ∅ → 0 ≤ debit X t := by
    intro t ht hn
    simp [debit, hn, V_model_nonpos ht hn]
  have ht := expect_pairs_lower (model_gt_one (j := j) (X := X))
    (early_sub hj) (late_sub hj) (bands_lt hX) hd hpair hnn
  rw [debit_eq] at ht
  have hm := mul_le_mul_of_nonneg_left ht (scale_nonneg hX j)
  rw [rootMass_eq (j := j) (by omega), e]
  linarith only [hm]

theorem PrimeWindows.lower_bounds {X j : ℕ} (H : PrimeWindows X)
    (hj : 6 ≤ j) (hX : 1 < X) :
    9/20 ≤ w j X ∧ 1/25 ≤ e j X := by
  have hpos : 0 ≤ rootMass X := zero_le_one.trans H.lower
  have hw := mul_le_mul_of_nonneg_left H.late_le hpos
  have hprod : (1:ℝ)/5 ≤ odds (early X) * odds (late X) := by
    have h := mul_le_mul H.early_le H.late_le (by norm_num)
      (by linarith only [H.early_le] : 0 ≤ odds (early X))
    linarith only [h]
  have he := mul_le_mul_of_nonneg_left hprod hpos
  constructor
  · linarith only [hw, H.lower, finite_w_lower hj hX]
  · linarith only [he, H.upper, finite_e_lower hj hX]

theorem PrimeWindows.positive {X j : ℕ} {S : ℝ} (H : PrimeWindows X)
    (hj : 6 ≤ j) (hX : 1 < X) (hS : 0 < S) :
    0 < benchA S j X ∧ 0 < benchB S j X := by
  obtain ⟨hw, he⟩ := H.lower_bounds hj hX
  have hw' : 0 < w j X := by linarith
  have he' : 0 < e j X := by linarith
  unfold benchA benchB
  constructor <;> positivity

end MasterPackage.HardyLittlewood.RoughFourth
