import RHRed.GIGAGP_E01.Spine.Lift
import RHRed.GIGAGP_E01.Spine.Short
import RHRed.GIGAGP.Spine.Norm
import Mathlib.Algebra.Order.Floor.Semiring

/-!
GIGA_GP E01 · Budget
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section

variable {Q : Parameters} (D : Data Q)

def gpLoose (p : ℕ) : ℝ := rowBudget D p * log p
def gpExtra : ℝ := 2 * (D.k : ℝ) + 10 * D.m + 5 * D.m * D.t
def gpProjection (p : ℕ) : ℝ :=
  (D.rowDim : ℝ) * D.m * ((D.r : ℝ) + D.k) * gpLoose D p
def gpTableCost (nt p : ℕ) : ℝ := 2 * D.gpIndex nt p + gpProjection D p

private lemma reserve_core {A B C X q : ℝ} (L : ℝ) (hc : 0 ≤ C) (hx : 0 ≤ X)
    (hq : 0 ≤ q) (h : A + 9 * q ≤ B) :
    A * (C + X) + L + 9 * q * C ≤ B * (C + X) + L := by
  linarith only [mul_le_mul_of_nonneg_right h (add_nonneg hc hx), mul_nonneg hq hx]

/-- At each prime the saving in one row covers all the extra costs per dm. -/
lemma gp_spare (p : ℕ) :
    D.gpBeta p + gpExtra D * D.gpUnit p ≤ gpLoose D p := by
  have h : D.h₂ ^ 26 + 9 * (2 * D.k + 10 * D.m + 5 * D.m * D.t) ≤ D.h₂ ^ 27 :=
    D.nat_le_of_hasLogBound
  have hc : (D.h₂ : ℝ) ^ 26 + 9 * gpExtra D ≤ (D.h₂ : ℝ) ^ 27 := by
    unfold gpExtra
    exact_mod_cast h
  have hq : 0 ≤ gpExtra D := by unfold gpExtra; positivity
  have hs : (gpRowBudget D p : ℝ) + 9 * gpExtra D * (crudeUnit p D : ℝ) ≤
      (rowBudget D p : ℝ) := by
    unfold gpRowBudget rowBudget
    try push_cast
    exact reserve_core _ (by positivity) (by positivity) hq hc
  have ht := mul_le_mul_of_nonneg_right hs (log_natCast_nonneg p)
  unfold Data.gpBeta Data.gpUnit gpLoose
  try push_cast
  linarith only [ht]

lemma gp_absorb (nt p : ℕ) :
    (2 * D.gpIndex nt p + 4 * (D.rowDim : ℝ) * D.m * D.m * D.t * D.gpUnit p) +
    (D.m * D.gpLiftCost p + D.rowDim * ((D.m : ℝ) * D.m * D.t * D.gpUnit p)) -
    2 * (D.rowDim : ℝ) * D.m * D.k * D.gpForced p ≤ gpTableCost D nt p := by
  have h := gp_spare D p
  have hq : 0 ≤ gpExtra D := by unfold gpExtra; positivity
  have hl := (le_add_of_nonneg_right (mul_nonneg hq (D.gpUnit_nonneg p))).trans h
  have hk : (1 : ℝ) ≤ D.k := by exact_mod_cast (show 1 ≤ D.k from D.k_pos)
  have hp : 0 ≤ (D.r : ℝ) + D.k - 1 := by linarith [(Nat.cast_nonneg (α := ℝ) D.r)]
  have he := add_le_add h (mul_le_mul_of_nonneg_left hl hp)
  have hc := mul_le_mul_of_nonneg_left he (show 0 ≤ (D.rowDim : ℝ) * D.m by positivity)
  unfold gpExtra at hc
  unfold gpTableCost gpProjection Data.gpLiftCost
  linarith only [hc]

def gpPrimes := (range ⌈D.x₁⌉₊).filter Nat.Prime
def gpExponent (p : ℕ) := ⌈2 * (D.rowDim : ℝ) * D.m * D.k * D.forcedPart p⌉₊
def gpPplus : ℂ := ∏ p ∈ gpPrimes D, (p : ℂ) ^ gpExponent D p

lemma gpPplus_ne : gpPplus D ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ?_
  exact_mod_cast (mem_filter.mp hp).2.ne_zero

lemma gp_forced_zero {p : ℕ} (hp : p.Prime) (hout : p ∉ gpPrimes D) :
    D.forcedPart p = 0 := by
  have hc : ⌈D.x₁⌉₊ ≤ p :=
    le_of_not_gt fun h => hout (mem_filter.mpr ⟨mem_range.mpr h, hp⟩)
  have hc' : D.x₁ ≤ (p : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  unfold Data.forcedPart
  refine sum_eq_zero fun σ _ => ?_
  unfold Data.localAsk
  refine mul_eq_zero_of_right _ ?_
  refine Eq.trans (tsum_congr ?_) (show (∑' _ : ℕ, (0 : ℝ)) = 0 by simp)
  intro e
  split_ifs with he
  · have hpow : D.x₁ ≤ (p : ℝ) ^ e := hc'.trans (le_self_pow₀ h1 he.1.ne')
    have hden : 0 < D.x₁ := Real.exp_pos _
    apply posPart_of_nonpos
    apply sub_nonpos.mpr
    calc
      _ ≤ (D.a : ℝ) / (p : ℝ) ^ e :=
        div_le_div_of_nonneg_right D.le_of_hasLogBound (by positivity)
      _ ≤ (D.a : ℝ) / D.x₁ := div_le_div_of_nonneg_left (by positivity) hden hpow
      _ ≤ _ := (D.nominalWeight_mem_Icc _).1
  · rfl

lemma gp_forced (i : PrimePadicIso) :
    ‖i.2 (gpPplus D)‖ ≤ exp (-(2 * (D.rowDim : ℝ) * D.m * D.k * D.gpForced i.1.val)) := by
  have hp := i.1.property
  have hp0 : 0 < (i.1.val : ℝ) := by exact_mod_cast hp.pos
  have ho : ∀ q ∈ gpPrimes D, q ≠ i.1.val → ‖i.2 ((q : ℂ) ^ gpExponent D q)‖ = 1 := by
    intro q hq hn
    have hq' := (mem_filter.mp hq).2
    have hd : ¬ i.1.val ∣ q := fun h => hn ((Nat.prime_dvd_prime_iff_eq hp hq').mp h).symm
    rw [map_pow, norm_pow, nat_local_norm i hq'.ne_zero,
      Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, inv_one, one_pow]
  unfold gpPplus
  rw [map_prod, norm_prod]
  by_cases hi : i.1.val ∈ gpPrimes D
  · rw [prod_eq_single_of_mem i.1.val hi ho, map_pow, norm_pow,
      nat_local_norm i hp.ne_zero, hp.factorization_self, pow_one, inv_pow]
    have hm := mul_le_mul_of_nonneg_right
      (Nat.le_ceil (2 * (D.rowDim : ℝ) * D.m * D.k * D.forcedPart i.1.val))
      (log_natCast_nonneg i.1.val)
    rw [← Real.exp_log (pow_pos hp0 (gpExponent D i.1.val)), Real.log_pow,
      ← Real.exp_neg, exp_le_exp]
    unfold Data.gpForced gpExponent
    linarith only [hm]
  · have he := prod_eq_one (s := gpPrimes D) (f := fun q => ‖i.2 ((q : ℂ) ^ gpExponent D q)‖)
      fun q hq => ho q hq (by rintro rfl; contradiction)
    rw [he]
    simp [Data.gpForced, gp_forced_zero D hp hi]

end
end GPArithmetic
