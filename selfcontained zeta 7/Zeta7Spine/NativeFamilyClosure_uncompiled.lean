import Zeta7Native.MomentFamily_uncompiled
import Zeta7Spine.CofinalLogMargin
import Zeta7Spine.RecoveryRateBudget
import Zeta7Spine.QuadraticDecay
import Zeta7Spine.SeriesIsolation.Value_uncompiled
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
Parallel native-arithmetic ZETA7 conditional receiver. The finite family
and rational contradiction are core list arithmetic, not Mathlib polynomial
or matrix objects. Real arithmetic, prime factorization and zeta series
convergence remain on the existing Mathlib analytic boundary.

The four research inputs retain the original quantifiers and constants.
RE-02/03 carry the exact normalized coefficient LCM, not a surrogate.
No original file, selected recipe, or evidence status is changed.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.NativeFamilyClosure

open Zeta7Native

def evalRatReal : RatPolynomial → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalRatReal cs x

def evalIntReal (p : IntPolynomial) (x : ℝ) : ℝ :=
  evalRatReal (p.map fun c => (c : Rat)) x

theorem evalRatReal_rat (p : RatPolynomial) (x : Rat) :
    evalRatReal p (x : ℝ) = (evalRat p x : ℝ) := by
  induction p with
  | nil => simp [evalRatReal, evalRat_nil]
  | cons c cs ih =>
      simp only [evalRatReal, evalRat_cons, Rat.cast_add, Rat.cast_mul, ih]

theorem evalIntReal_rat (p : IntPolynomial) (x : Rat) :
    evalIntReal p (x : ℝ) = (evalIntegerRat p x : ℝ) :=
  evalRatReal_rat _ _

theorem evalRatReal_scale (p : RatPolynomial) (a : Rat) (x : ℝ) :
    evalRatReal (scalePoly a p) x = (a : ℝ) * evalRatReal p x := by
  induction p with
  | nil => simp [scalePoly, evalRatReal]
  | cons c cs ih =>
      change (↑(a * c) : ℝ) + x * evalRatReal (scalePoly a cs) x =
        (a : ℝ) * ((c : ℝ) + x * evalRatReal cs x)
      rw [Rat.cast_mul, ih]
      ring

theorem evalRatReal_zero_of_leading_zero (p : RatPolynomial)
    (hz : leadingCoeffCore p = 0) (x : ℝ) : evalRatReal p x = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      by_cases ht : leadingCoeffCore cs = 0
      · have hc : c = 0 := by simpa [leadingCoeffCore, ht] using hz
        simp [evalRatReal, hc, ih ht]
      · exact False.elim (ht (by simpa [leadingCoeffCore, ht] using hz))

theorem evalRatReal_normalize_pos (p : RatPolynomial) (x : ℝ)
    (hp : 0 < evalRatReal p x) : 0 < evalRatReal (positiveNormalizeCore p) x := by
  have hn : leadingCoeffCore p ≠ 0 := by
    intro hz
    rw [evalRatReal_zero_of_leading_zero p hz x] at hp
    exact (lt_irrefl 0) hp
  have hs : (0 : Rat) < (leadingCoeffCore p).abs⁻¹ :=
    Rat.inv_pos.mpr (Rat.abs_pos_iff.mpr hn)
  rw [positiveNormalizeCore, evalRatReal_scale]
  exact mul_pos (by exact_mod_cast hs) hp

theorem evalIntReal_cleared (F : MomentFamilyCore) (k : Nat) (x : ℝ) :
    evalIntReal (F.cleared k) x =
      (F.denominator k : ℝ) * evalRatReal (F.normalized k) x := by
  unfold evalIntReal MomentFamilyCore.cleared MomentFamilyCore.denominator
  rw [cast_clearCoefficients, evalRatReal_scale, Rat.cast_natCast]

/-- The arithmetic floor is supplied directly by the Lean-core list
polynomial, not by the legacy PolynomialLattice. -/
theorem irrational_of_native_family_decay (F : MomentFamilyCore) (x c : ℝ)
    (hc : 0 < c)
    (H : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧
      0 < evalIntReal (F.cleared k) x ∧
      evalIntReal (F.cleared k) x ≤ Real.exp (-(c * (k : ℝ) ^ 2))) :
    Irrational x := by
  classical
  by_contra hn
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hn
  obtain ⟨N, hN⟩ := QuadraticDecay.quadratic_decay_threshold c hc r.den r.pos
  obtain ⟨k, hk, hpos, hupper⟩ := H N
  have hsmall := hN k hk _ hpos hupper
  have hrep : (r.num : Rat) / ((r.den : Int) : Rat) = r := by
    simpa only [Rat.divInt_eq_div, Rat.intCast_natCast] using Rat.num_divInt_den r
  have heval : (evalIntegerRat (F.cleared k) r : ℝ) =
      evalIntReal (F.cleared k) x := by
    rw [← evalIntReal_rat, hr]
  have hqpos : (0 : Rat) < evalIntegerRat (F.cleared k) r := by
    have hh : (0 : ℝ) < (evalIntegerRat (F.cleared k) r : ℝ) := heval.symm ▸ hpos
    exact_mod_cast hh
  have hqsmall : (evalIntegerRat (F.cleared k) r).abs *
      ((r.den : Int) : Rat) ^ k < 1 := by
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hqpos), Rat.intCast_natCast]
    have hreal : (evalIntegerRat (F.cleared k) r : ℝ) * (r.den : ℝ) ^ k < 1 := by
      rw [heval]
      simpa only [abs_of_pos hpos] using hsmall
    exact_mod_cast hreal
  have hb : (0 : Int) < (r.den : Int) := by exact_mod_cast r.pos
  apply F.cleared_small_contradiction k r.num (r.den : Int) hb
  · rw [hrep]
    exact Rat.ne_of_gt hqpos
  · rw [hrep]
    exact hqsmall

def fullPencilCost (F : MomentFamilyCore) (k p : Nat) : Nat :=
  (F.denominator k).factorization p

/-- RE-01: weighted Kummer-Hankel finite-difference divisibility for
the actual degree-six-weighted Bernoulli moments on ordinary Kummer classes.
The denominator-unit premise is explicit; exceptional classes are accounted
for in the aggregate recovery input. -/
structure RE01_WeightedKummerSmith : Prop where
  finite_difference_divisibility :
    ∀ (p e r n : ℕ),
      Nat.Prime p → 7 < p → 1 ≤ e → 6 ≤ r →
      ¬ ((p - 1) ∣ (2 * n + 2)) →
      Nat.Coprime p
        (weightedMomentFiniteDifferenceCore
          r ((p - 1) * p ^ (e - 1)) n).den →
      p ^ (e * (r - 6)) ∣
        (weightedMomentFiniteDifferenceCore
          r ((p - 1) * p ^ (e - 1)) n).num.natAbs

/-- RE-02: transfer local weighted Smith bounds to the full actual
harmonic pole-pencil denominator. -/
structure RE02_FullPencilSmithTransfer
    (F : MomentFamilyCore) (kummerInput : RE01_WeightedKummerSmith) where
  localSmithBound : ℕ → ℕ → ℕ
  actual_full_pencil_cost :
    ∀ k p : ℕ,
      fullPencilCost F k p ≤ localSmithBound k p

/-- RE-03 data: the exact B11 recovery interface for the actual canonical
denominator. All filter, moving-prime and exceptional costs must be included
in this same cofinal defect. -/
structure RE03Data (F : MomentFamilyCore) where
  Lsmall Llarge q : ℕ → ℕ
  eta a e : ℕ → ℝ
  w : ℝ
  denominator_split :
    ∀ k : ℕ, F.denominator k = Llarge k * Lsmall k
  nonnegative_w : 0 ≤ w
  strict_threshold : w < (25493 : ℝ) / 59940
  multiplier_bound :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        a k ≤ (333 : ℝ) / 400 + ε
  vanishing_error :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε
  exact_readout :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (Lsmall k : ℝ) / (k : ℝ) ^ (2 : ℕ) =
        a k * Zeta7Spine.RecoveryRateBudget.recoveryDefect q eta k + e k
  cofinal_recovery :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ Zeta7Spine.RecoveryRateBudget.recoveryDefect q eta k ∧
      Zeta7Spine.RecoveryRateBudget.recoveryDefect q eta k ≤ w

/-- RE-03 provider: a full-pencil Smith transfer plus its exact cofinal data. -/
structure RE03_AggregateProvider
    (F : MomentFamilyCore) (kummerInput : RE01_WeightedKummerSmith) where
  smith : RE02_FullPencilSmithTransfer F kummerInput
  data : RE03Data F

/-- RE-04: actual-zeta positivity and arbitrary-slack analytic energy
bound required by the current B11 receiver. -/
structure RE04_ActualAnalyticEnergy
    (F : MomentFamilyCore) (R : RE03Data F) : Prop where
  raw_positive :
    ∀ k : ℕ,
      0 < evalRatReal (F.raw k) Zeta7Spine.SeriesIsolation.Value.value
  arbitrary_slack :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        Real.log
          (evalRatReal (F.normalized k) Zeta7Spine.SeriesIsolation.Value.value *
              (R.Llarge k : ℝ))
          ≤ -((25493 : ℝ) / 72000 - ε) * (k : ℝ) ^ (2 : ℕ)

/-- Scalar margin and actual native integer family; no call to the original
polynomial receiver. -/
theorem strongConditionalClosure
    (F : MomentFamilyCore)
    (kummerInput : RE01_WeightedKummerSmith)
    (aggregate : RE03_AggregateProvider F kummerInput)
    (analytic : RE04_ActualAnalyticEnergy F aggregate.data) :
    Irrational Zeta7Spine.SeriesIsolation.Value.value := by
  let R := aggregate.data
  let x := Zeta7Spine.SeriesIsolation.Value.value
  let f : Nat → ℝ := fun k =>
    evalRatReal (F.normalized k) x * (R.Llarge k : ℝ)
  let v : Nat → ℝ := fun k => evalIntReal (F.cleared k) x
  have hsplit : ∀ k, 0 < R.Llarge k * R.Lsmall k := by
    intro k
    rw [← R.denominator_split k]
    exact F.denominator_pos k
  have hlarge : ∀ k, 0 < R.Llarge k := by
    intro k
    by_contra h
    have hz : R.Llarge k = 0 := Nat.eq_zero_of_not_pos h
    have hp := hsplit k
    simp [hz] at hp
  have hsmall : ∀ k, 0 < R.Lsmall k := by
    intro k
    by_contra h
    have hz : R.Lsmall k = 0 := Nat.eq_zero_of_not_pos h
    have hp := hsplit k
    simp [hz] at hp
  have hf : ∀ k, 0 < f k := by
    intro k
    exact mul_pos (evalRatReal_normalize_pos (F.raw k) x (analytic.raw_positive k))
      (Nat.cast_pos.mpr (hlarge k))
  have hv : ∀ k, v k = f k * (R.Lsmall k : ℝ) := by
    intro k
    dsimp [v, f]
    rw [evalIntReal_cleared, R.denominator_split, Nat.cast_mul]
    ring
  obtain ⟨δ, hδ, hcost⟩ :=
    RecoveryRateBudget.cofinal_zeta7_cost_margin_of_recovery
      R.q R.eta R.a R.e
      (fun k => Real.log (R.Lsmall k : ℝ) / (k : ℝ) ^ (2 : Nat))
      R.w R.nonnegative_w R.strict_threshold R.multiplier_bound
      R.vanishing_error R.exact_readout R.cofinal_recovery
  have hbudget : ∃ δ : ℝ, 0 < δ ∧
      ∀ N : Nat, ∃ k : Nat, N ≤ k ∧
        Real.log (R.Lsmall k : ℝ) ≤
          ((25493 : ℝ) / 72000 - δ) * (k : ℝ) ^ (2 : Nat) := by
    refine ⟨δ, hδ, ?_⟩
    intro N
    obtain ⟨k, hk, hc⟩ := hcost (max N 1)
    have hkpos : 0 < k := zero_lt_one.trans_le ((le_max_right N 1).trans hk)
    have hsquare : (0 : ℝ) < (k : ℝ) ^ (2 : Nat) :=
      pow_pos (Nat.cast_pos.mpr hkpos) _
    exact ⟨k, (le_max_left N 1).trans hk, (div_le_iff₀ hsquare).mp hc⟩
  obtain ⟨c, hc, hdecay⟩ := CofinalLogMargin.cofinal_decay_of_exists_strict_log_margin
    f v R.Lsmall ((25493 : ℝ) / 72000)
    hf hsmall hv analytic.arbitrary_slack hbudget
  exact irrational_of_native_family_decay F x c hc hdecay

end Zeta7Spine.NativeFamilyClosure
