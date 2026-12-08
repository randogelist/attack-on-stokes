import Zeta7Native.PoleMomentPencil_uncompiled
import Zeta7Native.CoefficientClearing_uncompiled
import Zeta7Native.DenominatorClearing_uncompiled

/-!
Native finite canonical normalization of the actual ZETA7 pencil.
Use the LAST NONZERO coefficient (not the last stored coefficient),
its absolute value, and the LCM of the reduced normalized denominators.
Zero and trailing-zero representations follow the original conventions.
This module is a core-only source candidate, not an elaborated result.
-/

set_option autoImplicit false

namespace Zeta7Native

def ratCoefficient : RatPolynomial → Nat → Rat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n + 1 => ratCoefficient cs n

theorem ratCoefficient_zero_outside (p : RatPolynomial) (n : Nat)
    (hn : p.length ≤ n) : ratCoefficient p n = 0 := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
      cases n with
      | zero => simp at hn
      | succ n => exact ih n (Nat.le_of_succ_le_succ hn)

theorem mem_ratCoefficient (p : RatPolynomial) (n : Nat)
    (hn : n < p.length) : ratCoefficient p n ∈ p := by
  induction p generalizing n with
  | nil => simp at hn
  | cons c cs ih =>
      cases n with
      | zero => exact List.mem_cons.mpr (Or.inl rfl)
      | succ n => exact List.mem_cons.mpr
          (Or.inr (ih n (Nat.lt_of_succ_lt_succ hn)))

theorem exists_ratCoefficient_of_mem (p : RatPolynomial) (r : Rat)
    (hr : r ∈ p) : ∃ n : Nat, n < p.length ∧ ratCoefficient p n = r := by
  induction p with
  | nil => simp at hr
  | cons c cs ih =>
      rcases List.mem_cons.mp hr with h | h
      · exact ⟨0, Nat.zero_lt_succ _, h.symm⟩
      · obtain ⟨n, hn, he⟩ := ih h
        exact ⟨n + 1, Nat.succ_lt_succ hn, he⟩

/-- All indices, including the zero extension beyond the stored list. -/
theorem commonDenominator_dvd_iff_allCoeffs (p : RatPolynomial) (d : Nat) :
    commonDenominator p ∣ d ↔ ∀ n : Nat, (ratCoefficient p n).den ∣ d := by
  rw [commonDenominator_dvd_iff]
  constructor
  · intro h n
    by_cases hn : n < p.length
    · exact h _ (mem_ratCoefficient p n hn)
    · rw [ratCoefficient_zero_outside p n (Nat.le_of_not_gt hn)]
      simp
  · intro h r hr
    obtain ⟨n, _, he⟩ := exists_ratCoefficient_of_mem p r hr
    rw [← he]
    exact h n

/-- A trailing zero must never be treated as the leading coefficient. -/
def leadingCoeffCore : RatPolynomial → Rat
  | [] => 0
  | c :: cs =>
      let a := leadingCoeffCore cs
      if a = 0 then c else a

theorem evalRat_eq_zero_of_leadingCoeff_zero (p : RatPolynomial)
    (hz : leadingCoeffCore p = 0) (x : Rat) : evalRat p x = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      by_cases ht : leadingCoeffCore cs = 0
      · have hc : c = 0 := by simpa [leadingCoeffCore, ht] using hz
        rw [evalRat_cons, ih ht, hc, Rat.mul_zero, Rat.add_zero]
      · have hn : leadingCoeffCore cs = 0 := by
          simpa [leadingCoeffCore, ht] using hz
        exact False.elim (ht hn)

/-- Absolute leading coefficient, rather than a signed monic scaling. -/
def positiveNormalizeCore (p : RatPolynomial) : RatPolynomial :=
  scalePoly (leadingCoeffCore p).abs⁻¹ p

theorem positiveNormalizeCore_length (p : RatPolynomial) :
    (positiveNormalizeCore p).length = p.length :=
  length_scalePoly _ _

theorem eval_positiveNormalizeCore (p : RatPolynomial) (x : Rat) :
    evalRat (positiveNormalizeCore p) x =
      (leadingCoeffCore p).abs⁻¹ * evalRat p x :=
  eval_scalePoly _ _ _

theorem eval_positiveNormalizeCore_pos (p : RatPolynomial) (x : Rat)
    (hpos : 0 < evalRat p x) : 0 < evalRat (positiveNormalizeCore p) x := by
  have hn : leadingCoeffCore p ≠ 0 := by
    intro hz
    rw [evalRat_eq_zero_of_leadingCoeff_zero p hz x] at hpos
    exact Rat.lt_irrefl hpos
  rw [eval_positiveNormalizeCore]
  exact Rat.mul_pos (Rat.inv_pos.mpr (Rat.abs_pos_iff.mpr hn)) hpos

private theorem cast_cleared_list (p : RatPolynomial) (d : Nat)
    (hd : ∀ r ∈ p, r.den ∣ d) :
    (p.map (fun r => ((d : Rat) * r).num)).map (fun c : Int => (c : Rat)) =
      scalePoly (d : Rat) p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      have hc := hd c (List.mem_cons.mpr (Or.inl rfl))
      have ht : ∀ r ∈ cs, r.den ∣ d :=
        fun r hr => hd r (List.mem_cons.mpr (Or.inr hr))
      change ((((d : Rat) * c).num : Int) : Rat) ::
          ((cs.map (fun r => ((d : Rat) * r).num)).map (fun a : Int => (a : Rat))) =
        (d : Rat) * c :: scalePoly (d : Rat) cs
      rw [intCast_num_mul_of_den_dvd c d hc, ih ht]

/-- Every stored coefficient is cleared exactly by the canonical LCM. -/
theorem cast_clearCoefficients (p : RatPolynomial) :
    (clearCoefficients p).map (fun c : Int => (c : Rat)) =
      scalePoly (commonDenominator p : Rat) p := by
  unfold clearCoefficients
  exact cast_cleared_list p (commonDenominator p)
    ((commonDenominator_dvd_iff p (commonDenominator p)).mp dvd_rfl)

theorem clearCoefficients_length (p : RatPolynomial) :
    (clearCoefficients p).length = p.length := by
  simp [clearCoefficients]

theorem eval_clearCoefficients (p : RatPolynomial) (x : Rat) :
    evalIntegerRat (clearCoefficients p) x =
      (commonDenominator p : Rat) * evalRat p x := by
  rw [evalIntegerRat, cast_clearCoefficients, eval_scalePoly]

private theorem coefficient_clearWith (p : RatPolynomial) (d i : Nat) :
    coefficient (p.map (fun r => ((d : Rat) * r).num)) i =
      ((d : Rat) * ratCoefficient p i).num := by
  induction p generalizing i with
  | nil => simp [coefficient, ratCoefficient, Rat.mul_zero]
  | cons c cs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem coefficient_clearCoefficients (p : RatPolynomial) (i : Nat) :
    coefficient (clearCoefficients p) i =
      ((commonDenominator p : Rat) * ratCoefficient p i).num :=
  coefficient_clearWith p (commonDenominator p) i

def normalizedMomentCore {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat) :
    RatPolynomial :=
  positiveNormalizeCore (momentDeterminantCore W poles)

def fullPencilDenominatorCore {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) : Nat :=
  commonDenominator (normalizedMomentCore W poles)

def clearedMomentCore {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat) :
    IntPolynomial :=
  clearCoefficients (normalizedMomentCore W poles)

theorem fullPencilDenominatorCore_pos {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) : 0 < fullPencilDenominatorCore W poles :=
  commonDenominator_pos _

theorem fullPencilDenominatorCore_dvd_iff {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (d : Nat) :
    fullPencilDenominatorCore W poles ∣ d ↔
      ∀ n : Nat, (ratCoefficient (normalizedMomentCore W poles) n).den ∣ d :=
  commonDenominator_dvd_iff_allCoeffs _ _

theorem clearedMomentCore_length_le {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) : (clearedMomentCore W poles).length ≤ h + 1 := by
  unfold clearedMomentCore normalizedMomentCore
  rw [clearCoefficients_length, positiveNormalizeCore_length]
  exact momentDeterminantCore_length_le W poles

theorem clearedMomentCore_eval {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (x : Rat) :
    evalIntegerRat (clearedMomentCore W poles) x =
      (fullPencilDenominatorCore W poles : Rat) *
        evalRat (normalizedMomentCore W poles) x :=
  eval_clearCoefficients _ _

/-- Nonzero readout alone is sufficient for the rational lattice floor. -/
theorem clearedMomentCore_floor_of_ne_zero {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (a b : Int) (hb : 0 < b)
    (hne : evalIntegerRat (clearedMomentCore W poles)
      ((a : Rat) / (b : Rat)) ≠ 0) :
    1 ≤ (evalIntegerRat (clearedMomentCore W poles)
      ((a : Rat) / (b : Rat))).abs * (b : Rat) ^ h :=
  rational_polynomial_floor_core _ a b h hb
    (clearedMomentCore_length_le W poles) hne

/-- Native rational lattice obstruction for the SAME finite determinant,
normalization and canonical denominator. It is not a zeta irrationality
claim: a real-to-rational identification and asymptotic providers are needed. -/
theorem clearedMomentCore_rational_floor {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (a b : Int) (hb : 0 < b)
    (hpos : 0 < evalRat (momentDeterminantCore W poles) ((a : Rat) / (b : Rat))) :
    1 ≤ (evalIntegerRat (clearedMomentCore W poles)
      ((a : Rat) / (b : Rat))).abs * (b : Rat) ^ h := by
  have hn : 0 < evalRat (normalizedMomentCore W poles) ((a : Rat) / (b : Rat)) :=
    eval_positiveNormalizeCore_pos _ _ hpos
  have hd : 0 < (fullPencilDenominatorCore W poles : Rat) :=
    Rat.natCast_pos.mpr (fullPencilDenominatorCore_pos W poles)
  have hc : 0 < evalIntegerRat (clearedMomentCore W poles)
      ((a : Rat) / (b : Rat)) := by
    rw [clearedMomentCore_eval]
    exact Rat.mul_pos hd hn
  exact rational_polynomial_floor_core _ a b h hb
    (clearedMomentCore_length_le W poles) (Rat.ne_of_gt hc)

end Zeta7Native
