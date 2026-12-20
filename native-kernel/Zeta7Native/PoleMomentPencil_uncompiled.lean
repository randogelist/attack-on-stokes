import Zeta7Native.N04N05_uncompiled

/-!
N04/N05 native pole-moment pencil: finite synthetic division by the
monic linear pole factors, residue products, and the actual rational
intercept/slope construction. Ascending coefficient lists may retain
trailing zeroes. This module is a prepared core-only candidate.

The old Mathlib polynomial quotient and moment definitions are NOT
replaced here. Their exact compatibility (including quotient uniqueness)
and the analytic interpretation of the moment pencil remain separate.
-/

set_option autoImplicit false

namespace Zeta7Native

/-- Remainder and quotient for division by X - r, in ascending order. -/
def syntheticSplit (r : Rat) : RatPolynomial → Rat × RatPolynomial
  | [] => (0, [])
  | [c] => (c, [])
  | c :: d :: ds =>
      let t := syntheticSplit r (d :: ds)
      (c + r * t.1, t.1 :: t.2)

private theorem horner_split_step (c r x a q : Rat) :
    c + x * (a + (x - r) * q) =
      (c + r * a) + (x - r) * (a + x * q) := by
  have h : r + (x - r) = x := by
    rw [Rat.add_comm r (x - r), Rat.sub_add_cancel]
  symm
  calc
    (c + r * a) + (x - r) * (a + x * q) =
        c + ((r * a + (x - r) * a) + (x - r) * (x * q)) := by
      rw [Rat.mul_add, Rat.add_assoc c, ← Rat.add_assoc (r * a)]
    _ = c + (x * a + (x - r) * (x * q)) := by
      rw [← Rat.add_mul r (x - r) a, h]
    _ = c + (x * a + x * ((x - r) * q)) := by
      rw [← Rat.mul_assoc (x - r) x q, Rat.mul_comm (x - r) x,
        Rat.mul_assoc x (x - r) q]
    _ = c + x * (a + (x - r) * q) := by rw [Rat.mul_add]

/-- Exact rational evaluation of the synthetic-division decomposition. -/
theorem syntheticSplit_eval (r : Rat) (p : RatPolynomial) (x : Rat) :
    evalRat p x =
      (syntheticSplit r p).1 + (x - r) * evalRat (syntheticSplit r p).2 x := by
  induction p with
  | nil => simp [syntheticSplit, evalRat_nil, Rat.mul_zero, Rat.add_zero]
  | cons c cs ih =>
      cases cs with
      | nil =>
          simp [syntheticSplit, evalRat_cons, evalRat_nil, Rat.mul_zero, Rat.add_zero]
      | cons d ds =>
          change c + x * evalRat (d :: ds) x =
            (c + r * (syntheticSplit r (d :: ds)).1) +
              (x - r) * evalRat
                ((syntheticSplit r (d :: ds)).1 :: (syntheticSplit r (d :: ds)).2) x
          rw [ih, evalRat_cons]
          exact horner_split_step c r x _ _

/-- The synthetic remainder is precisely the evaluation at the pole. -/
theorem syntheticSplit_remainder (r : Rat) (p : RatPolynomial) :
    (syntheticSplit r p).1 = evalRat p r := by
  have h := syntheticSplit_eval r p r
  simpa only [Rat.sub_self, Rat.zero_mul, Rat.add_zero] using h.symm

/-- Each monic linear division drops one stored coefficient when nonempty. -/
theorem syntheticSplit_length (r : Rat) (p : RatPolynomial) :
    (syntheticSplit r p).2.length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      cases cs with
      | nil => rfl
      | cons d ds =>
          change ((syntheticSplit r (d :: ds)).1 ::
            (syntheticSplit r (d :: ds)).2).length = (c :: d :: ds).length - 1
          simp only [List.length_cons] at ih ⊢
          omega

/-- Repeated monic division, with one stored degree removed per pole. -/
def quotientByRoots : List Rat → RatPolynomial → RatPolynomial
  | [], p => p
  | r :: rs, p => quotientByRoots rs (syntheticSplit r p).2

theorem quotientByRoots_length (rs : List Rat) (p : RatPolynomial) :
    (quotientByRoots rs p).length = p.length - rs.length := by
  induction rs generalizing p with
  | nil => simp [quotientByRoots]
  | cons r rs ih =>
      rw [quotientByRoots, ih, syntheticSplit_length, List.length_cons]
      omega

/-- Multiplication by X^n. -/
def shiftPoly : Nat → RatPolynomial → RatPolynomial
  | 0, p => p
  | n + 1, p => 0 :: shiftPoly n p

/-- Multiply by a prescribed number of copies of X+a. -/
def mulMonicPower (a : Rat) : Nat → RatPolynomial → RatPolynomial
  | 0, p => p
  | n + 1, p => mulAffine a 1 (mulMonicPower a n p)

/-- The finite numerator weight for a list of zero locations.
The compatibility input for a Finset must enumerate each zero once. -/
def weightCore (zeros : List Nat) (multiplicity : Nat) : RatPolynomial :=
  zeros.foldl (fun p (a : Nat) => mulMonicPower ((a : Rat) ^ (2 : Nat)) multiplicity p) [1]

def poleRoots : (h : Nat) → (Fin h → Nat) → List Rat
  | 0, _ => []
  | h + 1, poles =>
      -((poles 0 : Rat) ^ (2 : Nat)) ::
        poleRoots h (fun i => poles i.succ)

def productRatFin : (h : Nat) → (Fin h → Rat) → Rat
  | 0, _ => 1
  | h + 1, f => f 0 * productRatFin h (fun i => f i.succ)

def quotientMomentCore {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat)
    (n : Nat) : RatPolynomial :=
  quotientByRoots (poleRoots h poles) (shiftPoly n W)

/-- The exact derivative-denominator product, omitting the selected pole. -/
def residueDenominatorCore {h : Nat} (poles : Fin h → Nat)
    (j : Fin h) : Rat :=
  productRatFin h (fun l =>
    if l = j then 1
    else (poles l : Rat) ^ (2 : Nat) - (poles j : Rat) ^ (2 : Nat))

def residueCore {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat)
    (n : Nat) (j : Fin h) : Rat :=
  evalRat (shiftPoly n W) (-((poles j : Rat) ^ (2 : Nat))) /
    residueDenominatorCore poles j

def momentInterceptCore {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat)
    (n : Nat) : Rat :=
  polynomialMomentCore (quotientMomentCore W poles n) +
    sumRatFin h (fun j => residueCore W poles n j *
      (-((poles j : Rat) ^ (6 : Nat)) * harmonicSevenCore (poles j) +
        1 / (2 * (poles j : Rat)) - 1 / 6))

def momentSlopeCore {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat)
    (n : Nat) : Rat :=
  sumRatFin h (fun j => residueCore W poles n j * (poles j : Rat) ^ (6 : Nat))

def interceptMatrixCore {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) : RatMatrix h :=
  fun i j => momentInterceptCore W poles (i.val + j.val)

def slopeMatrixCore {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) : RatMatrix h :=
  fun i j => momentSlopeCore W poles (i.val + j.val)

def momentDeterminantCore {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) : RatPolynomial :=
  affineDet h (interceptMatrixCore W poles) (slopeMatrixCore W poles)

theorem momentDeterminantCore_length_le {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) :
    (momentDeterminantCore W poles).length ≤ h + 1 :=
  affineDet_length_le h (interceptMatrixCore W poles) (slopeMatrixCore W poles)

/-- Native rational evaluation, with no imported matrix or polynomial API. -/
theorem momentDeterminantCore_eval {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (x : Rat) :
    evalRat (momentDeterminantCore W poles) x =
      rationalDet h (fun i j =>
        momentInterceptCore W poles (i.val + j.val) +
          x * momentSlopeCore W poles (i.val + j.val)) :=
  eval_affineDet h (interceptMatrixCore W poles) (slopeMatrixCore W poles) x

end Zeta7Native
