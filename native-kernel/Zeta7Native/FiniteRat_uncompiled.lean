import Zeta7Native.FinitePolynomial_uncompiled
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
Core-only finite rational sums and affine coefficient-list arithmetic.
Coefficients are ascending; trailing zeroes are intentionally retained.
Prepared source, not a checked Lean result.
-/

set_option autoImplicit false

namespace Zeta7Native

def sumRatFin : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + sumRatFin n (fun i => f i.succ)

theorem sumRatFin_congr {n : Nat} {f g : Fin n → Rat}
    (h : ∀ i, f i = g i) : sumRatFin n f = sumRatFin n g :=
  congrArg (sumRatFin n) (funext h)

def polyAdd : RatPolynomial → RatPolynomial → RatPolynomial
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def scalePoly (r : Rat) (p : RatPolynomial) : RatPolynomial :=
  p.map (fun c => r * c)

def mulAffine (a b : Rat) (p : RatPolynomial) : RatPolynomial :=
  polyAdd (scalePoly a p) (0 :: scalePoly b p)

private theorem add_interchange (a b c d : Rat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := Rat.add_assoc _ _ _
    _ = a + ((b + c) + d) :=
      congrArg (fun t : Rat => a + t) (Rat.add_assoc b c d).symm
    _ = a + ((c + b) + d) :=
      congrArg (fun t : Rat => a + (t + d)) (Rat.add_comm b c)
    _ = a + (c + (b + d)) :=
      congrArg (fun t : Rat => a + t) (Rat.add_assoc c b d)
    _ = (a + c) + (b + d) := (Rat.add_assoc _ _ _).symm

theorem eval_polyAdd (p q : RatPolynomial) (x : Rat) :
    evalRat (polyAdd p q) x = evalRat p x + evalRat q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalRat_nil, Rat.zero_add]
  | cons a p ih =>
      cases q with
      | nil => simp [polyAdd, evalRat_nil, Rat.add_zero]
      | cons b q =>
          simp only [polyAdd, evalRat_cons, ih, Rat.mul_add]
          exact add_interchange _ _ _ _

theorem eval_scalePoly (r : Rat) (p : RatPolynomial) (x : Rat) :
    evalRat (scalePoly r p) x = r * evalRat p x := by
  induction p with
  | nil => simp [scalePoly, evalRat_nil, Rat.mul_zero]
  | cons c cs ih =>
      change evalRat (r * c :: scalePoly r cs) x =
        r * evalRat (c :: cs) x
      simp only [evalRat_cons, ih, Rat.mul_add]
      rw [← Rat.mul_assoc x r, Rat.mul_comm x r, Rat.mul_assoc r x]

theorem eval_mulAffine (a b : Rat) (p : RatPolynomial) (x : Rat) :
    evalRat (mulAffine a b p) x = (a + x * b) * evalRat p x := by
  simp only [mulAffine, eval_polyAdd, evalRat_cons, eval_scalePoly,
    Rat.zero_add, Rat.add_mul, Rat.mul_assoc]

theorem length_polyAdd_le (p q : RatPolynomial) (d : Nat)
    (hp : p.length ≤ d) (hq : q.length ≤ d) :
    (polyAdd p q).length ≤ d := by
  induction p generalizing q d with
  | nil => simpa [polyAdd] using hq
  | cons a p ih =>
      cases q with
      | nil => simpa [polyAdd] using hp
      | cons b q =>
          cases d with
          | zero => simp at hp
          | succ d =>
              have hp' : p.length ≤ d := Nat.le_of_succ_le_succ hp
              have hq' : q.length ≤ d := Nat.le_of_succ_le_succ hq
              simpa only [polyAdd, List.length_cons] using
                Nat.succ_le_succ (ih q d hp' hq')

theorem length_scalePoly (r : Rat) (p : RatPolynomial) :
    (scalePoly r p).length = p.length := by
  simp [scalePoly]

theorem length_mulAffine_le (a b : Rat) (p : RatPolynomial) (d : Nat)
    (hp : p.length ≤ d) : (mulAffine a b p).length ≤ d + 1 := by
  unfold mulAffine
  apply length_polyAdd_le
  · rw [length_scalePoly]
    omega
  · simp only [List.length_cons, length_scalePoly]
    omega

def sumPolyFin : (n : Nat) → (Fin n → RatPolynomial) → RatPolynomial
  | 0, _ => []
  | n + 1, f => polyAdd (f 0) (sumPolyFin n (fun i => f i.succ))

theorem eval_sumPolyFin (n : Nat) (f : Fin n → RatPolynomial) (x : Rat) :
    evalRat (sumPolyFin n f) x = sumRatFin n (fun i => evalRat (f i) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumPolyFin, sumRatFin, eval_polyAdd, ih]

theorem length_sumPolyFin_le (n : Nat) (f : Fin n → RatPolynomial)
    (d : Nat) (hf : ∀ i, (f i).length ≤ d) :
    (sumPolyFin n f).length ≤ d := by
  induction n with
  | zero => simp [sumPolyFin]
  | succ n ih =>
      rw [sumPolyFin]
      exact length_polyAdd_le _ _ d (hf 0)
        (ih (fun i => f i.succ) (fun i => hf i.succ))

end Zeta7Native
