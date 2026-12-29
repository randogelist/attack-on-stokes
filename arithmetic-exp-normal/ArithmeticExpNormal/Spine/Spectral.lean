import Mathlib

/-!
BX07. Arithmetic classification of entries of a matrix exponential.

The executable part uses lists of rational coefficients and rational
matrices. The hypotheses of BX07 separate the polynomial identities,
the spectral representation, and the independence of exponentials.
The Vandermonde argument and the two branches of the decision are proved
below. No complex eigenvalue is supplied to the executable test.
-/

namespace ArithmeticExpNormal
namespace Spectral

abbrev ZMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
abbrev QMat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ

variable {d : ℕ}

/- Ascending coefficient order. Zero has the empty representation. -/
namespace Coeff

abbrev Vec := List ℚ

def trim (a : Vec) : Vec :=
  (a.reverse.dropWhile (fun x => x == 0)).reverse

def plusAux : Vec → Vec → Vec
  | [], b => b
  | a :: as', [] => a :: as'
  | a :: as', b :: bs => (a + b) :: plusAux as' bs

def plus (a b : Vec) : Vec := trim (plusAux a b)

def scale (c : ℚ) (a : Vec) : Vec := trim (a.map (fun x => c * x))

def times (a b : Vec) : Vec :=
  a.foldr (fun x r => plus (scale x b) (0 :: r)) []

def lead (a : Vec) : ℚ := a.getLast?.getD 0

def diffAux (k : ℕ) : Vec → Vec
  | [] => []
  | a :: r => ((k : ℚ) * a) :: diffAux (k + 1) r

def diff (a : Vec) : Vec := trim (diffAux 1 a.tail)

/-- One long division takes at most the initial dividend length many
    strict degree decreases. Explicit fuel makes the program total. -/
def divAux (b : Vec) : ℕ → Vec → Vec → Vec × Vec
  | 0, q, r => (q, r)
  | n+1, q, r =>
    if b.length = 0 ∨ r.length < b.length then (q, r)
    else
      let t := List.replicate (r.length - b.length) (0 : ℚ) ++ [lead r / lead b]
      divAux b n (plus q t) (plus r (scale (-1) (times t b)))

def divide (a b : Vec) : Vec × Vec := divAux b a.length [] a

/-- Return a gcd and the coefficient of the *second* original polynomial
    in its Bézout expression. -/
def bezAux : ℕ → Vec → Vec → Vec → Vec → Vec × Vec
  | 0, a, _, u, _ => (a, u)
  | k+1, a, b, u, v =>
    if b.length = 0 then (a, u)
    else
      let qr := divide a b
      bezAux k b qr.2 v (plus u (scale (-1) (times qr.1 v)))

def bez (a b : Vec) : Vec × Vec :=
  let raw := bezAux (a.length + b.length + 1) a b [] [1]
  let c := (lead raw.1)⁻¹
  (scale c raw.1, scale c raw.2)

/-- Squarefree part of the monic characteristic polynomial and inverse
    derivative modulo that part. -/
def setup (p : Vec) : Vec × Vec :=
  let g := (divide p (bez p (diff p)).1).1
  (g, (bez g (diff g)).2)

def eval (p : Vec) (A : QMat d) : QMat d :=
  p.foldr (fun c (R : QMat d) => c • (1 : QMat d) + A * R) (0 : QMat d)

end Coeff

def rat (A : ZMat d) : QMat d :=
  Matrix.of (fun i j => (A i j : ℚ))

/-- Faddeev–LeVerrier recurrence, with newest coefficient first. -/
def charLoop (A : QMat d) : ℕ → QMat d × Coeff.Vec
  | 0 => (1, [1])
  | n+1 =>
    let prev := charLoop A n
    let B := A * prev.1
    let c := -(Matrix.trace B) / ((n + 1 : ℕ) : ℚ)
    (B + c • (1 : QMat d), c :: prev.2)

def polynomials (A : ZMat d) : Coeff.Vec × Coeff.Vec :=
  Coeff.setup (charLoop (rat A) d).2

def iterateStep (g h : Coeff.Vec) (B : QMat d) : ℕ → QMat d
  | 0 => B
  | n+1 =>
    let S := iterateStep g h B n
    S - Coeff.eval g S * Coeff.eval h S

def lifted (A : ZMat d) (n : ℕ) : QMat d :=
  let gh := polynomials A
  iterateStep gh.1 gh.2 (rat A) n

def residual (A : ZMat d) (n : ℕ) : QMat d :=
  Coeff.eval (polynomials A).1 (lifted A n)

def semisimple (A : ZMat d) : QMat d := lifted A (Nat.clog 2 d)

def correction (A : ZMat d) : QMat d := rat A - semisimple A

/-- Finite Taylor polynomial through degree d−1, evaluated backwards. -/
def finiteExp (V : QMat d) (b : ℕ) : QMat d :=
  (List.range (d - 1)).foldr
    (fun k (H : QMat d) => 1 + (((b : ℚ) * ((k + 1 : ℕ) : ℚ))⁻¹) • (V * H)) (1 : QMat d)

def factor (A : ZMat d) (b : ℕ) : QMat d := finiteExp (correction A) b

def moment (A : ZMat d) (b : ℕ) (i j : Fin d) (k : ℕ) : ℚ :=
  (semisimple A ^ (k + 1) * factor A b) i j

/-- The entries in (9) are tested for exponents 1 through d. -/
abbrev Pass (A : ZMat d) (b : ℕ) (i j : Fin d) : Prop :=
  ∀ k : Fin d, moment A b i j k.val = 0

def test (A : ZMat d) (b : ℕ) (i j : Fin d) : Option ℚ :=
  if Pass A b i j then some (factor A b i j) else none

/- The polynomial interface below concerns arithmetic identities alone.
   Its construction from characteristic polynomial and Bézout correctness,
   Cayley–Hamilton and polynomial Taylor division is a separate obligation. -/
structure LiftLaw (A : ZMat d) : Prop where
  base : residual A 0 ^ d = 0
  square : ∀ n : ℕ, ∃ W : QMat d,
    Commute (residual A n ^ 2) W ∧ residual A (n+1) = residual A n ^ 2 * W

private theorem eval_comm {R B : QMat d} (hb : Commute R B) (p : Coeff.Vec) :
    Commute R (Coeff.eval p B) := by
  induction p with
  | nil => exact Commute.zero_right R
  | cons c p ih =>
    have hc : Commute R (c • (1 : QMat d)) := by
      change R * (c • (1 : QMat d)) = (c • (1 : QMat d)) * R
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    exact hc.add_right (hb.mul_right ih)

/-- Polynomial evaluation preserves divisibility of differences in the
    centralizer of R. No cancellation of a singular matrix is required. -/
private theorem eval_difference {R B C X : QMat d}
    (hb : Commute R B) (hc : Commute R C) (hx : Commute R X)
    (he : B - C = R * X) (p : Coeff.Vec) :
    ∃ Y : QMat d, Commute R Y ∧ Coeff.eval p B - Coeff.eval p C = R * Y := by
  induction p with
  | nil =>
    refine ⟨0, Commute.zero_right R, ?_⟩
    change (0 : QMat d) - 0 = R * 0
    rw [sub_self, mul_zero]
  | cons c p ih =>
    obtain ⟨Y, hy, hY⟩ := ih
    refine ⟨B * Y + X * Coeff.eval p C,
      (hb.mul_right hy).add_right (hx.mul_right (eval_comm hc p)), ?_⟩
    change (c • (1 : QMat d) + B * Coeff.eval p B) -
        (c • (1 : QMat d) + C * Coeff.eval p C) = _
    calc
      _ = B * (Coeff.eval p B - Coeff.eval p C) + (B-C) * Coeff.eval p C := by
        rw [mul_sub, sub_mul]
        abel
      _ = _ := by
        rw [hY, he, ← mul_assoc B R Y, ← hb.eq, mul_add,
          mul_assoc R B Y, mul_assoc R X (Coeff.eval p C)]

/-- The correction factor in (8) follows just from the evaluation loop. -/
theorem correction_multiple (A : ZMat d) (n : ℕ) :
    ∃ W : QMat d, Commute (residual A 0) W ∧
      rat A - lifted A n = residual A 0 * W := by
  let R := residual A 0
  have ha : Commute R (rat A) :=
    (eval_comm (Commute.refl (rat A)) (polynomials A).1).symm
  induction n with
  | zero =>
    refine ⟨0, Commute.zero_right R, ?_⟩
    change rat A - rat A = R * 0
    rw [sub_self, mul_zero]
  | succ n ih =>
    obtain ⟨X, hx, hX⟩ := ih
    have hs : Commute R (lifted A n) := by
      have hB : lifted A n = rat A - residual A 0 * X := by
        rw [← hX, sub_sub_cancel]
      rw [hB]
      exact ha.sub_right ((Commute.refl R).mul_right hx)
    obtain ⟨Y, hy, hY⟩ := eval_difference ha hs hx hX (polynomials A).1
    change R - residual A n = R * Y at hY
    have hn : residual A n = R * (1 - Y) := by
      rw [mul_sub, mul_one, ← hY, sub_sub_cancel]
    let Z := Coeff.eval (polynomials A).2 (lifted A n)
    have hz : Commute R Z := eval_comm hs (polynomials A).2
    refine ⟨X + (1 - Y) * Z,
      hx.add_right (((Commute.one_right R).sub_right hy).mul_right hz), ?_⟩
    change rat A - (lifted A n - residual A n * Z) = R * (X + (1 - Y) * Z)
    calc
      _ = rat A - lifted A n + residual A n * Z := by abel
      _ = _ := by rw [hX, hn, mul_add, mul_assoc R (1 - Y) Z]

theorem LiftLaw.multiple {A : ZMat d} (_h : LiftLaw A) :
    ∃ W : QMat d, Commute (residual A 0) W ∧ correction A = residual A 0 * W :=
  correction_multiple A (Nat.clog 2 d)

theorem residual_power (A : ZMat d) (h : LiftLaw A) (n e : ℕ)
    (he : d ≤ 2 ^ n * e) : residual A n ^ e = 0 := by
  induction n generalizing e with
  | zero =>
    have hde : d ≤ e := by simpa using he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hde
    rw [hk, pow_add, h.base, zero_mul]
  | succ n ih =>
    obtain ⟨W, hw, hs⟩ := h.square n
    have he' : d ≤ 2 ^ n * (2 * e) := by
      simpa only [pow_succ, Nat.mul_assoc] using he
    rw [hs, hw.mul_pow, ← pow_mul, ih (2 * e) he', zero_mul]

theorem lift_vanishes (A : ZMat d) (h : LiftLaw A) :
    residual A (Nat.clog 2 d) = 0 ∧ correction A ^ d = 0 := by
  have hd : d ≤ 2 ^ Nat.clog 2 d :=
    (Nat.clog_le_iff_le_pow (b := 2) (by decide : 1 < 2)).mp (le_refl _)
  constructor
  · simpa only [pow_one] using
      residual_power A h (Nat.clog 2 d) 1 (by simpa only [mul_one] using hd)
  · obtain ⟨W, hw, hW⟩ := h.multiple
    rw [hW, hw.mul_pow, h.base, zero_mul]

/-- Entrywise spectral projector identities, stated before the finite
    rationality test. The λ's are nonzero and distinct. The projection
    on the zero eigenspace is accounted for by z. -/
structure Modes (A : ZMat d) (b : ℕ) (i j : Fin d) (x : ℝ)
    (v : ℕ) (lam c : Fin v → ℂ) (z : ℂ) : Prop where
  size : v ≤ d
  distinct : Function.Injective lam
  nz : ∀ t, lam t ≠ 0
  algLam : ∀ t, IsAlgebraic ℚ (lam t)
  algCoeff : ∀ t, IsAlgebraic ℚ (c t)
  algZero : IsAlgebraic ℚ z
  initial : (factor A b i j : ℂ) = z + ∑ t, c t
  powers : ∀ k : ℕ, (moment A b i j k : ℂ) = ∑ t, c t * lam t ^ (k+1)
  value : (x : ℂ) = z + ∑ t, c t * Complex.exp (lam t / (b : ℂ))

/-- The required scalar consequence of the linear Lindemann–Weierstrass
    theorem, with 0 adjoined to the exponents. No matrix data occur. -/
def ExpIndependence : Prop :=
  ∀ (v b : ℕ) (lam c : Fin v → ℂ) (z : ℂ) (y : ℝ),
    0 < b → Function.Injective lam → (∀ t, lam t ≠ 0) →
    (∀ t, IsAlgebraic ℚ (lam t)) → (∀ t, IsAlgebraic ℚ (c t)) →
    IsAlgebraic ℚ z → IsAlgebraic ℚ y →
    (y : ℂ) = z + (∑ t, c t * Complex.exp (lam t / (b : ℂ))) →
    ∀ t, c t = 0

structure Input (A : ZMat d) (b : ℕ) (i j : Fin d) (x : ℝ) : Prop where
  arithmetic : LiftLaw A
  spectral : 0 < b → residual A (Nat.clog 2 d) = 0 → correction A ^ d = 0 →
    ∃ (v : ℕ) (lam c : Fin v → ℂ) (z : ℂ), Modes A b i j x v lam c z
  independence : ExpIndependence

theorem pass_iff {A : ZMat d} {b : ℕ} {i j : Fin d} {x : ℝ}
    {v : ℕ} {lam c : Fin v → ℂ} {z : ℂ} (h : Modes A b i j x v lam c z) :
    Pass A b i j ↔ ∀ t, c t = 0 := by
  constructor
  · intro hp
    have hw : (fun t => c t * lam t) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
        (v := fun t => c t * lam t) h.distinct
      intro k
      have hk := hp ⟨k.val, lt_of_lt_of_le k.isLt h.size⟩
      have hh := h.powers k.val
      change moment A b i j k.val = 0 at hk
      rw [hk, Rat.cast_zero] at hh
      simpa only [pow_succ', mul_assoc] using hh.symm
    intro t
    have ht : c t * lam t = 0 := congrFun hw t
    exact (mul_eq_zero.mp ht).resolve_right (h.nz t)
  · intro hc k
    have hm := h.powers k.val
    simp only [hc, zero_mul, Finset.sum_const_zero] at hm
    exact Rat.cast_eq_zero.mp hm

theorem BX07_strong (A : ZMat d) (b : ℕ) (i j : Fin d) (x : ℝ)
    (hb : 0 < b) (h : Input A b i j x) :
    match test A b i j with
    | some q => x = (q : ℝ)
    | none => Transcendental ℚ x := by
  obtain ⟨hs, hv⟩ := lift_vanishes A h.arithmetic
  obtain ⟨v, lam, c, z, hm⟩ := h.spectral hb hs hv
  unfold test
  split_ifs with hp
  · have hc := (pass_iff hm).mp hp
    have hx : (x : ℂ) = (factor A b i j : ℂ) := by
      rw [hm.value, hm.initial]
      simp only [hc, zero_mul]
    change x = (factor A b i j : ℝ)
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_ratCast] using hx
  · change Transcendental ℚ x
    intro hx
    apply hp
    exact (pass_iff hm).mpr
      (h.independence v b lam c z x hb hm.distinct hm.nz hm.algLam
        hm.algCoeff hm.algZero hx hm.value)

theorem BX07 (A : ZMat d) (b : ℕ) (i j : Fin d) (x : ℝ)
    (hb : 0 < b) (h : Input A b i j x) :
    match test A b i j with
    | some q => x = (q : ℝ)
    | none => Irrational x := by
  have hstrong := BX07_strong A b i j x hb h
  cases ht : test A b i j with
  | none =>
    rw [ht] at hstrong
    exact (show Transcendental ℚ x from hstrong).irrational
  | some q =>
    rw [ht] at hstrong
    exact hstrong

end Spectral
end ArithmeticExpNormal
