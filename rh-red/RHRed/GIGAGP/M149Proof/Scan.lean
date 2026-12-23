import RHRed.GIGAGP.M149Proof.Weights
import Mathlib.Algebra.BigOperators.Intervals

/-! An executable one-pass check for the finite inequalities. -/
set_option autoImplicit false
namespace GPArithmetic.M149.Check
open Finset

def coeff (q j extra : ℕ) : ℕ :=
  let p := q * j + 1
  if p.Prime then Nat.log 2 (p ^ 8) + extra else 0

def slope (q t extra : ℕ) : ℕ := ∑ j ∈ Icc 1 t, coeff q j extra

theorem slope_succ (q t e : ℕ) :
    slope q (t+1) e = slope q t e + coeff q (t+1) e := by
  unfold slope
  rw [sum_Icc_succ_top (show 1 ≤ t+1 by omega)]

theorem weight_eq (q t e : ℕ) :
    weight q t e = ∑ j ∈ Icc 1 t, coeff q j e * (t-j) := by
  rw [weight, sum_filter]
  apply sum_congr rfl
  intro j _
  simp [coeff, ite_mul]

theorem weight_succ (q t e : ℕ) : weight q (t+1) e = weight q t e + slope q t e := by
  rw [weight_eq, weight_eq, slope, sum_Icc_succ_top (show 1 ≤ t+1 by omega),
    Nat.sub_self, Nat.mul_zero, Nat.add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Icc.mp hj).2
  rw [show t+1-j = t-j+1 by omega, Nat.mul_succ]

structure Acc where
  lo : ℕ
  hi : ℕ
  dl : ℕ
  dh : ℕ
  table : Array (ℕ × ℕ)

def start : Acc := ⟨0,0,0,0,#[(0,0)]⟩

def add (q j : ℕ) (s : Acc) : Acc :=
  let x := s.lo + s.dl
  let y := s.hi + s.dh
  let p := q*j+1
  let w := if Nat.Prime p then
      let v := Nat.log 2 (p^8)
      (v,v+1)
    else (0,0)
  ⟨x, y, s.dl + w.1, s.dh + w.2, s.table.push (x,y)⟩

def scan (q t : ℕ) : Acc :=
  Nat.fold t (fun i _ s => add q (i+1) s) start

theorem scan_succ (q t : ℕ) : scan q (t+1) = add q (t+1) (scan q t) := by
  unfold scan
  rw [Nat.fold_succ]

theorem add_slopes (q j : ℕ) (s : Acc) :
    (add q j s).dl = s.dl + coeff q j 0 ∧ (add q j s).dh = s.dh + coeff q j 1 := by
  by_cases h : Nat.Prime (q*j+1) <;> simp [add, coeff, h]

theorem counters (q t : ℕ) :
    (scan q t).lo = weight q t 0 ∧ (scan q t).hi = weight q t 1 ∧
    (scan q t).dl = slope q t 0 ∧ (scan q t).dh = slope q t 1 := by
  induction t with
  | zero => simp [scan, start, weight, slope]
  | succ t ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [scan_succ, weight_succ, weight_succ, slope_succ, slope_succ, ← a, ← b, ← c, ← d]
    exact ⟨rfl,rfl,add_slopes _ _ _⟩

theorem size (q t : ℕ) : (scan q t).table.size = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scan_succ]; simp only [add, Array.size_push, ih]

theorem lookup (q t j : ℕ) (h : j ≤ t) :
    (scan q t).table[j]? = some (weight q j 0, weight q j 1) := by
  induction t with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [scan, start, weight]
  | succ t ih =>
    have he : (scan q (t+1)).table = (scan q t).table.push
        ((scan q (t+1)).lo, (scan q (t+1)).hi) := by rw [scan_succ]; rfl
    rw [he, Array.getElem?_push, size]
    split
    · subst j
      rw [(counters _ _).1, (counters _ _).2.1]
    · exact ih (by omega)

def row (q : ℕ) : Bool :=
  let tab := (scan q 130050).table
  (List.range 256).all fun n =>
    if q < n then
      decide (((tab[2*n^2]?).getD (0,0)).2 ≤ 4 * ((tab[n*(n+q)]?).getD (0,0)).1)
    else true

def allRows : Bool :=
  (List.range 100).all fun q => if 2 ≤ q then row q else true

theorem sound (h : allRows = true) : FiniteWeights := by
  intro q n hq hn hq' hn'
  have r := List.all_eq_true.mp h q (List.mem_range.mpr hq')
  change (if 2 ≤ q then row q else true) = true at r
  rw [if_pos hq, row] at r
  have cmp := List.all_eq_true.mp r n (List.mem_range.mpr hn')
  have hx : 2*n^2 ≤ 130050 := by
    have := Nat.pow_le_pow_left (show n ≤ 255 by omega) 2
    omega
  have hy : n*(n+q) ≤ 130050 := by
    have h1 := Nat.mul_le_mul (show n ≤ 255 by omega) (show n+q ≤ 354 by omega)
    omega
  simp only [if_pos hn, lookup _ _ _ hx, lookup _ _ _ hy, Option.getD_some,
    decide_eq_true_eq] at cmp
  exact cmp

theorem finiteComparisons (h : allRows = true) : FiniteComparisons :=
  finiteComparisons_of_weights (sound h)

#print axioms finiteComparisons
end GPArithmetic.M149.Check
