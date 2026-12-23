import M149.Loops
import Mathlib.Algebra.BigOperators.Intervals
namespace M149
set_option autoImplicit false

def U (q t : ℕ) : ℕ :=
  ∏ j ∈ (Finset.Icc 1 t).filter (fun j => Nat.Prime (q*j+1)), (q*j+1)^(t-j)

def weight (q t j : ℕ) : ℕ :=
  if Nat.Prime (q*j+1) then (q*j+1)^(t-j) else 1

def remProd (q t j : ℕ) := ∏ i ∈ Finset.Icc (j+1) t, weight q t i

theorem U_eq (q t : ℕ) : U q t = remProd q t 0 := by
  unfold U remProd weight
  rw [Finset.prod_filter]

theorem rem_succ (q t j : ℕ) (h : j < t) :
    remProd q t j = weight q t (j+1) * remProd q t (j+1) := by
  have eq : (Finset.Icc (j+1) t).erase (j+1) = Finset.Icc (j+1+1) t := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_Icc]
    omega
  unfold remProd
  rw [← eq, Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl,h⟩)]

theorem consume (r x y n b t j a : ℕ) (hb : 1 ≤ b) (ha : j+a=t)
    (hn : 0 < t → 1 ≤ n) :
    c79 r x y a 0 n b ((b+1)*j) ⟶*
    c135 r (x*remProd (b+1) t j) y 0 0 n b 0 := by
  induction a generalizing j x with
  | zero =>
    have empty : Finset.Icc (j+1) t = ∅ := by
      ext i
      simp only [Finset.mem_Icc,Finset.notMem_empty,iff_false]
      omega
    rw [remProd, empty, Finset.prod_empty, Nat.mul_one]
    exact (k19 _ _ _ _ _ _ _).trans (k31 _ _ _ _ _ _ _ _)
  | succ a ih =>
    apply (examine _ _ _ _ _ _ _ (hn (by omega)) hb).trans
    rw [rem_succ _ _ _ (by omega), ← Nat.mul_assoc]
    have w : (b+1)*j+b+1 = (b+1)*(j+1) := by rw [Nat.mul_succ,Nat.add_assoc]
    rw [w, weight, show t-(j+1)=a by omega]
    exact ih _ _ (by omega)

theorem finishPass (r x y n b p : ℕ) (hb : 1 ≤ b) :
    c8 r x y 0 0 n b p ⟶* c135 r (x*U (b+1) (n*p)) y 0 0 n b 0 := by
  apply (mkBound _ _ _ _ _ _ _).trans
  rw [Nat.zero_add,U_eq]
  exact consume r x y n b (n*p) 0 (n*p) hb (by omega) (by
    intro ht
    by_contra hn
    simp [show n = 0 by omega] at ht)

def start (r x n b : ℕ) := c0 r x 0 0 0 n b 0

theorem ordinary (r x n b : ℕ) (hb : 1 ≤ b) :
    start (r+1) x n b ⟶* start r (x*U (b+1) (n*(n+(b+1)))) n b := by
  unfold start
  apply (prep _ _ _ _ _ _ _).trans
  rw [Nat.zero_add]
  apply (k6 _ _ _ _ _ _ _ _).trans
  apply (copyQ _ _ _ _ _ _ _ _).trans
  apply (k21 _ _ _ _ _ _ _).trans
  apply (restore _ _ _ _ _ _ _ _).trans
  rw [Nat.zero_add, Nat.add_assoc n b 1]
  apply (finishPass _ _ _ _ _ _ hb).trans
  exact k32 _ _ _ _ _ _ _

theorem many (k x n b : ℕ) (hb : 1 ≤ b) :
    start k x n b ⟶* start 0 (x*U (b+1) (n*(n+(b+1)))^k) n b := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact To.refl _
  | succ k ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc]
    exact (ordinary _ _ _ _ hb).trans (ih _)

theorem finalPass (x n b : ℕ) (hb : 1 ≤ b) :
    start 0 x n b ⟶* c135 0 (U (b+1) (2*n^2)) (x+1) 0 0 n b 0 := by
  unfold start
  apply (prep _ _ _ _ _ _ _).trans
  rw [Nat.zero_add]
  apply (k7 _ _ _ _ _ _ _).trans
  apply (k8 _ _ _ _ _ _).trans
  apply (doubleN _ _ _ _ _ _ _).trans
  rw [Nat.zero_add]
  have e : n*(n+n) = 2*n^2 := by rw [Nat.mul_add,Nat.pow_two,Nat.two_mul]
  simpa only [e,Nat.one_mul] using finishPass 0 1 (x+1) n b (n+n) hb

def A (q n : ℕ) := U q (2*n^2)
def B (q n : ℕ) := U q (n*(n+q))^4
def pair (n b : ℕ) := start 4 1 n b

theorem computePair (n b : ℕ) (hb : 1 ≤ b) :
    pair n b ⟶* cmp (A (b+1) n) 0 (B (b+1) n+1) n b := by
  unfold pair A B
  apply (many 4 1 n b hb).trans
  rw [Nat.one_mul]
  exact (finalPass _ _ _ hb).trans (beginCmp _ _ _ _)

theorem passPair (n b : ℕ) (hb : 1 ≤ b) (h : A (b+1) n ≤ B (b+1) n) :
    pair n b ⟶* next n b :=
  (computePair n b hb).trans (compare_ok _ _ _ _ _ (by omega))

theorem failPair (n b : ℕ) (hb : 1 ≤ b) (h : B (b+1) n < A (b+1) n) :
    Halts (pair n b) :=
  (computePair n b hb).back (compare_bad _ _ _ _ _ (by omega))
end M149
