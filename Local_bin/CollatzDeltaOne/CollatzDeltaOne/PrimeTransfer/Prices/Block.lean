import CollatzDeltaOne.PrimeTransfer.Prices.Inequalities
import CollatzDeltaOne.PrimeTransfer.Prices.Cubic

/-!
Each block supplies five pairs of cubic polynomials. A row residual
bounds the one-step update and a square bounds the price available to
the preceding row. The induction uses only inequalities between integers.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

namespace Blocks
open Columns

structure Block where
  len : ℕ
  v0 : Cubic
  f0 : Cubic
  v1 : Cubic
  f1 : Cubic
  v2 : Cubic
  f2 : Cubic
  v3 : Cubic
  f3 : Cubic
  v4 : Cubic
  f4 : Cubic

def cap : Cubic := ⟨6224790086443310388891794, 0, 0, 0⟩

def check (p : Block) : Bool :=
  (((valid (num 0) (den 0) p.len p.v0 p.f0 p.f1 &&
  valid (num 1) (den 1) p.len p.v1 p.f1 p.f2) &&
  valid (num 2) (den 2) p.len p.v2 p.f2 p.f3) &&
  valid (num 3) (den 3) p.len p.v3 p.f3 p.f4) &&
  valid (num 4) (den 4) p.len p.v4 p.f4 cap

structure Point where
  k : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def AtLeast (s : Point) (c : ℕ → Column) : Prop :=
  1 ≤ s.k ∧ s.a ≤ ((c s.k).a : ℤ) ∧ s.b ≤ ((c s.k).b : ℤ) ∧
  s.c ≤ ((c s.k).c : ℤ) ∧ s.d ≤ ((c s.k).d : ℤ) ∧ s.e ≤ ((c s.k).e : ℤ)

def sample (p : Block) (k t : ℕ) : Point :=
  ⟨k+t, p.v0.ev t, p.v1.ev t, p.v2.ev t, p.v3.ev t, p.v4.ev t⟩

def Below (x y : Point) : Bool :=
  ((((decide (x.k = y.k) && decide (x.a ≤ y.a)) && decide (x.b ≤ y.b)) &&
  decide (x.c ≤ y.c)) && decide (x.d ≤ y.d)) && decide (x.e ≤ y.e)

theorem lower {x y : Point} {c : ℕ → Column} (h : Below x y = true)
    (hy : AtLeast y c) : AtLeast x c := by
  simp only [Below, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk,ha⟩,hb⟩,hc⟩,hd⟩,he⟩ := h
  obtain ⟨ht,A,B,C,D,E⟩ := hy
  unfold AtLeast
  rw [hk]
  exact ⟨ht,ha.trans A,hb.trans B,hc.trans C,hd.trans D,he.trans E⟩

variable {c : ℕ → Column} (step : ∀ j, c (j+1) = nextColumn j (c j))

include step in
theorem segment {p : Block} {k : ℕ} (ok : check p = true)
    (start : AtLeast (sample p k 0) c) : AtLeast (sample p k p.len) c := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := ok
  have aux (t : ℕ) (ht : t ≤ p.len) : AtLeast (sample p k t) c := by
    induction t with
    | zero => exact start
    | succ t ih =>
      have lt : t < p.len := ht
      obtain ⟨hk,A,B,C,D,E⟩ := ih (Nat.le_of_succ_le ht)
      change 1 ≤ k+t at hk
      have ne : k+t ≠ 0 := Nat.ne_of_gt hk
      obtain ⟨_,_,a,_⟩ := valid_at h0 lt
      obtain ⟨_,hb,b,sb⟩ := valid_at h1 lt
      obtain ⟨_,hc,d,sc⟩ := valid_at h2 lt
      obtain ⟨_,hd,e,sd⟩ := valid_at h3 lt
      obtain ⟨_,he,f,se⟩ := valid_at h4 lt
      have rb := le_root 1 (by decide) B hb sb
      have rc := le_root 2 (by decide) C hc sc
      have rd := le_root 3 (by decide) D hd sd
      have re := le_root 4 (by decide) E he se
      have top : cap.ev t ≤ ((6224790086443310388891794:ℕ):ℤ) := by
        norm_num [cap, Cubic.ev]
      simp only [AtLeast, sample, ← Nat.add_assoc, step (k+t), nextColumn, if_neg ne]
      exact ⟨Nat.succ_pos _,le_update A rb a,le_update B rc b,
        le_update C rd d,le_update D re e,le_update E top f⟩
  exact aux p.len le_rfl

def verify (endPt : Point) : Point → List Block → Bool
  | s, [] => Below endPt s
  | s, p :: ps => (Below (sample p s.k 0) s && check p) &&
      verify endPt (sample p s.k p.len) ps

include step in
theorem chain {s z : Point} {ps : List Block}
    (ok : verify z s ps = true) (start : AtLeast s c) : AtLeast z c := by
  induction ps generalizing s with
  | nil => exact lower ok start
  | cons p ps ih =>
    rw [verify, Bool.and_eq_true, Bool.and_eq_true] at ok
    exact ih ok.2 (segment step ok.1.2 (lower ok.1.1 start))

def first : Point := ⟨1,0,0,0,0,0⟩

theorem begin_grid (c : ℕ → Column) : AtLeast first c :=
  ⟨le_rfl,Int.ofNat_nonneg _,Int.ofNat_nonneg _,Int.ofNat_nonneg _,
    Int.ofNat_nonneg _,Int.ofNat_nonneg _⟩

end Blocks
end CollatzDeltaOne.PrimeTransfer.Prices
end
