import Ramanujanse.T3Liouville.WindowApprox.Spine.Paths

/-!
For terminal test p, use the Taylor expansion of cost(t) + p(x(t)).
Its first derivative is r = q + Lp. The same polynomial also gives
the Taylor expansion of r(x(t)) after applying L and adding q.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace T3Liouville.WA

variable {I : Type}

def drive (F : I → Poly I) (q p : Poly I) : Poly I := .add q (lie F p)

def advance (F : I → Poly I) (q p : Poly I) (h : ℝ) : ℕ → Poly I
  | 0 => p
  | m + 1 => .add (advance F q p h m)
      ((iter F (drive F q p) m).scale (coef h (m+1)))

theorem order_drive {F : I → Poly I} {q p : Poly I} (hF : ∀ i, 1 ≤ (F i).order)
    (hq : 4 ≤ q.order) (hp : 4 ≤ p.order) : 4 ≤ (drive F q p).order :=
  le_min hq (hp.trans (order_lie hF p))

theorem order_advance {F : I → Poly I} {q p : Poly I} (hF : ∀ i, 1 ≤ (F i).order)
    (hq : 4 ≤ q.order) (hp : 4 ≤ p.order) (h : ℝ) (m : ℕ) :
    4 ≤ (advance F q p h m).order := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [advance, Poly.order, Poly.order_scale]
    exact le_min ih ((order_drive hF hq hp).trans (order_iter hF _ m))

theorem advance_value (F : I → Poly I) (q p : Poly I) (h : ℝ) (m : ℕ) (x : I → ℝ) :
    (advance F q p h m).eval x =
      p.eval x + ∑ k ∈ Finset.range m, coef h (k+1) * (iter F (drive F q p) k).eval x := by
  induction m with
  | zero => simp [advance]
  | succ m ih =>
    rw [advance, Poly.eval, Poly.eval_scale, ih, Finset.sum_range_succ, add_assoc]

theorem eval_lie_scale (F : I → Poly I) (p : Poly I) (c : ℝ) (x : I → ℝ) :
    (lie F (p.scale c)).eval x = c * (lie F p).eval x := by
  rw [eval_lie, Poly.diff_scale, eval_lie]

theorem advance_drive (F : I → Poly I) (q p : Poly I) (h : ℝ) (m : ℕ) (x : I → ℝ) :
    (drive F q (advance F q p h m)).eval x =
      ∑ k ∈ Finset.range (m+1), coef h k * (iter F (drive F q p) k).eval x := by
  induction m with
  | zero => simp [advance, iter, coef]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    change q.eval x + ((lie F (advance F q p h m)).eval x +
      (lie F ((iter F (drive F q p) m).scale (coef h (m+1)))).eval x) =
        (q.eval x + (lie F (advance F q p h m)).eval x) +
          coef h (m+1) * (lie F (iter F (drive F q p) m)).eval x
    rw [eval_lie_scale, add_assoc]

variable {F : I → Poly I} {q : Poly I} {R : ℝ}

/-- The zeroth entry includes the running cost. Every higher derivative
is the evaluation of a Lie polynomial. -/
def Path.tower (g : Path F q R) (p : Poly I) : ℕ → ℝ → ℝ
  | 0 => fun s => g.cost s + p.eval (g.x s)
  | k + 1 => fun s => (iter F (drive F q p) k).eval (g.x s)

theorem Path.tower_cont (g : Path F q R) (p : Poly I) (k : ℕ) :
    ContinuousOn (g.tower p k) (Ici 0) := by
  cases k with
  | zero => exact g.cc.add (g.cont p)
  | succ k => exact g.cont (iter F (drive F q p) k)

theorem Path.tower_deriv (g : Path F q R) (p : Poly I) (k : ℕ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (g.tower p k) (g.tower p (k+1) s) s := by
  cases k with
  | zero => exact (g.dc s hs).add (g.deriv p s hs)
  | succ k => exact g.deriv (iter F (drive F q p) k) s hs

theorem Path.tower_sum (g : Path F q R) (p : Poly I) (h : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), coef h k * g.tower p k 0) =
      g.cost 0 + (advance F q p h m).eval (g.x 0) := by
  rw [Finset.sum_range_succ', advance_value]
  have hc : coef h 0 = 1 := by simp [coef]
  simp only [hc, one_mul, Path.tower]
  rw [add_comm _ (g.cost 0 + _), add_assoc]

end T3Liouville.WA
end
