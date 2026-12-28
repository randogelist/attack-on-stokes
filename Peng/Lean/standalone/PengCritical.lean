import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- PengCore.lean -/
/-!
Peng's Problem 3.4. The three definitions are the finite sums of the
Left to Solve statement. No statement placeholder is imported.
-/
noncomputable section

namespace OMA.S_arxiv_2606_27606

/-- `A = ∑_{1 ≤ n ≤ N} xₙ`. -/
def A (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, x n

/-- `E₃ = ∑_{1 ≤ n ≤ N} n³ xₙ²`. -/
def E3 (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3 * x n ^ 2

/-- `C(x) = ∑_{1 ≤ a, b ≤ N} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`. -/
def C (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
    ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) * x a * x b * x (a + b)

end OMA.S_arxiv_2606_27606

namespace Peng
open Finset OMA.S_arxiv_2606_27606

def L : ℝ := 2002927 / 2000000

theorem L_pos : 0 < L := by unfold L; norm_num

def y (x : ℕ → ℝ) (i : ℕ) := (i : ℝ) * x i

def v (x : ℕ → ℝ) (i : ℕ) := (i : ℝ) * Real.sqrt i * x i

def ratio (a b : ℕ) := (b : ℝ) / a

def kernel (a b : ℕ) := ((a : ℝ) + b) * ((a : ℝ)^2 + (a : ℝ)*b + (b : ℝ)^2)

def edge (m h : ℝ → ℝ) (r : ℝ) :=
  Real.sqrt (h r * (m (1+r) - h (1+r)))

def charge (m h : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  edge m h (ratio a b) * x a * v x b * v x (a+b)

def reward (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  W (ratio a b) * y x a * y x b * y x (a+b)

def cost (m : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  m (ratio a b) * x a * (v x b)^2

def cubic (x : ℕ → ℝ) (a b : ℕ) := kernel a b * x a * x b * x (a+b)

theorem v_sq (x : ℕ → ℝ) (n : ℕ) :
    (v x n)^2 = (n : ℝ)^3 * (x n)^2 := by
  unfold v
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem energy (N : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, (v x i)^2 = E3 N x := by simp only [v_sq, E3]

theorem ratio_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 < ratio a b := by
  unfold ratio
  positivity

theorem ratio_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ratio a (a+b) = 1 + ratio a b := by
  unfold ratio
  rw [Nat.cast_add, add_div, div_self (by positivity)]

/-- Reindex the incoming terms of the shift. Based on @dzako's R1.H2 argument. -/
theorem shiftSum (N a : ℕ) (g x : ℕ → ℝ) (cut : ∀ n, N < n → x n = 0) :
    (∑ b ∈ Icc 1 N, g b * x (a+b)^2) =
    ∑ b ∈ Icc 1 N, (if a < b then g (b-a) else 0) * x b^2 := by
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [← sum_filter_of_ne (p := fun b => a+b ≤ N) (s := Icc 1 N)
    (f := fun b => g b * x (a+b)^2) (by
      intro b _ h
      by_contra! h'
      simp [cut _ h'] at h)]
  refine sum_bij' (fun b _ => a+b) (fun b _ => b-a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    simp

def ValidSplit (m h : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → 0 ≤ h r ∧ h r ≤ m r ∧ (r ≤ 1 → h r = m r)

theorem pair_square {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (a b : ℝ) :
    2 * Real.sqrt (u*w) * a * b ≤ u * a^2 + w * b^2 := by
  rw [Real.sqrt_mul hu]
  have z := sq_nonneg (Real.sqrt u * a - Real.sqrt w * b)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hw] at z
  linarith only [z]

theorem shift_charge {m h : ℝ → ℝ} (hsplit : ValidSplit m h)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    {a : ℕ} (ha : 1 ≤ a) :
    2 * (∑ b ∈ Icc 1 N, charge m h x a b) ≤ ∑ b ∈ Icc 1 N, cost m x a b := by
  let g (b : ℕ) := m (ratio a (a+b)) - h (ratio a (a+b))
  have vc : ∀ i, N < i → v x i = 0 := by
    intro i hi
    simp [v, cut i hi]
  calc
    _ ≤ x a * ((∑ b ∈ Icc 1 N, h (ratio a b) * (v x b)^2) +
              ∑ b ∈ Icc 1 N, g b * (v x (a+b))^2) := by
      rw [← sum_add_distrib, mul_sum, mul_sum]
      refine sum_le_sum fun b hb => ?_
      have hp := ratio_pos ha (mem_Icc.mp hb).1
      have z := pair_square (hsplit _ hp).1
        (sub_nonneg.mpr (hsplit (1+ratio a b) (by linarith)).2.1) (v x b) (v x (a+b))
      dsimp [charge, edge, g]
      rw [ratio_add ha]
      linarith only [mul_le_mul_of_nonneg_left z (hx a)]
    _ = _ := by
      rw [shiftSum N a g _ vc, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      unfold cost
      split
      · rename_i hlt
        dsimp only [g]
        rw [Nat.add_sub_of_le hlt.le]
        ring
      · rename_i hle
        have small : ratio a b ≤ 1 := by
          apply (div_le_one (by positivity : 0 < (a:ℝ))).mpr
          exact_mod_cast le_of_not_gt hle
        rw [(hsplit _ (ratio_pos ha (mem_Icc.mp hb).1)).2.2 small]
        ring

end Peng
end

/- CriticalBase.lean -/
noncomputable section
namespace Peng.Critical
open Finset

def cr (a : ℕ) : ℝ := (a : ℝ) ^ (1 / 3 : ℝ)
def Q (a b : ℕ) : ℝ := 1 / (cr a ^ 5 * cr b)
def K (a b : ℕ) : ℝ := ((a:ℝ)^2 + (a:ℝ) * b + (b:ℝ)^2) /
    (cr a ^ 5 * cr b ^ 5 * cr (a+b) ^ 2)
def T (a b : ℕ) : ℝ := K a b - Q a b - Q b a

theorem cr_pos {a : ℕ} (ha : 1 ≤ a) : 0 < cr a :=
  Real.rpow_pos_of_pos (by positivity) _
theorem cr_cube (a : ℕ) : cr a ^ 3 = (a:ℝ) := by
  unfold cr
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

end Peng.Critical
end

/- Accounts.lean -/
/-! Exact finite cancellation and charging incomplete sums. -/
noncomputable section
namespace Peng.Critical
open Finset

def ShellOK : Prop := ∀ c : ℕ, 2 ≤ c → (∑ a ∈ Icc 1 (c-1), T a (c-a)) ≤ 0
def RowOK : Prop := ∀ a k m : ℕ, 1 ≤ a → a ≤ k → k ≤ m →
    (∑ b ∈ Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
     ≤ ∑ b ∈ Icc 1 k, if k < a+b then Q a b else 0

def box (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, f a b

variable {N k l m : ℕ}

theorem box_add (N) (f g : ℕ → ℕ → ℝ) :
    box N (fun a b => f a b + g a b) = box N f + box N g := by
  simp only [box, sum_add_distrib]

theorem box_sub (N) (f g : ℕ → ℕ → ℝ) :
    box N (fun a b => f a b - g a b) = box N f - box N g := by
  simp only [box, sum_sub_distrib]

theorem box_mul (N) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    box N (fun a b => c * f a b) = c * box N f := by
  simp only [box, mul_sum]

theorem box_flip (N) (f : ℕ → ℕ → ℝ) :
    box N (fun a b => f b a) = box N f := sum_comm

theorem box_le {f g : ℕ → ℕ → ℝ}
    (h : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → f a b ≤ g a b) :
    box N f ≤ box N g :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => h a b
    (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hb).1 (mem_Icc.mp hb).2

theorem K_symm (a b) : K b a = K a b := by
  unfold K
  rw [Nat.add_comm b a]
  ring

theorem T_symm (a b) : T b a = T a b := by
  unfold T
  rw [K_symm]
  ring

theorem Q_nn {a b} (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 ≤ Q a b := by
  have := cr_pos ha
  have := cr_pos hb
  unfold Q
  positivity

def complete (k a b : ℕ) := if a+b ≤ k then T a b else 0

theorem box_complete (hs : ShellOK) (hk : k ≤ N) :
    box N (complete k) ≤ 0 := by
  let R := Icc 1 N ×ˢ Icc 1 N
  let A := R.filter fun p => p.1 + p.2 ≤ k
  let B := (Icc 2 k).sigma fun c => Icc 1 (c-1)
  have he : (∑ p ∈ A, T p.1 p.2) = ∑ p ∈ B, T p.2 (p.1-p.2) := by
    refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp
    · rintro ⟨c,a⟩ hp
      simp only [B, mem_sigma, mem_Icc] at hp
      simp [Nat.add_sub_of_le (show a ≤ c by omega)]
    · intro p _
      simp
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, complete k a b) ≤ 0
  rw [← sum_product' (f := complete k)]
  unfold complete
  rw [← sum_filter]
  change (∑ p ∈ A, T p.1 p.2) ≤ 0
  rw [he]
  unfold B
  rw [sum_sigma]
  exact sum_nonpos fun c hc => hs c (mem_Icc.mp hc).1

def fee (k a b : ℕ) :=
  if a ≤ k ∧ k < a+b then max (T a b) 0 else 0
def bank (k a b : ℕ) :=
  if a ≤ k ∧ b ≤ k ∧ k < a+b then Q a b else 0
def direct (k a b : ℕ) :=
  if a ≤ k ∧ b ≤ k ∧ a ≤ b ∧ k < a+b then max (T a b) 0 else 0
def far (k a b : ℕ) :=
  if a ≤ k ∧ k < b then max (T a b) 0 else 0

theorem box_budget (hr : RowOK) (hk : k ≤ N) :
    box N (fee k) ≤ box N (bank k) := by
  calc
    _ ≤ box N (fun a b => far k a b + direct k a b + direct k b a) := by
      apply box_le
      intro a b ha _ hb _
      have hn := le_max_right (T a b) 0
      unfold fee direct far
      rw [T_symm a b]
      rw [Nat.add_comm b a]
      split_ifs <;> first | omega | linarith
    _ = box N (fun a b => far k a b + 2 * direct k a b) := by
      rw [box_add _ _ (fun a b => direct k b a), box_flip N (direct k), box_add, box_add,
        box_mul]
      ring
    _ ≤ _ := by
      unfold box
      apply sum_le_sum
      intro a ha
      by_cases h : a ≤ k
      · have fe : (Icc 1 N).filter (fun b => k < b) = Icc (k+1) N := by
          ext b; simp only [mem_filter, mem_Icc]; omega
        have de : (Icc 1 N).filter (fun b => b ≤ k) = Icc 1 k := by
          ext b; simp only [mem_filter, mem_Icc]; omega
        have he : ∀ (f : ℕ → ℝ), (∑ b ∈ Icc 1 N, if b ≤ k then f b else 0)
            = ∑ b ∈ Icc 1 k, f b := by
          intro f; rw [← sum_filter,de]
        rw [sum_add_distrib, ← mul_sum]
        simp only [far, direct, bank, h, true_and, ite_and]
        rw [← sum_filter, fe, he, he]
        simpa only [ite_and] using hr a k N (mem_Icc.mp ha).1 h hk
      · simp [far,direct,bank,h]

end Peng.Critical
end

/- Mixed.lean -/
/-! Symmetric mixed deficits for three truncated powers. -/
noncomputable section
namespace Peng.Critical
open Finset
def gate (k n : ℕ) : ℝ := if n ≤ k then 1 else 0
def rect (N k l : ℕ) := box N (fun a b => Q a b * gate k a * gate l b)
def tri (N k l m : ℕ) :=
  box N (fun a b => K a b * gate k a * gate l b * gate m (a+b))
def ed (N k l m : ℕ) :=
  box N (fun a b => Q a b * gate k a * gate l b * gate m b)

def mix (N k l m : ℕ) :=
  2 * (ed N k l m + ed N l k m + ed N m k l) -
   (tri N k l m + tri N k m l + tri N l m k)

variable {N k l m : ℕ}

theorem tri_symm (N k l m) : tri N l k m = tri N k l m := by
  unfold tri
  rw [← box_flip N (fun a b => K a b * gate k a * gate l b * gate m (a+b))]
  congr 1
  funext a b
  rw [K_symm a b, Nat.add_comm b a]
  ring

theorem ed_symm (N k l m) : ed N k m l = ed N k l m := by
  unfold ed; congr 1; funext a b; ring

theorem ed_eq (N k) (h : l ≤ m) : ed N k l m = rect N k l := by
  unfold ed rect; congr 1; funext a b
  by_cases h' : b ≤ l
  · simp [gate,h', h'.trans h]
  · simp [gate,h']

theorem rect_mono (N) (hk : k ≤ m) (l) : rect N k l ≤ rect N m l := by
  apply box_le
  intro a b ha _ hb _
  have := Q_nn ha hb
  unfold gate
  split_ifs <;> first | omega | simp_all only [mul_zero,mul_one,le_refl] 

def W (k l a b : ℕ) := (Q a b + Q b a) * gate k a * gate l b

theorem box_W (N k l) : box N (W k l) = rect N k l + rect N l k := by
  unfold rect
  rw [← box_flip N (fun a b => Q a b * gate l a * gate k b), ← box_add]
  congr 1
  funext a b; unfold W; ring

theorem tri_le (N) (hkl : k ≤ l) (hkm : k ≤ m) :
    tri N k l m ≤ rect N k (min l m) + rect N (min l m) k +
      box N (complete k) + box N (fee k) := by
  rw [← box_W, ← box_add, ← box_add]
  apply box_le
  intro a b ha _ hb _
  have q := Q_nn ha hb
  have q' := Q_nn hb ha
  have ht := le_max_left (T a b) 0
  have hn := le_max_right (T a b) 0
  have he : T a b = K a b - Q a b - Q b a := rfl
  by_cases h : a+b ≤ k
  · simp only [gate,W,complete,fee, if_pos h, if_pos (show a ≤ k by omega),
      if_pos (show b ≤ l by omega), if_pos (show b ≤ min l m by omega),
      if_pos (show a+b ≤ m by omega), if_neg (show ¬(a ≤ k ∧ k < a+b) by omega)]
    linarith
  by_cases g : a ≤ k ∧ b ≤ l ∧ a+b ≤ m
  · have := g.1
    simp [W, gate, complete, fee, h, g.1, g.2.1, g.2.2, lt_of_not_ge h,
      show b ≤ min l m by omega]
    linarith
  have hz : K a b * gate k a * gate l b * gate m (a+b) = 0 := by
    unfold gate; split_ifs <;> first | omega | ring
  rw [hz]
  simp only [complete, if_neg h, add_zero]
  have hw : 0 ≤ W k (min l m) a b := by
    unfold W gate; split_ifs <;> positivity
  exact add_nonneg hw (by unfold fee; split <;> linarith)

theorem tri_small (N) (hkl : k ≤ l) (hkm : k ≤ m) :
    tri N l m k + 2 * box N (bank k) =
        rect N k k + rect N k k + box N (complete k) := by
  rw [← box_W, two_mul, ← box_flip N (bank k), box_flip N (bank k)]
  have he : box N (bank k) + box N (bank k) =
      box N (fun a b => bank k a b + bank k b a) := by
    rw [box_add, box_flip N (bank k)]
  unfold tri
  rw [he, ← box_add, ← box_add]
  congr 1
  funext a b
  by_cases h : a+b ≤ k
  · simp [W,gate,bank,complete,T,h,not_lt.mpr h,show a ≤ k by omega,show b ≤ k by omega,
      show a ≤ l by omega, show b ≤ m by omega, Nat.add_comm b a]
  · simp [W,gate,bank,complete,h,lt_of_not_ge h, Nat.add_comm b a]
    split_ifs <;> first | omega | ring

theorem ordered (hs : ShellOK) (hr : RowOK) (hk : k ≤ N)
    (hl : k ≤ l) (hm : l ≤ m) : 0 ≤ mix N k l m := by
  have x := tri_le N hl (hl.trans hm)
  have y := tri_le N (hl.trans hm) hl
  rw [min_eq_left hm] at x
  rw [min_eq_right hm] at y
  have z := tri_small N hl (hl.trans hm)
  unfold mix
  rw [ed_eq _ _ hm, ed_eq _ _ (hl.trans hm), ed_eq _ _ hl]
  linarith only [x,y,z,box_complete hs hk,box_budget hr hk,rect_mono N (hl.trans hm) k]

theorem mix12 (N k l m) : mix N l k m = mix N k l m := by
  unfold mix
  rw [ed_symm N m k l, tri_symm N k l m]; ring
theorem mix23 (N k l m) : mix N k m l = mix N k l m := by
  unfold mix
  rw [ed_symm N k l m, tri_symm N l m k]; ring

theorem mix_nonneg (hs : ShellOK) (hr : RowOK) (hk : k ≤ N) (hl : l ≤ N)
    (hm : m ≤ N) : 0 ≤ mix N k l m := by
  rcases le_total k l with h|h
  · rcases le_total l m with g|g
    · exact ordered hs hr hk h g
    rw [mix23 N k m l]
    rcases le_total k m with j|j
    · exact ordered hs hr hk j g
    rw [mix12 N m k l]
    exact ordered hs hr hm j h
  · rw [mix12 N l k m]
    rcases le_total k m with g|g
    · exact ordered hs hr hl h g
    rw [mix23 N l m k]
    rcases le_total l m with j|j
    · exact ordered hs hr hl j g
    rw [mix12 N m l k]
    exact ordered hs hr hm j h

end Peng.Critical
end

/- Polar.lean -/
/-! Polarization is an exact identity, including signed coefficients. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606

def U (x : ℕ → ℝ) (i : ℕ) := cr i ^ 5 * x i
def diff (x : ℕ → ℝ) (i : ℕ) := U x i - U x (i+1)

theorem U_eq (x : ℕ → ℝ) (i : ℕ) :
    U x i = (i:ℝ) ^ (5/3:ℝ) * x i := by
  unfold U cr
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

def lin (N : ℕ) (w f : ℕ → ℝ) := ∑ i ∈ Icc 1 N, w i * f i

def wt (N : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :=
  lin N w (fun k => lin N w (fun l => lin N w (f k l)))

theorem lin_box (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    lin N w (fun k => box N (f k)) =
    box N (fun a b => lin N w (fun k => f k a b)) := by
  unfold lin box
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem wt_box (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => box N (f k l m)) =
    box N (fun a b => wt N w (fun k l m => f k l m a b)) := by
  simp only [wt,lin_box]

theorem wt_prod (N) (w f g h : ℕ → ℝ) (v : ℝ) :
    wt N w (fun k l m => v * f k * g l * h m) =
      v * lin N w f * lin N w g * lin N w h := by
  rw [show v * lin N w f * lin N w g * lin N w h = v * lin N w h * lin N w g * lin N w f by ring]
  simp only [wt, lin, mul_sum, sum_mul]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro m _
  ring

theorem lin_swap (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    lin N w (fun k => lin N w (fun l => f l k)) =
    lin N w (fun l => lin N w (f l)) := by
  simp only [lin,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  ring

theorem wt12 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f l k m) = wt N w f :=
  lin_swap N w (fun k l => lin N w (f k l))

theorem wt23 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f k m l) = wt N w f := by
  unfold wt
  simp only [lin_swap N w (f _)]

theorem wt312 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f m k l) = wt N w f := by
  rw [wt23 N w (fun k l m => f l k m), wt12]

theorem wt231 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f l m k) = wt N w f := by
  rw [wt12 N w (fun k l m => f k m l), wt23]

theorem wt_add (N) (w : ℕ → ℝ) (f g : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f k l m + g k l m) = wt N w f + wt N w g := by
  simp only [wt,lin,mul_add,sum_add_distrib]

theorem wt_sub (N) (w : ℕ → ℝ) (f g : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f k l m - g k l m) = wt N w f - wt N w g := by
  simp only [wt,lin,mul_sub,sum_sub_distrib]

theorem wt_two (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => 2 * f k l m) = 2 * wt N w f := by
  simp only [two_mul,wt_add]

variable {N : ℕ} {x : ℕ → ℝ}

theorem synth (cut : ∀ i, N < i → x i = 0) {a : ℕ} (ha : 1 ≤ a) :
    lin N (diff x) (fun k => gate k a) = U x a := by
  have he : (Icc 1 N).filter (fun k => a ≤ k) = Icc a N := by
    ext k; simp only [mem_filter, mem_Icc]; omega
  unfold lin gate
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]
  by_cases h : a ≤ N
  · have hh := sum_Icc_sub h (U x)
    unfold diff
    rw [sum_sub_distrib] at *
    have hv : U x (N+1) = 0 := by simp [U, cut _ (by omega : N < N+1)]
    linarith
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge h), U, cut a (by omega)]

theorem eval_ed (cut : ∀ i, N < i → x i = 0) :
    wt N (diff x) (ed N) = A N x * E3 N x := by
  unfold ed
  rw [wt_box N _ (fun k l m a b => Q a b * gate k a * gate l b * gate m b)]
  unfold A E3 box
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have ha' := (mem_Icc.mp ha).1
  have hb' := (mem_Icc.mp hb).1
  have hca := cr_pos ha'
  have hcb := cr_pos hb'
  rw [wt_prod N _ (fun k => gate k a) (fun l => gate l b) (fun m => gate m b),
    synth cut ha',synth cut hb']
  unfold U Q
  rw [← cr_cube b]
  field_simp

theorem eval_tri (cut : ∀ i, N < i → x i = 0) :
    wt N (diff x) (tri N) = C N x := by
  unfold tri
  rw [wt_box N _ (fun k l m a b => K a b * gate k a * gate l b * gate m (a+b))]
  unfold box C
  simp only
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have ha' := (mem_Icc.mp ha).1
  have hb' := (mem_Icc.mp hb).1
  have hc : 1 ≤ a+b := by omega
  have hca := cr_pos ha'
  have hcb := cr_pos hb'
  have hcc := cr_pos hc
  rw [wt_prod N _ (fun k => gate k a) (fun l => gate l b) (fun m => gate m (a+b)),
    synth cut ha',synth cut hb',synth cut hc]
  unfold U K
  rw [← Nat.cast_add, ← cr_cube (a+b)]
  field_simp

theorem eval_mix (cut : ∀ i, N < i → x i = 0) :
    wt N (diff x) (mix N) = 3 * (2 * A N x * E3 N x - C N x) := by
  unfold mix
  rw [wt_sub, wt_two, wt_add, wt_add, wt_add, wt_add,
    wt12 N _ (ed N), wt312 N _ (ed N), wt23 N _ (tri N), wt231 N _ (tri N),
    eval_ed cut, eval_tri cut]
  ring

theorem monotone_of_checks (hs : ShellOK) (hr : RowOK)
    (cut : ∀ i, N < i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (n+1) ≤ (n:ℝ) ^ (5/3:ℝ) * x n) :
    C N x ≤ 2 * A N x * E3 N x := by
  have hd (k) (hk : k ∈ Icc 1 N) : 0 ≤ diff x k := by
    unfold diff
    rw [U_eq,U_eq]
    exact sub_nonneg.mpr (decr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have he : 0 ≤ wt N (diff x) (mix N) :=
    sum_nonneg fun k hk => mul_nonneg (hd k hk)
      (sum_nonneg fun l hl => mul_nonneg (hd l hl)
        (sum_nonneg fun m hm => mul_nonneg (hd m hm)
          (mix_nonneg hs hr (mem_Icc.mp hk).2 (mem_Icc.mp hl).2 (mem_Icc.mp hm).2)))
  rw [eval_mix cut] at he
  linarith

end Peng.Critical
end

/- RowArithmetic.lean -/
/-! Algebraic inequalities for the prefix row estimate. -/
noncomputable section
namespace Peng.Critical.Row
open Finset

private theorem mono_cube {x y : ℝ} (hy : 0 ≤ y) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra! hxy
  exact (not_lt.mpr h) (pow_lt_pow_left₀ hxy hy (by decide))

set_option maxHeartbeats 1500000 in
theorem kernel_poly {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    27 * (x^6 + x^3*y^3 + y^6)^3 ≤
    (3*y^4 + x^3*y + 2*x^4)^3 * (x^3 + y^3)^2 := by
  let d := y - x
  have hd : 0 ≤ d := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  have hid : (3*y^4 + x^3*y + 2*x^4)^3 * (x^3 + y^3)^2 -
        27 * (x^6 + x^3*y^3 + y^6)^3 =
      x^4 * (135*x^14 + 1647*x^13*d + 8523*x^12*d^2 + 28012*x^11*d^3 +
        65811*x^10*d^4 + 117012*x^9*d^5 + 161851*x^8*d^6 + 176136*x^7*d^7 +
        150747*x^6*d^8 + 100405*x^5*d^9 + 50922*x^4*d^10 + 18936*x^3*d^11 +
        4842*x^2*d^12 + 756*x*d^13 + 54*d^14) := by
    have he : y = x + d := by unfold d; ring
    rw [he]
    ring
  rw [hid]
  positivity

theorem kernel_root {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : z^3 = x^3+y^3) :
    3 * (x^6 + x^3*y^3 + y^6) ≤ (3*y^4 + x^3*y + 2*x^4) * z^2 := by
  have hy0 := hx.trans hy
  apply mono_cube (by positivity)
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz]
  exact_mod_cast kernel_poly hx hy

theorem step_one {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : y^3 = x^3 + 1) :
    1 / (3*y^4) ≤ 1 / x - 1 / y := by
  have hy := hx.trans_le hxy
  field_simp
  have h : x * (y^2 + x*y + x^2) ≤ 3*y^3 := by
    calc
      _ ≤ y * (y^2 + y*y + y^2) := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < y^2+x*y+x^2)).mp
  linear_combination h - 3*y^3*hc

theorem step_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : y^3 = x^3 + 1) :
    (1 / x^2 - 1 / y^2) / 2 ≤ 1 / (3*x^5) := by
  have hy := hx.trans_le hxy
  field_simp
  have h : 3*x^3*(x+y) ≤ 2*y^2*(y^2 + x*y + x^2) := by
    calc
      _ ≤ 3*x^3*(y+y) := by gcongr
      _ = 2*(x*y)*(x^2 + x*x + x^2) := by ring
      _ ≤ _ := by gcongr; nlinarith
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < y^2+x*y+x^2)).mp
  linear_combination h + 3*x^3*(x+y)*hc

theorem pow_three_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  gcongr

theorem crossing {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z^3 ≤ 2*y^3) :
    2 * x^3 * (1/(3*x^2*y^4) * (1 - x/y)) ≤ 1 / (4*x*z^2) := by
  have hy := hx.trans_le hxy
  have hp := hy.trans_le hyz
  have hz4 : z^4 ≤ (81/32)*y^4 := by
    apply mono_cube (by positivity)
    rw [← pow_mul, mul_comm 4 3, pow_mul]
    calc
      _ ≤ (2*y^3)^4 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 3]
        gcongr
        norm_num
  have hz1 : 1 - x/y ≤ 1 - x/z := by gcongr
  have hpol : 27*x^2*(z-x) ≤ 4*z^3 := by
    linear_combination mul_nonneg (sq_nonneg (2*z-3*x)) (by positivity : 0 ≤ z+3*x)
  calc
    _ ≤ 2 * x^3 * (1/(3*x^2*y^4) * (1 - x/z)) := by gcongr
    _ ≤ 2 * x^3 * ((81/32)/(3*x^2*z^4) * (1 - x/z)) := by
      have hh : 0 ≤ 1 - x/z := sub_nonneg.mpr ((div_le_one hp).mpr (hxy.trans hyz))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hh
      field_simp
      linarith
    _ ≤ _ := by field_simp; linarith

end Peng.Critical.Row
end

/- Row.lean -/
/-!
For each smaller index, telescope the long tail and charge both orientations
of all crossing terms against the row of Q on the boundary of the square.
-/
noncomputable section
namespace Peng.Critical
open Finset

namespace Row

theorem cr_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : cr a ≤ cr b := by
  by_contra! h
  have hc := pow_lt_pow_left₀ h (cr_pos (ha.trans hab)).le (by decide : (3:ℕ) ≠ 0)
  rw [cr_cube, cr_cube] at hc
  exact not_lt.mpr (Nat.cast_le.mpr hab) hc

theorem pointwise {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    max (T a b) 0 ≤ 1/(3*cr a^2*cr b^4) * (1 - cr a/cr b) := by
  have h1 := cr_pos ha
  have h2 := cr_pos (ha.trans hab)
  have hc := cr_pos (a := a+b) (by omega)
  have hle := cr_le ha hab
  have hsub : 0 ≤ 1 - cr a/cr b := sub_nonneg.mpr ((div_le_one h2).mpr hle)
  refine max_le ?_ (by positivity)
  have cub : cr (a+b)^3 = cr a^3 + cr b^3 := by simp only [cr_cube,Nat.cast_add]
  have h := kernel_root h1.le hle cub
  unfold T K Q
  rw [← cr_cube a, ← cr_cube b]
  field_simp
  linarith only [h]

def tail (a k : ℕ) : ℝ :=
  1/(cr a^2*cr k) - 1/(2*cr a*cr (k+1)^2)

theorem tail_nonneg {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    0 ≤ tail a k := by
  have h1 := cr_pos ha
  have h2 := cr_pos (ha.trans hak)
  have h3 := cr_pos (a := k+1) (by omega)
  have h4 := cr_le ha (show a ≤ k+1 by omega)
  have h5 := cr_le (ha.trans hak) (show k ≤ k+1 by omega)
  unfold tail
  apply sub_nonneg.mpr
  field_simp
  calc
    _ ≤ cr (k+1) * cr (k+1) := by gcongr
    _ ≤ _ := by nlinarith

theorem step {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    max (T a (n+1)) 0 ≤ tail a n - tail a (n+1) := by
  have hn := ha.trans han
  have hn' : 1 ≤ n+1 := by omega
  have hx := cr_pos ha
  have hy := cr_pos hn
  have hz := cr_pos hn'
  have ht := cr_pos (a := n+1+1) (by omega)
  have f := step_one hy (cr_le hn (Nat.le_succ n)) (by simp [cr_cube])
  have g := step_two hz (cr_le hn' (Nat.le_succ (n+1))) (by simp [cr_cube])
  refine (pointwise ha (show a ≤ n+1 by omega)).trans ?_
  unfold tail
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) (1/cr a^2)*f + (1/cr a)*g

theorem tail_sum (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    ∑ b ∈ Icc (k+1) m, max (T a b) 0 ≤ tail a k := by
  suffices h : (∑ b ∈ Icc (k+1) m, max (T a b) 0) ≤ tail a k - tail a m by
    exact h.trans (sub_le_self _ (tail_nonneg ha (hak.trans hkm)))
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Icc (k+1) (n+1) = insert (n+1) (Icc (k+1) n) by
           ext b; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
    linarith only [ih,step ha (hak.trans hn)]

theorem capped {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    tail a k + 1 / (4*cr a*cr k^2) + 3 / (50*cr a*cr k^2)
      ≤ 1 / (cr a^2*cr k) := by
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  have hy := cr_pos (a := k+1) (by omega)
  have hc : cr (k+1)^3 ≤ 2*cr k^3 := by
    simp only [cr_cube, Nat.cast_add, Nat.cast_one]
    have h : (1:ℝ) ≤ k := by exact_mod_cast ha.trans hak
    linarith
  have h2 : (cr (k+1)^2)^3 ≤ ((50/31)*cr k^2)^3 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul]
    calc
      _ ≤ (2*cr k^3)^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 3 2]
        gcongr
        norm_num
  have h : cr (k+1)^2 ≤ (50/31)*cr k^2 := by
    by_contra! h
    exact (not_lt.mpr h2) (pow_lt_pow_left₀ h (by positivity) (by decide))
  unfold tail
  have h' : 1 / (4*cr a*cr k^2) + 3 / (50*cr a*cr k^2) ≤ 1/(2*cr a*cr (k+1)^2) := by
    field_simp
    linarith
  linarith only [h']

theorem pay_cross (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    2 * (∑ b ∈ Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
      ≤ 1 / (4*cr a*cr k^2) := by
  let S := (Icc 1 k).filter (fun b => a ≤ b ∧ k < a+b)
  have hc : S.card ≤ a := by
    have hs : S ⊆ Icc (k+1-a) k := by
      intro b hb
      simp only [S,mem_filter,mem_Icc] at hb
      exact mem_Icc.mpr ⟨by omega, hb.1.2⟩
    refine (card_le_card hs).trans ?_
    rw [Nat.card_Icc]
    omega
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  have h : ∀ b ∈ S, 2 * max (T a b) 0 ≤ (1 / (4*cr a*cr k^2)) / a := by
    intro b hb
    simp only [S,mem_filter,mem_Icc] at hb
    have hzb : cr k^3 ≤ 2*cr b^3 := by
      rw [cr_cube, cr_cube]
      exact_mod_cast (show k ≤ 2*b by omega)
    rw [le_div_iff₀ (by positivity),← cr_cube a,mul_comm _ (cr a^3),← mul_assoc,mul_comm _ 2]
    exact (mul_le_mul_of_nonneg_left (pointwise ha hb.2.1) (by positivity)).trans
      (crossing hx (cr_le ha hb.2.1) (cr_le hb.1.1 hb.1.2) hzb)
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ _ ∈ S, (1 / (4*cr a*cr k^2)) / a := sum_le_sum h
    _ = (S.card:ℝ) * ((1 / (4*cr a*cr k^2)) / a) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (a:ℝ) * ((1 / (4*cr a*cr k^2)) / a) := by gcongr
    _ = _ := by field_simp

theorem boundary (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    1 / (cr a^2*cr k) ≤ ∑ b ∈ Icc 1 k, if k < a+b then Q a b else 0 := by
  let S := (Icc 1 k).filter (fun b => k < a+b)
  have hS : S = Icc (k+1-a) k := by
    ext b
    simp only [S,mem_filter,mem_Icc]
    omega
  have hc : S.card = a := by rw [hS,Nat.card_Icc];omega
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  rw [← sum_filter]
  calc
    _ = ∑ _ ∈ S, 1 / (cr a^5 * cr k) := by
        rw [sum_const,nsmul_eq_mul,hc,← cr_cube a]
        field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      have hb' := mem_Icc.mp (mem_filter.mp hb).1
      have hy := cr_pos hb'.1
      unfold Q
      have hr := cr_le hb'.1 hb'.2
      gcongr

end Row

theorem row_strengthened (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    (∑ b ∈ Finset.Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Finset.Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
    + 3 / (50*cr a*cr k^2)
      ≤ ∑ b ∈ Finset.Icc 1 k, if k < a+b then Q a b else 0 := by
  exact (add_le_add_left (add_le_add (Row.tail_sum a k m ha hak hkm)
        (Row.pay_cross a k ha hak)) _).trans ((Row.capped ha hak).trans (Row.boundary a k ha hak))

theorem row (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    (∑ b ∈ Finset.Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Finset.Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
      ≤ ∑ b ∈ Finset.Icc 1 k, if k < a+b then Q a b else 0 := by
  have h := cr_pos ha
  have z := cr_pos (ha.trans hak)
  exact (le_add_of_nonneg_right (by positivity)).trans (row_strengthened a k m ha hak hkm)

end Peng.Critical
end

/- RowReserve.lean -/
/-! A uniform quantitative reserve at every positive prefix length. -/
noncomputable section
namespace Peng.Critical
open Finset
namespace Row

theorem cr_one : cr 1 = 1 := by simp [cr]

theorem diag : T 1 1 ≤ -(11/100) := by
  have hc : cr 2 ^ 3 = 2 := by rw [cr_cube]; norm_num
  have hp := cr_pos (a := 2) (by decide)
  have hl : (100:ℝ)/63 ≤ cr 2 ^ 2 := by
    by_contra! hh
    have := pow_lt_pow_left₀ hh (sq_nonneg _) (by decide : (3:ℕ) ≠ 0)
    rw [← pow_mul, mul_comm 2 3, pow_mul, hc] at this
    norm_num at this
  unfold T K Q
  simp only [cr_one, Nat.cast_one, show 1+1 = (2:ℕ) by decide]
  field_simp
  linarith only [hl]

def amount (k : ℕ) : ℝ := if k = 1 then 31/100 else 3/50

theorem per_row (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    (∑ b ∈ Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
      + amount k / k ≤ ∑ b ∈ Icc 1 k, if k < a+b then Q a b else 0 := by
  by_cases hk : k = 1
  · subst k
    have he : a = 1 := by omega
    subst a
    have h := tail_sum 1 1 m le_rfl le_rfl hkm
    have h' := capped (a := 1) (k := 1) le_rfl le_rfl
    have h'' := max_eq_right (show T 1 1 ≤ 0 by linarith [diag])
    simp [amount,h'',Q,cr_one]
    rw [cr_one] at h'
    linarith only [h,h']
  · apply le_trans _ (row_strengthened a k m ha hak hkm)
    apply add_le_add le_rfl
    have hp := cr_pos ha
    have hq := cr_pos (ha.trans hak)
    have hle := cr_le ha hak
    unfold amount
    rw [if_neg hk, ← cr_cube k]
    field_simp
    linarith only [hle]

variable {k N : ℕ}

theorem complete_gain (hs : ShellOK) (h2 : 2 ≤ k) (hk : k ≤ N) :
    box N (complete k) ≤ -(11/100) := by
  let R := Icc 1 N ×ˢ Icc 1 N
  let A := R.filter fun p => p.1 + p.2 ≤ k
  let B := (Icc 2 k).sigma fun c => Icc 1 (c-1)
  have he : (∑ p ∈ A, T p.1 p.2) = ∑ p ∈ B, T p.2 (p.1-p.2) := by
    refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp
    · rintro ⟨c,a⟩ hp
      simp only [B, mem_sigma, mem_Icc] at hp
      simp [Nat.add_sub_of_le (show a ≤ c by omega)]
    · intro p _
      simp
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, complete k a b) ≤ -(11/100)
  rw [← sum_product' (f := complete k)]
  unfold complete
  rw [← sum_filter]
  change (∑ p ∈ A, T p.1 p.2) ≤ -(11/100)
  rw [he]
  unfold B
  rw [sum_sigma]
  have hm : 2 ∈ Icc 2 k := mem_Icc.mpr ⟨le_rfl, h2⟩
  rw [← add_sum_erase _ _ hm]
  refine le_trans (add_le_add ?_ ?_) (add_zero (-(11/100):ℝ)).le
  · simpa using diag
  · exact sum_nonpos fun c hc => hs c (mem_Icc.mp (mem_of_mem_erase hc)).1

theorem budget_gain (h1 : 1 ≤ k) (hk : k ≤ N) :
    box N (fee k) + amount k ≤ box N (bank k) := by
  have cmp : box N (fee k) ≤ box N (fun a b => far k a b + 2 * direct k a b) := by
   calc
    _ ≤ box N (fun a b => far k a b + direct k a b + direct k b a) := by
      apply box_le
      intro a b ha _ hb _
      have hn := le_max_right (T a b) 0
      unfold fee direct far
      rw [T_symm a b]
      rw [Nat.add_comm b a]
      split_ifs <;> first | omega | linarith
    _ = box N (fun a b => far k a b + 2 * direct k a b) := by
      rw [box_add _ _ (fun a b => direct k b a), box_flip N (direct k), box_add, box_add,
        box_mul]
      ring
  refine le_trans (add_le_add cmp le_rfl) ?_
  have eq : (∑ a ∈ Icc 1 N, if a ≤ k then amount k / k else 0) = amount k := by
    have d : (Icc 1 N).filter (fun a => a ≤ k) = Icc 1 k := by
      ext a; simp only [mem_filter, mem_Icc]; omega
    rw [← sum_filter,d,sum_const,Nat.card_Icc,nsmul_eq_mul]
    simp
    field_simp
  rw [← eq]
  unfold box
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  by_cases h : a ≤ k
  · have fe : (Icc 1 N).filter (fun b => k < b) = Icc (k+1) N := by
      ext b; simp only [mem_filter, mem_Icc]; omega
    have de : (Icc 1 N).filter (fun b => b ≤ k) = Icc 1 k := by
      ext b; simp only [mem_filter, mem_Icc]; omega
    have he : ∀ (f : ℕ → ℝ), (∑ b ∈ Icc 1 N, if b ≤ k then f b else 0)
        = ∑ b ∈ Icc 1 k, f b := by
      intro f; rw [← sum_filter,de]
    rw [if_pos h,sum_add_distrib, ← mul_sum]
    simp only [far, direct, bank, h, true_and, ite_and]
    rw [← sum_filter, fe, he, he]
    simpa only [ite_and] using per_row a k N (mem_Icc.mp ha).1 h hk
  · simp [far,direct,bank,h]


end Row

theorem reserve (hs : ShellOK) {N k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N) :
    2 * box N (fee k) + 9/20 + 3 * box N (complete k) ≤ 2 * box N (bank k) := by
  have hb := Row.budget_gain h1 hk
  unfold Row.amount at hb
  by_cases h : k = 1
  · rw [if_pos h] at hb
    linarith only [hb,box_complete hs hk]
  · rw [if_neg h] at hb
    linarith only [hb,Row.complete_gain hs (by omega) hk]

end Peng.Critical
end

/- ShellPolynomial.lean -/
noncomputable section
namespace Peng.Critical.Shell
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def top (a b : ℝ) :=
  b^4*(40*b^6-10*a^3*b^3+4*a^6) + a^4*(40*a^6-10*a^3*b^3+4*b^6)
def bot (a b : ℝ) :=
  40*(a^3+b^3)^4-140*(a^3*b^3)*(a^3+b^3)^2 + 28*(a^3*b^3)^2

/-- The homogeneous gap has strictly positive coefficients in u and b,
apart from the vanishing top terms. -/
private theorem polynomial (u b : ℝ) (hu : 0 ≤ u) (hb : 0 < b) :
    (top (u+b) b)^3*((u+b)^3+b^3)^2 ≤ (bot (u+b) b)^3 := by
  have he : (bot (u+b) b)^3 - (top (u+b) b)^3*((u+b)^3+b^3)^2 =
    1984*u^0*b^36 +
    35712*u^1*b^35 +
    670272*u^2*b^34 +
    7853184*u^3*b^33 +
    66449280*u^4*b^32 +
    434437632*u^5*b^31 +
    2287101024*u^6*b^30 +
    9969192096*u^7*b^29 +
    36636332064*u^8*b^28 +
    114902662688*u^9*b^27 +
    310305317616*u^10*b^26 +
    726692516784*u^11*b^25 +
    1484303406160*u^12*b^24 +
    2656816248000*u^13*b^23 +
    4183222838952*u^14*b^22 +
    5810601693112*u^15*b^21 +
    7134436939704*u^16*b^20 +
    7752113189880*u^17*b^19 +
    7456302881224*u^18*b^18 +
    6344748111240*u^19*b^17 +
    4769198013024*u^20*b^16 +
    3158995751632*u^21*b^15 +
    1837344795384*u^22*b^14 +
    933887114184*u^23*b^13 +
    412222204696*u^24*b^12 +
    156729445080*u^25*b^11 +
    50783173800*u^26*b^10 +
    13826724840*u^27*b^9 +
    3103670880*u^28*b^8 +
    559243200*u^29*b^7 +
    77764000*u^30*b^6 +
    7833600*u^31*b^5 +
    508800*u^32*b^4 +
    16000*u^33*b^3 := by
    unfold bot top
    ring
  rw [← sub_nonneg, he]
  positivity

theorem poly_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a^3+b^3=1) : top a b ≤ bot a b := by
  have hh : (top a b)^3 ≤ (bot a b)^3 := by
    rcases le_total b a with h|h
    · have hq := polynomial (a-b) b (sub_nonneg.mpr h) hb
      rwa [sub_add_cancel,hs,one_pow,mul_one] at hq
    · have hq := polynomial (b-a) a (sub_nonneg.mpr h) ha
      rw [sub_add_cancel,show b^3+a^3=1 by linarith,one_pow,mul_one] at hq
      rwa [show top a b = top b a by unfold top; ring,
        show bot a b = bot b a by unfold bot; ring]
  exact (Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp hh

end Peng.Critical.Shell
end

/- ShellDeriv.lean -/
noncomputable section
namespace Peng.Critical.Shell
open Set (Ioo)
open Filter Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rt (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem rt_cube {x : ℝ} (hx : 0 ≤ x) : rt x ^ 3 = x := by
  unfold rt
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem rt_pos {x : ℝ} (hx : 0 < x) : 0 < rt x := Real.rpow_pos_of_pos hx _

theorem rt_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt rt (1/(3*rt x^2)) x := by
  have hh := Real.hasDerivAt_rpow_const (x := x) (p := 1/3) (Or.inl hx.ne')
  have hp := rt_pos hx
  have h : x ^ ((1:ℝ)/3 - 1) = rt x / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]; rfl
  rw [h] at hh
  have he : (1:ℝ)/3 * (rt x/x) = 1/(3*rt x^2) := by
    field_simp
    nlinarith [rt_cube hx.le]
  rwa [he] at hh

theorem rt_deriv' {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t => rt (1-t)) (-(1/(3*rt (1-x)^2))) x := by
  have h := (rt_deriv (sub_pos.mpr hx)).comp x ((hasDerivAt_id' x).const_sub 1)
  simp only [mul_neg,mul_one] at h
  exact h

/-- The numerators of the shell function and its derivatives. -/
def f (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (a^4+b^4-1+a^3*b^3)/(a^5*b^5)

def f' (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (-5*b^7+a^3*b^4+5*a^7-b^3*a^4+5*b^3-5*a^3-2*a^3*b^6+2*a^6*b^3)/(3*a^8*b^8)

def rawBot (a b : ℝ) :=
  40*(a^6+b^6) - 50*a^3*b^3 - 10*(a^6+b^6)*a^3*b^3 + 8*a^6*b^6

def f'' (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (top a b - rawBot a b)/(9*a^11*b^11)

theorem first {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (f' x) x := by
  have ha := rt_deriv hx.1
  have hb := rt_deriv' hx.2
  have ha' := rt_pos hx.1
  have hb' := rt_pos (sub_pos.mpr hx.2)
  have hn := ((((ha.pow 4).add (hb.pow 4)).sub_const 1).add ((ha.pow 3).mul (hb.pow 3)))
  have hd := (ha.pow 5).mul (hb.pow 5)
  have h := hn.div hd (by change rt x^5*rt (1-x)^5 ≠ 0; positivity)
  convert h using 1 <;> try rfl
  · norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, f']
    generalize rt x = a at ha' ⊢
    generalize rt (1-x) = b at hb' ⊢
    field_simp
    ring

theorem second {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f' (f'' x) x := by
  have ha := rt_deriv hx.1
  have hb := rt_deriv' hx.2
  have ha' := rt_pos hx.1
  have hb' := rt_pos (sub_pos.mpr hx.2)
  have n1 := ((hb.pow 7).const_mul (-5)).add ((ha.pow 3).mul (hb.pow 4))
  have n2 := (n1.add ((ha.pow 7).const_mul 5)).sub ((hb.pow 3).mul (ha.pow 4))
  have n3 := (n2.add ((hb.pow 3).const_mul 5)).sub ((ha.pow 3).const_mul 5)
  have n4 := n3.sub (((ha.pow 3).const_mul 2).mul (hb.pow 6))
  have hn := n4.add (((ha.pow 6).const_mul 2).mul (hb.pow 3))
  have hd := ((ha.pow 8).const_mul 3).mul (hb.pow 8)
  have h := hn.div hd (by change 3*rt x^8*rt (1-x)^8 ≠ 0; positivity)
  convert h using 1 <;> try rfl
  · norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, f'', top, rawBot]
    generalize rt x = a at ha' ⊢
    generalize rt (1-x) = b at hb' ⊢
    field_simp
    ring

theorem f_symm (x : ℝ) : f (1-x) = f x := by
  simp only [f, sub_sub_cancel]
  ring

theorem sign_second {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : f'' x ≤ 0 := by
  have ha := rt_pos hx.1
  have hb := rt_pos (sub_pos.mpr hx.2)
  have hsum : rt x ^ 3 + rt (1-x)^3 = 1 := by
    rw [rt_cube hx.1.le, rt_cube (sub_nonneg.mpr hx.2.le)]; ring
  have eq : rawBot (rt x) (rt (1-x)) = bot (rt x) (rt (1-x)) := by
    generalize rt x = a, rt (1-x) = b at hsum ⊢
    have e : a^6+b^6 = (a^3+b^3)^2 - 2*a^3*b^3 := by ring
    unfold rawBot bot
    rw [e,hsum]
    ring
  dsimp only [f'']
  rw [eq]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (poly_bound ha hb hsum)) (by positivity)

theorem concave : ConcaveOn ℝ (Ioo 0 1) f := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ioo 0 1)
    (fun x hx => (first hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
  · exact fun _ hx => (first (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => (second (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => sign_second (interior_subset hx)

end Peng.Critical.Shell
end

/- ShellDiscrete.lean -/
noncomputable section
namespace Peng.Critical.Shell
open Finset
open Set (Ioo)
set_option maxHeartbeats 800000

/-- Concavity bounds the increment of a primitive over any closed subinterval. -/
theorem midpoint {f G : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioo 0 1) f)
    (hcont : ContinuousOn G (Set.Icc 0 1))
    (hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G (f t) t)
    (m d : ℝ) (hd : 0 < d) (hl : 0 ≤ m - d) (hr : m + d ≤ 1) :
    G (m+d) - G (m-d) ≤ 2*d*f m := by
  let D (t : ℝ) := G (m+t) - G (m-t) - 2*t*f m
  let D' (t : ℝ) := f (m+t) + f (m-t) - 2*f m
  have hc : ContinuousOn D (Set.Icc 0 d) := by
    have hc1 : ContinuousOn (fun t => G (m+t)) (Set.Icc 0 d) :=
      hcont.comp (continuous_const.add continuous_id).continuousOn
        (by intro t ht; change 0 ≤ m+t ∧ m+t ≤ 1; constructor <;> linarith [ht.1,ht.2])
    have hc2 : ContinuousOn (fun t => G (m-t)) (Set.Icc 0 d) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn
        (by intro t ht; change 0 ≤ m-t ∧ m-t ≤ 1; constructor <;> linarith [ht.1,ht.2])
    exact (hc1.sub hc2).sub (((continuous_const.mul continuous_id).mul continuous_const).continuousOn)
  have hanti : AntitoneOn D (Set.Icc 0 d) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := D') (convex_Icc 0 d) hc
    · rw [interior_Icc]
      intro t ht
      have ha := (hder (m+t) (by constructor <;> linarith [ht.1,ht.2])).comp t
        ((hasDerivAt_id' t).const_add m)
      have hb := (hder (m-t) (by constructor <;> linarith [ht.1,ht.2])).comp t
        ((hasDerivAt_id' t).const_sub m)
      have hc3 := ((hasDerivAt_id' t).const_mul 2).mul_const (f m)
      apply HasDerivAt.hasDerivWithinAt
      convert (ha.sub hb).sub hc3 using 1
      all_goals first | rfl | (dsimp [D']; ring)
    · rw [interior_Icc]
      intro t ht
      have h := hconc.2 (show m+t ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
        (show m-t ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
          show 1/2 * (m+t) + 1/2 * (m-t) = m by ring] at h
      dsimp [D']
      linarith
  have hz := hanti (show (0:ℝ) ∈ Set.Icc 0 d from ⟨le_rfl,hd.le⟩)
    (show d ∈ Set.Icc 0 d from ⟨hd.le,le_rfl⟩) hd.le
  simp only [D,add_zero,sub_zero,sub_self,mul_zero,zero_mul] at hz
  linarith

theorem interior_average {f G : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioo 0 1) f)
    (hcont : ContinuousOn G (Set.Icc 0 1))
    (hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G (f t) t)
    (hs : ∀ x, f (1-x) = f x)
    (hzero : G 1 = G 0) (c : ℕ) (hc : 2 ≤ c) :
    0 ≤ ∑ j ∈ Icc 1 (c-1), f ((j:ℝ) / c) := by
  let n := c-1
  have hn : 0 < n := by omega
  have hcn : c = n+1 := by omega
  have hnr : 0 < (n:ℝ) := by positivity
  have hcr : (c:ℝ) = n+1 := by exact_mod_cast hcn
  have h1 : (1:ℝ) < c := by linarith
  let F (i : ℕ) := G ((i:ℝ)/n)
  have step (i : ℕ) (hi : i ∈ range n) :
      F (i+1) - F i ≤ (1/(n:ℝ)) * f (((i+1:ℕ):ℝ)/c) := by
    have hni : (i:ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
    let d : ℝ := 1/(2*n)
    let m : ℝ := (2*i+1)/(2*n)
    have hd : 0 < d := by unfold d; positivity
    have hm : 0 < m := by unfold m; positivity
    have hml : m - d = i / (n:ℝ) := by dsimp [m,d]; field_simp; ring
    have hmr : m + d = ((i+1:ℕ):ℝ) / n := by
      dsimp [m,d]; push_cast; field_simp; ring
    have hl : 0 ≤ m-d := by rw [hml]; positivity
    have hr : m+d ≤ 1 := by rw [hmr, div_le_one hnr]; exact_mod_cast mem_range.mp hi
    have hm1 : m ∈ Ioo (0:ℝ) 1 := ⟨hm,by linarith⟩
    have hmon := hconc.2 hm1 (show 1-m ∈ Ioo (0:ℝ) 1 by constructor <;> linarith)
      (show (0:ℝ) ≤ 1 - 1/(2*c) by
        apply sub_nonneg.mpr; rw [div_le_one (by positivity : (0:ℝ) < 2*c)]; linarith)
      (show (0:ℝ) ≤ 1/(2*c) by positivity) (by ring)
    simp only [smul_eq_mul,hs] at hmon
    have hmid : (1-1/(2*(c:ℝ)))*m+1/(2*(c:ℝ))*(1-m) = ((i+1:ℕ):ℝ)/c := by
      dsimp [m]; push_cast; rw [hcr]; field_simp; ring
    rw [hmid] at hmon
    have h : f m ≤ f (((i+1:ℕ):ℝ)/c) := by linarith
    have hm' := midpoint hconc hcont hder m d hd hl hr
    rw [hmr, hml, show 2*d = 1/(n:ℝ) by dsimp [d]; ring] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hh := sum_le_sum step
  rw [sum_range_sub,← mul_sum] at hh
  have he : F n = F 0 := by simp [F, div_self hnr.ne', hzero]
  rw [he,sub_self] at hh
  have hx : (∑ i ∈ range n, f (((i+1:ℕ):ℝ)/c)) =
      ∑ i ∈ Icc 1 (c-1), f ((i:ℝ)/c) := by
    refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range] at hi; rw [mem_Icc]; omega
    · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
    · intro i _; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i _; rfl
  rw [hx] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)
end Peng.Critical.Shell
end

/- ShellPrimitive.lean -/
noncomputable section
namespace Peng.Critical.Shell
open Set (Ioo)
open Filter Topology
set_option maxHeartbeats 1500000

def raw (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (3/2)*(a^4-b^4-(a^3-b^3))/(a^2*b^2)

/-- Primitive in a form continuous at both endpoints. -/
def g (x : ℝ) :=
  let a := rt x
  let b := rt (1-x)
  (3/2)*a*b*(1/(1+b+b^2) - 1/(1+a+a^2))

theorem g_zero : g 1 = g 0 := by
  norm_num [g,rt, Real.zero_rpow]

theorem g_cont : ContinuousOn g (Set.Icc 0 1) := by
  have hr : Continuous rt := Real.continuous_rpow_const (by norm_num)
  have hs : Continuous (fun x => rt (1-x)) := hr.comp (continuous_const.sub continuous_id)
  have hp (x : ℝ) : 1 + x + x^2 ≠ 0 := by nlinarith [sq_nonneg (2*x+1)]
  unfold g
  exact (((continuous_const.mul hr).mul hs).mul
    ((continuous_const.div ((continuous_const.add hs).add (hs.pow 2)) (fun _ => hp _)).sub
     (continuous_const.div ((continuous_const.add hr).add (hr.pow 2)) (fun _ => hp _)))).continuousOn

theorem g_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : g x = raw x := by
  have ha := rt_pos hx.1
  have hb := rt_pos (sub_pos.mpr hx.2)
  have hsum : rt x ^ 3 + rt (1-x)^3 = 1 := by
    rw [rt_cube hx.1.le, rt_cube (sub_nonneg.mpr hx.2.le)]; ring
  dsimp only [g,raw]
  generalize rt x = a, rt (1-x) = b at ha hb hsum ⊢
  have he : a^4-b^4-(a^3-b^3) =
       a^3*b^3*(1/(1+b+b^2) - 1/(1+a+a^2)) := by
    have e1 : a-1 = -b^3/(1+a+a^2) := by
      field_simp
      linarith
    have e2 : b-1 = -a^3/(1+b+b^2) := by
      field_simp
      linarith
    rw [show a^4-b^4-(a^3-b^3)=a^3*(a-1)-b^3*(b-1) by ring, e1,e2]
    ring
  rw [he]
  field_simp

theorem g_deriv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt g (f x) x := by
  have ha := rt_deriv hx.1
  have hb := rt_deriv' hx.2
  have ha' := rt_pos hx.1
  have hb' := rt_pos (sub_pos.mpr hx.2)
  have hn := ((((ha.pow 4).sub (hb.pow 4)).sub ((ha.pow 3).sub (hb.pow 3))).const_mul (3/2))
  have hd := (ha.pow 2).mul (hb.pow 2)
  have h := hn.div hd (by change rt x^2*rt (1-x)^2 ≠ 0; positivity)
  have hsum : rt x ^ 3 + rt (1-x)^3 = 1 := by
    rw [rt_cube hx.1.le, rt_cube (sub_nonneg.mpr hx.2.le)]; ring
  have hraw : HasDerivAt raw (f x) x := by
    convert h using 1 <;> try rfl
    norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, f]
    generalize rt x = a, rt (1-x) = b at ha' hb' hsum ⊢
    rw [show a^4+b^4-1+a^3*b^3 =
      (a^3+b^3)*(a^4+b^4)-(a^3+b^3)^2+a^3*b^3 by rw [hsum]; ring]
    field_simp
    ring
  exact hraw.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun _ ht => g_eq ht)

theorem pos_sum (c : ℕ) (hc : 2 ≤ c) :
    0 ≤ ∑ j ∈ Finset.Icc 1 (c-1), f ((j:ℝ) / c) :=
  interior_average concave g_cont g_deriv f_symm g_zero c hc

end Peng.Critical.Shell
end

/- Shell.lean -/
noncomputable section
namespace Peng.Critical
open Finset
set_option maxHeartbeats 1500000

theorem Shell.identity {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Shell.f ((a:ℝ) / ↑(a+b)) = -((↑(a+b) : ℝ)^2) * T a b := by
  have hc : 1 ≤ a+b := by omega
  have A := cr_pos ha
  have B := cr_pos hb
  have C := cr_pos hc
  have hu : 1-(a:ℝ)/↑(a+b) = (b:ℝ)/↑(a+b) := by
    push_cast; field_simp; ring
  have hr {u : ℕ} : Shell.rt ((u:ℝ)/↑(a+b)) = cr u / cr (a+b) := by
    exact Real.div_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg (a+b)) (1/3 : ℝ)
  have he : cr (a+b)^3 = cr a^3+cr b^3 := by simp [cr_cube]
  dsimp only [Shell.f, T,K,Q]
  rw [hu,hr,hr,← cr_cube a,← cr_cube b,← cr_cube (a+b)]
  generalize cr a = x, cr b = y, cr (a+b) = z at A B C he ⊢
  rw [show (x^3)^2+x^3*y^3+(y^3)^2 = z^6 - x^3*y^3 by
    rw [show z^6 = (z^3)^2 by ring,he]; ring]
  field_simp
  ring

/-- At fixed sum a+b=c, the critical kernel costs no more than both
orientations of the product budget together. -/
theorem shell (c : ℕ) (hc : 2 ≤ c) :
    (∑ a ∈ Finset.Icc 1 (c-1), T a (c-a)) ≤ 0 := by
  have h := Shell.pos_sum c hc
  have hs : (∑ a ∈ Icc 1 (c-1), Shell.f ((a:ℝ)/c)) =
      -((c:ℝ)^2) * ∑ a ∈ Icc 1 (c-1), T a (c-a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hah := mem_Icc.mp ha
    have hh := Shell.identity hah.1 (show 1 ≤ c-a by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ c)] at hh
  rw [hs,neg_mul] at h
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp h) (by positivity)

end Peng.Critical
end

/- Critical.lean -/
/-! Exact factor two, without any numerical certificate assumptions. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606

/-- The factor 2 for nonincreasing critical amplitudes, including
arbitrarily long truncated sequences with x_n = n^(-5/3). -/
theorem critical_monotone (N : ℕ) (x : ℕ → ℝ)
    (cut : ∀ i, N < i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (n+1) ≤ (n:ℝ) ^ (5/3:ℝ) * x n) :
    C N x ≤ 2 * A N x * E3 N x :=
  monotone_of_checks shell row cut decr

theorem mix_ordered_lower {N k l m : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N)
    (hl : k ≤ l) (hm : l ≤ m) : 9/20 ≤ mix N k l m := by
  have x := tri_le N hl (hl.trans hm)
  have y := tri_le N (hl.trans hm) hl
  rw [min_eq_left hm] at x
  rw [min_eq_right hm] at y
  have z := tri_small N hl (hl.trans hm)
  unfold mix
  rw [ed_eq _ _ hm, ed_eq _ _ (hl.trans hm), ed_eq _ _ hl]
  linarith only [x,y,z,reserve shell h1 hk,rect_mono N (hl.trans hm) k]

end Peng.Critical
end

/- RowUpper.lean -/
/-! Upper estimates for the budget near the end of a prefix and for the part
beyond a smaller prefix. All fractional-power sums telescope algebraically. -/
noncomputable section
namespace Peng.Critical
open Finset
namespace Row

theorem cr_nn (n : ℕ) : 0 ≤ cr n := Real.rpow_nonneg (by positivity) _
theorem cr_zero : cr 0 = 0 := by
  unfold cr
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]

theorem cr_succ (n : ℕ) : cr n ≤ cr (n+1) := by
  by_cases hn : n = 0
  · rw [hn,cr_zero]; exact cr_nn _
  · exact cr_le (by omega) (by omega)

theorem one_step {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hle : y ≤ x)
    (hc : x^3 = y^3 + 1) :
    1/x ≤ 3/2*(x^2-y^2) := by
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^2+x*y+y^2)).mp
  have hh : 2*(x^2+x*y+y^2) ≤ 3*x*(x+y) := by
    linear_combination mul_nonneg (by positivity : 0 ≤ x+2*y) (sub_nonneg.mpr hle)
  linear_combination hh - 3*x*(x+y)*hc

theorem two_step {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hle : y ≤ x)
    (hc : x^3 = y^3 + 1) :
    1/x^2 ≤ 3*(x-y) := by
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^2+x*y+y^2)).mp
  have hh : x^2+x*y+y^2 ≤ 3*x^2 := by
    linear_combination mul_nonneg (by positivity : 0 ≤ 2*x+y) (sub_nonneg.mpr hle)
  linear_combination hh - 3*x^2*hc

theorem five_step {x y : ℝ} (hy : 0 < y) (hle : y ≤ x)
    (hc : x^3 = y^3 + 1) :
    1/x^5 ≤ 3/2*(1/y^2-1/x^2) := by
  have hx := hy.trans_le hle
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^2+x*y+y^2)).mp
  have hh : 2*y^2*(x^2+x*y+y^2) ≤ 3*x^3*(x+y) := by
    calc
      _ ≤ 2*(x*y)*(x^2+x*x+x^2) := by
        gcongr; nlinarith
      _ = 3*x^3*(y+y) := by ring
      _ ≤ _ := by gcongr
  linear_combination hh - 3*x^3*(x+y)*hc

theorem telescoping (F G : ℕ → ℝ) (k m : ℕ) (hkm : k ≤ m)
    (step : ∀ n : ℕ, k ≤ n → F (n+1) ≤ G (n+1)-G n) :
    ∑ a ∈ Icc (k+1) m, F a ≤ G m - G k := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Icc (k+1) (n+1) = insert (n+1) (Icc (k+1) n) by
           ext b; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
    linarith only [ih,step n hn]

theorem one_sum (k m : ℕ) (hkm : k ≤ m) :
    ∑ a ∈ Icc (k+1) m, 1/cr a ≤ 3/2*(cr m^2-cr k^2) := by
  rw [mul_sub]
  refine telescoping (fun i => 1/cr i) (fun i => 3/2*cr i^2) k m hkm ?_
  intro n _
  rw [← mul_sub]
  exact one_step (cr_pos (by omega)) (cr_nn _) (cr_succ _) (by simp [cr_cube])

theorem two_sum (m : ℕ) :
    ∑ a ∈ Icc 1 m, 1/cr a^2 ≤ 3*cr m := by
  have hh := telescoping (fun i => 1/cr i^2) (fun i => 3*cr i) 0 m (by omega) (by
    intro n _
    rw [← mul_sub]
    exact two_step (cr_pos (by omega)) (cr_nn _) (cr_succ _) (by simp [cr_cube]))
  simpa only [zero_add, cr_zero, mul_zero, sub_zero] using hh

theorem five_sum (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ a ∈ Icc (k+1) m, 1/cr a^5 ≤ 3/2*(1/cr k^2) := by
  have hh := telescoping (fun i => 1/cr i^5) (fun i => -(3/2*(1/cr i^2))) k m hkm (by
    intro n hn
    rw [neg_sub_neg,← mul_sub]
    exact five_step (cr_pos (hk.trans hn)) (cr_succ _) (by simp [cr_cube]))
  rw [neg_sub_neg] at hh
  exact hh.trans (sub_le_self _ (by positivity))

theorem span (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    ∑ b ∈ Icc 1 k, (if k < a+b then Q a b else 0) ≤
      (3/2 / cr k) * (1/cr a^2) := by
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  have hy := cr_nn (k-a)
  have hs : (Icc 1 k).filter (fun b => k < a+b) = Icc (k-a+1) k := by
    ext b; simp only [mem_filter,mem_Icc]; omega
  have hspan : cr k^2 - cr (k-a)^2 ≤ cr a^3/cr k := by
    have my : cr (k-a) ≤ cr k := by
      by_cases h : k-a = 0
      · rw [h,cr_zero];exact hz.le
      exact cr_le (by omega) (by omega)
    rw [le_div_iff₀ hz]
    have eq : cr k^3 = cr a^3 + cr (k-a)^3 := by
      rw [cr_cube,cr_cube,cr_cube,Nat.cast_sub hak];ring
    linear_combination eq + mul_nonneg (sq_nonneg (cr (k-a))) (sub_nonneg.mpr my)
  rw [← sum_filter,hs]
  calc
    _ = 1/cr a^5 * (∑ b ∈ Icc (k-a+1) k, 1/cr b) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      unfold Q
      ring
    _ ≤ 1/cr a^5 * (3/2 * (cr a^3/cr k)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (one_sum _ k (Nat.sub_le k a)).trans (mul_le_mul_of_nonneg_left hspan (by positivity))
    _ = _ := by field_simp

end Row

theorem box_bank_le {N k : ℕ} (hk : k ≤ N) : box N (bank k) ≤ 9/2 := by
  by_cases hk' : k = 0
  · subst k
    have hh : box N (bank 0) ≤ box N (fun _ _ => 0) := by
      apply box_le; intro a b ha _ _ _
      simp [bank,show ¬ a ≤ 0 by omega]
    simpa [box] using hh.trans (show box N (fun _ _ => 0) ≤ 9/2 by norm_num [box])
  have hz := cr_pos (a := k) (by omega)
  have he (f : ℕ → ℝ) : (∑ a ∈ Icc 1 N, if a ≤ k then f a else 0)
      = ∑ a ∈ Icc 1 k, f a := by
    rw [← sum_filter]
    congr 1
    ext a; simp only [mem_filter,mem_Icc]; omega
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (if a ≤ k then (3/2 / cr k) * (1/cr a^2) else 0) := by
      unfold box
      apply sum_le_sum
      intro a ha
      split
      · rename_i h
        simp only [bank, h, true_and, ite_and]
        rw [he]
        exact Row.span a k (mem_Icc.mp ha).1 h
      · rename_i h
        simp [bank,h]
    _ = (3/2 / cr k) * (∑ a ∈ Icc 1 k, 1/cr a^2) := by rw [he,mul_sum]
    _ ≤ (3/2 / cr k) * (3*cr k) := mul_le_mul_of_nonneg_left (Row.two_sum k) (by positivity)
    _ = _ := by field_simp; norm_num

theorem tail_product {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (_hm : m ≤ N) :
    (∑ a ∈ Icc (k+1) m, ∑ b ∈ Icc 1 k, Q a b) ≤ 9/4 := by
  have hz := cr_pos hk
  have hs : ∑ b ∈ Icc 1 k, 1/cr b ≤ 3/2*cr k^2 := by
    simpa [Row.cr_zero] using Row.one_sum 0 k (Nat.zero_le _)
  have hp : 0 ≤ ∑ b ∈ Icc 1 k, 1/cr b := by
    exact sum_nonneg fun b hb => one_div_nonneg.mpr (Row.cr_nn b)
  calc
    _ = (∑ a ∈ Icc (k+1) m, 1/cr a^5) * (∑ b ∈ Icc 1 k, 1/cr b) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold Q
      ring
    _ ≤ (3/2*(1/cr k^2)) * (3/2*cr k^2) :=
      mul_le_mul (Row.five_sum k m hk hkm) hs hp (by positivity)
    _ = _ := by field_simp; norm_num

end Peng.Critical
end

/- Upper.lean -/
noncomputable section
namespace Peng.Critical
open Finset
variable {N k l m : ℕ}

def leak (k a b : ℕ) : ℝ :=
  if a ≤ k ∧ k < a+b then 1 / (2 * ((a+b:ℕ):ℝ)^2) else 0

def pot (k a b : ℕ) : ℝ := -(1/(2*((max k (a+b-1):ℕ):ℝ)))

theorem leak_le (hk : 1 ≤ k) (a b : ℕ) :
    leak k a b ≤ pot k a (b+1) - pot k a b := by
  have he : a+(b+1)-1 = a+b := by omega
  unfold pot leak
  rw [he]
  by_cases h : k < a+b
  · rw [max_eq_right (by omega : k ≤ a+b-1),max_eq_right h.le]
    have h1 : (1:ℝ) < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
    rw [Nat.cast_sub (show 1 ≤ a+b by omega),Nat.cast_one]
    have h2 : (0:ℝ) < ((a+b:ℕ):ℝ) - 1 := by linarith
    have h3 : (0:ℝ) < ((a+b:ℕ):ℝ) := by linarith
    split <;> field_simp <;> linarith
  · rw [max_eq_left (by omega : a+b-1 ≤ k),max_eq_left (by omega : a+b ≤ k)]
    simp [h]

theorem leak_total (h1 : 1 ≤ k) (hk : k ≤ N) : box N (leak k) ≤ 1/2 := by
  have hpos : (0:ℝ) < k := by positivity
  calc
    _ ≤ ∑ a ∈ Icc 1 N, if a ≤ k then 1/(2*(k:ℝ)) else 0 := by
      apply sum_le_sum
      intro a _
      by_cases h : a ≤ k
      · rw [if_pos h]
        apply (sum_le_sum (s := Icc 1 N) (fun b _ => leak_le h1 a b)).trans
        rw [sum_Icc_sub (h1.trans hk)]
        unfold pot
        rw [show max k (a+1-1) = k by omega]
        have hl : 0 ≤ 1 / (2 * ((max k (a+(N+1)-1):ℕ):ℝ)) := by positivity
        linarith
      · simp [leak,h]
    _ = _ := by
      have hh : (Icc 1 N).filter (fun a => a ≤ k) = Icc 1 k := by
        ext; simp only [mem_filter,mem_Icc]; omega
      rw [← sum_filter,hh,sum_const,Nat.card_Icc,nsmul_eq_mul]
      simp
      field_simp

theorem rect_tail (h1 : 1 ≤ k) (hkm : k ≤ m) (hm : m ≤ N) :
    rect N m k - rect N k k ≤ 9/4 := by
  have he : (Icc 1 N).filter (fun a => k < a ∧ a ≤ m) = Icc (k+1) m := by
    ext; simp only [mem_filter,mem_Icc]; omega
  have hf : (Icc 1 N).filter (fun b => b ≤ k) = Icc 1 k := by
    ext; simp only [mem_filter,mem_Icc]; omega
  refine le_trans (le_of_eq ?_) (tail_product h1 hkm hm)
  unfold rect box
  rw [← sum_sub_distrib,← he,← hf, sum_filter]
  apply sum_congr rfl; intro a _
  rw [← sum_sub_distrib, sum_filter]
  by_cases h : k < a ∧ a ≤ m
  · rw [if_pos h]
    apply sum_congr rfl; intro b _
    simp [gate,h.2,not_le.mpr h.1]
  · have eq : gate m a = gate k a := by
      unfold gate; split_ifs <;> first | omega | rfl
    simp [h,eq]

def KernelFloor : Prop := ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
    -(1:ℝ)/(2*((a+b:ℕ):ℝ)^2) ≤ T a b

theorem tri_lower (hf : KernelFloor) (hk : k ≤ l) (hl : l ≤ N)
    (h1 : 1 ≤ k) {j : ℕ} (hj : l ≤ j) (hm : l ≤ m) :
    rect N k l + rect N l k + box N (complete k) - 19/2 ≤ tri N k j m := by
  have cmp : box N (fun a b => W k l a b + complete k a b) ≤
      box N (fun a b => K a b * gate k a * gate j b * gate m (a+b)
        + bank l a b + bank l b a + leak k a b) := by
    apply box_le
    intro a b ha _ hb _
    have hq := Q_nn ha hb
    have hq' := Q_nn hb ha
    have hcb : 1 ≤ a+b := by omega
    have pa := cr_pos ha
    have pb := cr_pos hb
    have pc := cr_pos hcb
    have hn : 0 ≤ K a b * gate k a * gate j b * gate m (a+b) := by
      unfold K gate; split_ifs <;> positivity
    have hbank : 0 ≤ bank l a b := by unfold bank; split <;> linarith
    have hbank' : 0 ≤ bank l b a := by unfold bank; split <;> linarith
    have hz : 0 ≤ leak k a b := by unfold leak; split <;> positivity
    by_cases hc : a+b ≤ k
    · simp [W,gate,complete,hc,show a ≤ k by omega, show b ≤ l by omega,
        show b ≤ j by omega, show a+b ≤ m by omega, T]
      linarith
    rw [complete, if_neg hc, add_zero]
    by_cases hr : a ≤ k ∧ b ≤ l
    · have hbk := hr.1
      have hbl := hr.2
      simp only [W, gate, if_pos hbk, if_pos hbl, if_pos (show b ≤ j by omega), mul_one]
      by_cases h : a+b ≤ l
      · rw [if_pos (show a+b ≤ m by omega), mul_one, leak, if_pos ⟨hbk,lt_of_not_ge hc⟩]
        have := hf ha hb
        unfold T at this
        rw [neg_div] at this
        linarith
      · have hb1 : bank l a b = Q a b := if_pos ⟨by omega,hbl,by omega⟩
        have hb2 : bank l b a = Q b a := if_pos ⟨hbl,by omega,by omega⟩
        simp only [gate, if_pos hbk, if_pos (show b ≤ j by omega), mul_one] at hn
        linarith
    · have hw : W k l a b = 0 := by
        unfold W gate; split_ifs <;> first | omega | ring
      rw [hw]; linarith
  rw [box_add N (W k l), box_W, box_add, box_add, box_add,
    box_flip N (bank l)] at cmp
  unfold tri
  linarith only [cmp,box_bank_le hl,leak_total h1 (hk.trans hl)]

theorem ordered_upper (hf : KernelFloor)
    (hc : -(13:ℝ)/2 ≤ box N (complete k))
    (h1 : 1 ≤ k) (hl : k ≤ l) (hm : l ≤ m) (hN : m ≤ N) :
    mix N k l m ≤ 54 := by
  have x := tri_lower hf hl (hm.trans hN) h1 le_rfl hm
  have y := tri_lower hf hl (hm.trans hN) h1 hm le_rfl
  have z := tri_small N hl (hl.trans hm)
  unfold mix
  rw [ed_eq _ _ hm, ed_eq _ _ (hl.trans hm), ed_eq _ _ hl]
  linarith only [x,y,z,hc,rect_tail h1 (hl.trans hm) hN,
    box_bank_le (hl.trans (hm.trans hN))]

end Peng.Critical
end

/- ShellBounds.lean -/
noncomputable section
namespace Peng.Critical
open Finset
open Set (Ioo)
set_option maxHeartbeats 1300000
namespace Shell

/-- Concavity gives the reverse trapezoid estimate on each interior cell. -/
theorem trapezoid {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    (b-a) * (f a + f b) ≤ 2 * (g b - g a) := by
  let D (t : ℝ) := 2*(b-a)*g t + (b-t)^2*f a - (t-a)^2*f b
  let D' (t : ℝ) := 2*(b-a)*f t - 2*(b-t)*f a - 2*(t-a)*f b
  have hc : ContinuousOn D (Set.Icc a b) := by
    have hg : ContinuousOn g (Set.Icc a b) :=
      g_cont.mono (Set.Icc_subset_Icc ha.le hb.le)
    exact ((continuousOn_const.mul hg).add
      (((continuous_const.sub continuous_id).pow 2).mul continuous_const).continuousOn).sub
      (((continuous_id.sub continuous_const).pow 2).mul continuous_const).continuousOn
  have hm : MonotoneOn D (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D') (convex_Icc a b) hc
    · rw [interior_Icc]
      intro t ht
      have h := g_deriv t ⟨ha.trans ht.1,ht.2.trans hb⟩
      have h1 := (((hasDerivAt_id' t).const_sub b).pow 2).mul_const (f a)
      have h2 := (((hasDerivAt_id' t).sub_const a).pow 2).mul_const (f b)
      apply HasDerivAt.hasDerivWithinAt
      convert (((h.const_mul (2*(b-a))).add h1).sub h2) using 1 <;> try rfl
      norm_num [D']
      ring
    · rw [interior_Icc]
      intro t ht
      have hpos := sub_pos.mpr hab
      have h := concave.2 (show a ∈ Ioo (0:ℝ) 1 from ⟨ha,hab.trans hb⟩)
        (show b ∈ Ioo (0:ℝ) 1 from ⟨ha.trans hab,hb⟩)
        (div_nonneg (sub_nonneg.mpr ht.2.le) hpos.le)
        (div_nonneg (sub_nonneg.mpr ht.1.le) hpos.le) (by field_simp; ring)
      simp only [smul_eq_mul] at h
      rw [show (b-t)/(b-a)*a+(t-a)/(b-a)*b=t by field_simp; ring] at h
      field_simp at h
      dsimp [D']
      linarith
  have hz := hm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  dsimp [D] at hz
  linarith

theorem g_symm (x : ℝ) : g (1-x) = -g x := by
  simp only [g, sub_sub_cancel]; ring

theorem g_lower {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : -rt x ≤ g x := by
  have ha := rt_pos hx.1
  have hb := rt_pos (sub_pos.mpr hx.2)
  have hc := rt_cube (sub_nonneg.mpr hx.2.le)
  dsimp only [g]
  generalize rt x = a, rt (1-x) = b at ha hb hc ⊢
  have hb1 : b ≤ 1 := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1) (by decide : (3:ℕ) ≠ 0)
    rw [one_pow,hc] at h'
    linarith [hx.1]
  have h1 : (1:ℝ)/3 ≤ 1/(1+b+b^2) := by
    field_simp
    nlinarith
  have h2 : (1:ℝ)/(1+a+a^2) ≤ 1 := by field_simp; nlinarith
  calc
    -a ≤ 3/2*a*b * ((1:ℝ)/3-1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (by positivity)

theorem f_upper {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : f x ≤ 1/2 := by
  have h := concave.2 hx (show 1-x ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [hx.1,hx.2])
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, f_symm] at h
  rw [show 1/2*x + 1/2*(1-x) = 1/2 by ring] at h
  suffices hh : f (1/2) ≤ 1/2 by linarith
  have hp := rt_pos (by norm_num : (0:ℝ) < 1/2)
  have hc := rt_cube (by norm_num : (0:ℝ) ≤ 1/2)
  dsimp only [f]
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  generalize rt (1/2) = a at hp hc ⊢
  have hu : a ≤ 4/5 := by
    by_contra! h'
    have h'' := pow_lt_pow_left₀ h' (by norm_num : (0:ℝ) ≤ 4/5) (by decide : (3:ℕ) ≠ 0)
    rw [hc] at h''
    norm_num at h''
  rw [show a^5*a^5=(a^3)^3*a by ring, show a^4=a^3*a by ring,hc]
  field_simp
  linarith

end Shell
theorem T_lower {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    -(1:ℝ)/(2*((a+b:ℕ):ℝ)^2) ≤ T a b := by
  have hpos : 0 < (↑(a+b) : ℝ) := by positivity
  have hx : (a:ℝ) / ↑(a+b) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by positivity, (div_lt_one hpos).mpr ?_⟩
    exact_mod_cast (show a < a+b by omega)
  have h := Shell.f_upper hx
  rw [Shell.identity ha hb] at h
  field_simp
  linarith


namespace Shell

theorem upper_sum (c : ℕ) (hc : 2 ≤ c) :
    (∑ j ∈ Icc 1 (c-1), f ((j:ℝ) / c)) ≤ 2*(c:ℝ)*(1/cr c)+1/2 := by
  let F (i : ℕ) := 2*(c:ℝ)*g ((i:ℝ)/c) - f ((i:ℝ)/c)
  have hc1 : (1:ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hc0 : (0:ℝ) < c := by linarith
  have step (i : ℕ) (hi : i ∈ Ico 1 (c-1)) :
      2 * f ((i:ℝ)/c) ≤ F (i+1) - F i := by
    have him := mem_Ico.mp hi
    have hl : (0:ℝ) < i := by exact_mod_cast him.1
    have hr : (i:ℝ)+1 < c := by exact_mod_cast (show i + 1 < c by omega)
    have h := trapezoid (div_pos hl hc0)
      ((div_lt_one hc0).mpr hr)
      ((div_lt_div_iff_of_pos_right hc0).mpr (show (i:ℝ) < i+1 by linarith))
    rw [show ((i:ℝ)+1)/c-i/c=1/c by ring] at h
    have ht := mul_le_mul_of_nonneg_left h hc0.le
    rw [← mul_assoc, mul_one_div, div_self hc0.ne'] at ht
    dsimp [F]; push_cast; linarith
  have hs := sum_le_sum step
  rw [←mul_sum,sum_Ico_sub F (by omega)] at hs
  have hcx : ((c-1:ℕ):ℝ)/c=1-1/c := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_div,div_self hc0.ne']
  dsimp only [F] at hs
  rw [hcx,Nat.cast_one,g_symm,f_symm] at hs
  have hm : 1/(c:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨one_div_pos.mpr hc0,(div_lt_one hc0).mpr hc1⟩
  have hg := g_lower hm
  have he : rt (1/(c:ℝ)) = 1/cr c := by
    unfold rt cr
    rw [Real.div_rpow (by norm_num) hc0.le,Real.one_rpow]
  rw [he] at hg
  rw [show Icc 1 (c-1) = Ico 1 (c-1+1) by ext; simp,
    sum_Ico_succ_top (show 1 ≤ c-1 by omega),hcx,f_symm]
  linarith only [hs,mul_le_mul_of_nonneg_left hg hc0.le,f_upper hm]

def pot (c : ℕ) := 6 / cr c + 1/(2*(c:ℝ))

theorem lower_sum (c : ℕ) (hc : 2 ≤ c) :
    pot c - pot (c-1) ≤ ∑ j ∈ Icc 1 (c-1), T j (c-j) := by
  have hc0 : 1 ≤ c := by omega
  have hcp : 1 ≤ c-1 := by omega
  have wc : (0:ℝ) < c := by positivity
  have h := upper_sum c hc
  have hs : (∑ a ∈ Icc 1 (c-1), f ((a:ℝ)/c)) =
      -((c:ℝ)^2) * ∑ a ∈ Icc 1 (c-1), T a (c-a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hah := mem_Icc.mp ha
    have hh := identity hah.1 (show 1 ≤ c-a by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ c)] at hh
  rw [hs] at h
  have hw : (0:ℝ) < ↑(c-1) := by positivity
  have hroot := cr_pos hc0
  have hpre := cr_pos hcp
  have hh : 1/(3*cr c^4) ≤ 1/cr (c-1) - 1/cr c :=
    Row.step_one hpre (Row.cr_le hcp (by omega)) (by
      rw [cr_cube, cr_cube, Nat.cast_sub hc0,Nat.cast_one]; ring)
  rw [show cr c^4=cr c * (c:ℝ) by rw [←cr_cube c]; ring] at hh
  have hplain : 1/(2*(c:ℝ)^2) ≤ 1/(2*↑(c-1)) - 1/(2*(c:ℝ)) := by
    field_simp
    rw [Nat.cast_sub hc0,Nat.cast_one]
    linarith
  have hs' : -(2*(c:ℝ)*(1/cr c)+1/2)/(c:ℝ)^2 ≤
       ∑ a ∈ Icc 1 (c-1), T a (c-a) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold pot
  rw [show -(2*(c:ℝ)*(1/cr c)+1/2)/(c:ℝ)^2 =
       -6*(1/(3*(cr c*(c:ℝ)))) - 1/(2*(c:ℝ)^2) by field_simp; ring] at hs'
  linear_combination 6*hh + hplain + hs'

end Shell

theorem complete_lower {N k : ℕ} (hk : k ≤ N) : -(13:ℝ)/2 ≤ box N (complete k) := by
  let R := Icc 1 N ×ˢ Icc 1 N
  let A := R.filter fun p => p.1 + p.2 ≤ k
  let B := (Icc 2 k).sigma fun c => Icc 1 (c-1)
  have he : (∑ p ∈ A, T p.1 p.2) = ∑ p ∈ B, T p.2 (p.1-p.2) := by
    refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp only [A, R, B, mem_filter, mem_product, mem_Icc, mem_sigma] at *
      omega
    · intro p hp
      simp
    · rintro ⟨c,a⟩ hp
      simp only [B, mem_sigma, mem_Icc] at hp
      simp [Nat.add_sub_of_le (show a ≤ c by omega)]
    · intro p _
      simp
  change -(13:ℝ)/2 ≤ (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, complete k a b)
  rw [← sum_product' (f := complete k)]
  unfold complete
  rw [← sum_filter]
  change -(13:ℝ)/2 ≤ (∑ p ∈ A, T p.1 p.2)
  rw [he]
  unfold B
  rw [sum_sigma]
  by_cases hk' : 1 ≤ k
  · have hset : Icc 2 k = Ico 2 (k+1) := by ext; simp
    rw [hset]
    have hstep (i : ℕ) (hi : i ∈ Ico 2 (k+1)) :
        Shell.pot ((i+1)-1) - Shell.pot (i-1) ≤
          ∑ a ∈ Icc 1 (i-1), T a (i-a) := by
      simpa using Shell.lower_sum i (mem_Ico.mp hi).1
    have hh := sum_le_sum hstep
    rw [sum_Ico_sub (fun j => Shell.pot (j-1)) (show 2 ≤ k+1 by omega)] at hh
    refine le_trans ?_ hh
    simp only [Nat.add_sub_cancel, show 2-1=(1:ℕ) by decide, Shell.pot, show cr 1 = 1 by simp [cr], Nat.cast_one]
    have hp := cr_pos hk'
    have hz : (0:ℝ) ≤ 6/cr k + 1/(2*(k:ℝ)) := by positivity
    linarith
  · rw [Icc_eq_empty_of_lt (by omega : k < 2),sum_empty]; norm_num
end Peng.Critical
end

/- Variation.lean -/
/-! A signed expansion in the critical basis. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606
variable {N k l m : ℕ}

theorem mix_bounds (hk : k ∈ Icc 1 N) (hl : l ∈ Icc 1 N) (hm : m ∈ Icc 1 N) :
    9/20 ≤ mix N k l m ∧ mix N k l m ≤ 54 := by
  have ord {a b c} (ha : a ∈ Icc 1 N) (_hb : b ∈ Icc 1 N) (hc : c ∈ Icc 1 N)
      (hab : a ≤ b) (hbc : b ≤ c) :
      9/20 ≤ mix N a b c ∧ mix N a b c ≤ 54 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact ⟨mix_ordered_lower h1 h2 hab hbc,
      ordered_upper T_lower (complete_lower h2) h1 hab hbc (mem_Icc.mp hc).2⟩
  rcases le_total k l with h|h
  · rcases le_total l m with g|g
    · exact ord hk hl hm h g
    rw [mix23 N k m l]
    rcases le_total k m with j|j
    · exact ord hk hm hl j g
    rw [mix12 N m k l]
    exact ord hm hk hl j h
  · rw [mix12 N l k m]
    rcases le_total k m with g|g
    · exact ord hl hk hm h g
    rw [mix23 N l m k]
    rcases le_total l m with j|j
    · exact ord hl hm hk j g
    rw [mix12 N m l k]
    exact ord hm hl hk j h


def drops (x : ℕ → ℝ) (i : ℕ) := max (diff x i) 0
def rises (x : ℕ → ℝ) (i : ℕ) := max (-diff x i) 0
def totalDrops (N : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Icc 1 N, drops x i
def totalRises (N : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Icc 1 N, rises x i

theorem signed_lower {a b c d e f V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hl : 9/20 ≤ V) (hu : V ≤ 54) :
    9/20*(a*b*c) - 54*(d*b*c+a*e*c+a*b*f+d*e*f) ≤
    (a-d)*((b-e)*((c-f)*V)) := by
  have hpos : 0 ≤ V := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ a*b*c by positivity)
  have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ d*b*c+a*e*c+a*b*f+d*e*f by positivity)
  have h3 : 0 ≤ V*(d*e*c+d*b*f+a*e*f) := by positivity
  linarith only [h1,h2,h3]

theorem signed_terms (x : ℕ → ℝ)
    (hk : k ∈ Icc 1 N) (hl : l ∈ Icc 1 N) (hm : m ∈ Icc 1 N) :
    9/20*(drops x k*drops x l*drops x m) -
    54*(rises x k*drops x l*drops x m + drops x k*rises x l*drops x m +
        drops x k*drops x l*rises x m + rises x k*rises x l*rises x m) ≤
    diff x k * (diff x l * (diff x m * mix N k l m)) := by
  have hd (i) : 0 ≤ drops x i := le_max_right _ _
  have hu (i) : 0 ≤ rises x i := le_max_right _ _
  have he (i) : drops x i - rises x i = diff x i := by
    unfold drops rises; rcases le_total (diff x i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  have p := mix_bounds hk hl hm
  simpa only [he] using signed_lower (hd k) (hd l) (hd m) (hu k) (hu l) (hu m) p.1 p.2

/-- The signed estimate holds without any monotonicity or nonnegativity premise. -/
theorem variation_bound (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0) :
    3/20 * totalDrops N x ^ 3 -
       18 * (3 * totalDrops N x ^ 2 * totalRises N x + totalRises N x ^ 3)
      ≤ 2 * A N x * E3 N x - C N x := by
  have cmp := sum_le_sum (s := Icc 1 N) (fun _ hk =>
    sum_le_sum (s := Icc 1 N) (fun _ hl =>
      sum_le_sum (s := Icc 1 N) (fun _ hm => signed_terms x hk hl hm)))
  have he := eval_mix cut
  simp only [wt,lin,mul_sum] at he
  rw [he] at cmp
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at cmp
  unfold totalDrops totalRises
  linarith only [cmp]

theorem totalRises_nonneg (N) (x : ℕ → ℝ) : 0 ≤ totalRises N x :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem variation_remainder (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0)
    (cond : 400 * totalRises N x ≤ totalDrops N x) :
    (1/100:ℝ) * totalDrops N x ^ 3 ≤ 2 * A N x * E3 N x - C N x := by
  apply le_trans _ (variation_bound N x cut)
  have hp : 0 ≤ totalDrops N x := sum_nonneg fun _ _ => le_max_right _ _
  have hn := totalRises_nonneg N x
  have hh : totalRises N x ≤ totalDrops N x / 400 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hh (sq_nonneg (totalDrops N x))
  have h2 := pow_le_pow_left₀ hn hh 3
  linarith only [h1,h2,pow_nonneg hp 3]

theorem critical_variation (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0)
    (cond : 400 * totalRises N x ≤ totalDrops N x) :
    C N x ≤ 2 * A N x * E3 N x := by
  have hp : 0 ≤ totalDrops N x := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [variation_remainder N x cut cond,pow_nonneg hp 3]

end Peng.Critical
end

/- Strict.lean -/
/-! Strictness, an exact monotone remainder and the critical power family. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606
variable {N : ℕ} {x : ℕ → ℝ}

theorem profile_le_drops (cut : ∀ i, N < i → x i = 0)
    {i : ℕ} (hi : 1 ≤ i) : U x i ≤ totalDrops N x := by
  rw [← synth cut hi]
  apply sum_le_sum
  intro k _
  simp only [gate,drops]
  split
  · rw [mul_one]; exact le_max_left _ _
  · rw [mul_zero]; exact le_max_right _ _

theorem critical_variation_strict (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0)
    (cond : 400 * totalRises N x ≤ totalDrops N x)
    (nonzero : ∃ n : ℕ, 1 ≤ n ∧ 0 < x n) :
    C N x < 2 * A N x * E3 N x := by
  obtain ⟨i,hi,hx⟩ := nonzero
  have hp := lt_of_lt_of_le (mul_pos (pow_pos (cr_pos hi) 5) hx) (profile_le_drops cut hi)
  have := variation_remainder N x cut cond
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) this)

theorem critical_monotone_remainder (N) (x : ℕ → ℝ)
    (cut : ∀ i, N < i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (n+1) ≤ (n:ℝ) ^ (5/3:ℝ) * x n) :
    3/20 * x 1 ^ 3 ≤ 2 * A N x * E3 N x - C N x := by
  have hd (k) (hk : k ∈ Icc 1 N) : 0 ≤ diff x k := by
    unfold diff
    rw [U_eq,U_eq]
    exact sub_nonneg.mpr (decr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have hr : totalRises N x = 0 :=
    sum_eq_zero fun k hk => max_eq_right (neg_nonpos.mpr (hd k hk))
  have hs := synth cut (a := 1) le_rfl
  have hp : totalDrops N x = x 1 := by
    rw [show x 1 = U x 1 by simp [U,cr], ← hs]
    refine sum_congr rfl fun k hk => ?_
    simp only [gate,if_pos (mem_Icc.mp hk).1,mul_one,drops,max_eq_left (hd k hk)]
  simpa only [hp,hr, mul_zero, zero_pow (by decide : (3:ℕ) ≠ 0),add_zero,sub_zero]
    using variation_bound N x cut

/-- All truncations of xₙ = n^(-5/3), with an explicit positive reserve. -/
def powerLaw (N i : ℕ) : ℝ := if i ≤ N then (i:ℝ) ^ (-(5/3:ℝ)) else 0

theorem power_law (N : ℕ) (hN : 1 ≤ N) :
    C N (powerLaw N) + 3/20 ≤ 2 * A N (powerLaw N) * E3 N (powerLaw N) := by
  have hp (i : ℕ) (hi : 1 ≤ i) (h : i ≤ N) :
      (i:ℝ) ^ (5/3:ℝ) * powerLaw N i = 1 := by
    rw [powerLaw,if_pos h, ← Real.rpow_add (by positivity : 0 < (i:ℝ)),add_neg_cancel,
      Real.rpow_zero]
  have h := critical_monotone_remainder N (powerLaw N)
    (fun i hi => if_neg (not_le.mpr hi)) (by
      intro i hi hin
      rw [hp i hi hin]
      by_cases h' : i+1 ≤ N
      · rw [hp (i+1) (by omega) h']
      · simp [powerLaw,h'])
  rw [show powerLaw N 1 = 1 by simp [powerLaw,hN],one_pow,mul_one] at h
  linarith

end Peng.Critical
end

/- Dilate.lean -/
/-! Exact factor two after compressing arithmetic supports through the origin. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606

/-- Compress the indices d,2d,3d,... to 1,2,3,... . -/
def compress (d : ℕ) (x : ℕ → ℝ) (i : ℕ) := x (d*i)

variable {N d : ℕ} {x : ℕ → ℝ}

theorem compress_cut (hd : 1 ≤ d) (cut : ∀ i, N < i → x i = 0) :
    ∀ i, N < i → compress d x i = 0 := by
  intro i hi
  exact cut _ (hi.trans_le (Nat.le_mul_of_pos_left i hd))

/-- The extra compressed indices contribute zero, so both sides may use
the same cutoff N even when d does not divide N. -/
theorem sum_compress (hd : 1 ≤ d) (f : ℕ → ℝ)
    (cut : ∀ i, N < i → f i = 0) (supp : ∀ i, ¬ d ∣ i → f i = 0) :
    (∑ i ∈ Icc 1 N, f i) = ∑ i ∈ Icc 1 N, f (d*i) := by
  symm
  have he : (∑ i ∈ Icc 1 N, f (d*i)) =
      ∑ i ∈ (Icc 1 N).filter (fun i => d*i ≤ N), f (d*i) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi h
    exact cut _ (lt_of_not_ge (fun hle => h (mem_filter.mpr ⟨hi,hle⟩)))
  have he' : (∑ i ∈ Icc 1 N, f i) =
      ∑ i ∈ (Icc 1 N).filter (fun i => d ∣ i), f i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi h
    exact supp _ (fun hdiv => h (mem_filter.mpr ⟨hi,hdiv⟩))
  rw [he,he']
  refine sum_bij (fun i _ => d*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1.trans (Nat.le_mul_of_pos_left i hd),hdi⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro j hj
    obtain ⟨hj,⟨i,rfl⟩⟩ := mem_filter.mp hj
    obtain ⟨hpos,hmax⟩ := mem_Icc.mp hj
    have hi : 1 ≤ i := by
      by_contra! h
      rw [show i = 0 by omega, mul_zero] at hpos
      omega
    exact ⟨i,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hi,(Nat.le_mul_of_pos_left i hd).trans hmax⟩,hmax⟩,rfl⟩
  · intro i _
    rfl

theorem A_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    A N x = A N (compress d x) := sum_compress hd x cut supp

theorem E3_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    E3 N x = (d:ℝ)^3 * E3 N (compress d x) := by
  unfold E3
  rw [sum_compress hd _ (fun i hi => by simp [cut i hi]) (fun i hi => by simp [supp i hi]),
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,compress,mul_pow,mul_assoc]

theorem C_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    C N x = (d:ℝ)^3 * C N (compress d x) := by
  unfold C
  rw [sum_compress hd _ (fun i hi => by simp [cut i hi]) (fun i hi => by simp [supp i hi]),
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_compress hd _ (fun j hj => by simp [cut j hj]) (fun j hj => by simp [supp j hj]),
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_mul,compress,Nat.mul_add]
  ring

theorem deficit_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    2 * A N x * E3 N x - C N x =
      (d:ℝ)^3 * (2 * A N (compress d x) * E3 N (compress d x) - C N (compress d x)) := by
  rw [A_compress hd cut supp, E3_compress hd cut supp, C_compress hd cut supp]
  ring

/-- The quantitative signed variation bound after compression. -/
theorem dilate_variation_bound (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    (d:ℝ)^3 * (3/20 * totalDrops N (compress d x) ^ 3 -
       18 * (3 * totalDrops N (compress d x) ^ 2 * totalRises N (compress d x) +
         totalRises N (compress d x) ^ 3)) ≤ 2 * A N x * E3 N x - C N x := by
  rw [deficit_compress hd cut supp]
  exact mul_le_mul_of_nonneg_left (variation_bound _ _ (compress_cut hd cut)) (by positivity)

/-- The factor 2 for sequences on multiples of d, with the variation
criterion tested on x(d), x(2d), ... . -/
theorem dilate_variation (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0)
    (cond : 400 * totalRises N (compress d x) ≤ totalDrops N (compress d x)) :
    C N x ≤ 2 * A N x * E3 N x := by
  rw [← sub_nonneg, deficit_compress hd cut supp]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (critical_variation _ _ (compress_cut hd cut) cond))

/-- The factor 2 when the compressed critical profile is nonincreasing. -/
theorem dilate_monotone (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (d*(n+1)) ≤ (n:ℝ) ^ (5/3:ℝ) * x (d*n)) :
    C N x ≤ 2 * A N x * E3 N x := by
  rw [← sub_nonneg, deficit_compress hd cut supp]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (critical_monotone _ _ (compress_cut hd cut) decr))

end Peng.Critical
end

#check Peng.Critical.mix_bounds
#check Peng.Critical.critical_monotone
#check Peng.Critical.critical_monotone_remainder
#check Peng.Critical.variation_bound
#check Peng.Critical.critical_variation
#check Peng.Critical.critical_variation_strict
#check Peng.Critical.power_law
#check Peng.Critical.dilate_variation
#print axioms Peng.Critical.shell
#print axioms Peng.Critical.row
#print axioms Peng.Critical.mix_bounds
#print axioms Peng.Critical.eval_mix
#print axioms Peng.Critical.critical_monotone
#print axioms Peng.Critical.critical_monotone_remainder
#print axioms Peng.Critical.variation_bound
#print axioms Peng.Critical.variation_remainder
#print axioms Peng.Critical.critical_variation
#print axioms Peng.Critical.critical_variation_strict
#print axioms Peng.Critical.power_law
#print axioms Peng.Critical.dilate_variation_bound
#print axioms Peng.Critical.dilate_variation
#print axioms Peng.Critical.dilate_monotone
