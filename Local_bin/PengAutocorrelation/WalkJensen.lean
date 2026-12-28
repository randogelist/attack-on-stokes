import Walk
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
/-!
# The mass of a finite mixture of integer walks

We evaluate 3/2 powers as x times the square root of x. Splitting off the
first step gives a single-step term supported below twice the smallest
allowed step, plus an average of translated shorter walks supported at or
above that threshold. Their contributions therefore add exactly. Jensen's
inequality bounds the second contribution recursively.
-/

noncomputable section

namespace Peng

open Finset Function

variable {α : Type*} [Fintype α] {p : α → ℝ} {a : α → ℤ}

/-- Split off the first increment of a path. -/
theorem walkLaw_succ (p : α → ℝ) (a : α → ℤ) (l : ℕ) (n : ℤ) :
    walkLaw p a (l+1) n = ∑ x, p x * walkLaw p a l (n - a x) := by
  let e : α × (Fin l → α) ≃ (Fin (l + 1) → α) := Fin.consEquiv (fun _ => α)
  unfold walkLaw
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  change (if n = ∑ j : Fin (l+1), a (Fin.cons (α := fun _ => α) x f j)
    then pathMass p (Fin.cons (α := fun _ => α) x f) else 0) = _
  unfold pathMass
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero,
    sub_eq_iff_eq_add', add_comm (a x)]

theorem walkLaw_one (p : α → ℝ) (a : α → ℤ) (n : ℤ) :
    walkLaw p a 1 n = ∑ x, if n = a x then p x else 0 := by
  rw [walkLaw_succ]
  simp [walkLaw, pathMass, sub_eq_zero]

theorem walkLaw_nonneg (hp₀ : ∀ x, 0 ≤ p x) (a : α → ℤ) (l : ℕ) (n : ℤ) :
    0 ≤ walkLaw p a l n := by
  refine sum_nonneg fun f _ => ?_
  split
  · exact prod_nonneg fun i _ => hp₀ (f i)
  · exact le_rfl

namespace WalkJensen

def psi (x : ℝ) := x * Real.sqrt x

@[simp] theorem psi_zero : psi 0 = 0 := zero_mul _

theorem psi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psi x :=
  mul_nonneg hx (Real.sqrt_nonneg _)

theorem psi_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : psi (x*y) = psi x * psi y := by
  unfold psi
  rw [Real.sqrt_mul hx]
  ring

/-- Supporting line inequality for the 3/2 power at b. -/
theorem tangent {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * Real.sqrt b * c - psi b ≤ 2 * psi c := by
  rw [← sub_nonneg]
  calc
    _ = (Real.sqrt c - Real.sqrt b)^2 * (2 * Real.sqrt c + Real.sqrt b) := by
      calc
        _ = 2 * (Real.sqrt c)^2 * Real.sqrt c -
            (3 * Real.sqrt b * (Real.sqrt c)^2 - (Real.sqrt b)^2 * Real.sqrt b) := by
          rw [Real.sq_sqrt hc, Real.sq_sqrt hb]
          unfold psi
          ring
        _ = _ := by ring
    _ ≥ 0 := mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem jensen (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (F : α → ℝ) (hF : ∀ x, 0 ≤ F x) :
    psi (∑ x, p x * F x) ≤ ∑ x, p x * psi (F x) := by
  let b := ∑ x, p x * F x
  have hb : 0 ≤ b := sum_nonneg fun x _ => mul_nonneg (hp₀ x) (hF x)
  have H : 3 * Real.sqrt b * b - psi b ≤ 2 * ∑ x, p x * psi (F x) := by
    calc
      _ = ∑ x, (3 * Real.sqrt b * (p x * F x) - psi b * p x) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hp, mul_one]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        calc
          _ = p x * (3 * Real.sqrt b * F x - psi b) := by ring
          _ ≤ p x * (2 * psi (F x)) := mul_le_mul_of_nonneg_left (tangent hb (hF x)) (hp₀ x)
          _ = _ := by ring
  change psi b ≤ _
  rw [show 3 * Real.sqrt b * b - psi b = 2 * psi b by unfold psi; ring] at H
  exact le_of_mul_le_mul_left H (by norm_num)

/-- Distinct labels represent distinct possible increments. -/
theorem one_step (hp₀ : ∀ x, 0 ≤ p x) (hinj : Injective a) (S : Finset ℤ) :
    (∑ n ∈ S, psi (walkLaw p a 1 n)) ≤ ∑ x, psi (p x) := by
  have point (n : ℤ) : psi (walkLaw p a 1 n) =
      ∑ x, if n = a x then psi (p x) else 0 := by
    rw [walkLaw_one]
    by_cases hn : ∃ x, n = a x
    · obtain ⟨x, rfl⟩ := hn
      have hx (y : α) (_ : y ∈ univ) (hy : y ≠ x) : a x ≠ a y :=
        fun he => hy (hinj he).symm
      rw [sum_eq_single_of_mem x (mem_univ x) (fun y h hy => if_neg (hx y h hy)),
        sum_eq_single_of_mem x (mem_univ x) (fun y h hy => if_neg (hx y h hy))]
      simp
    · push Not at hn
      simp [hn]
  simp only [point]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact psi_nonneg (hp₀ x)

/-- A convex combination of translates has no larger 3/2 mass. -/
theorem average_translate (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (a : α → ℤ) (F : ℤ → ℝ) (hF : ∀ n, 0 ≤ F n)
    {B : ℝ} (hB : ∀ T : Finset ℤ, ∑ n ∈ T, psi (F n) ≤ B) (S : Finset ℤ) :
    (∑ n ∈ S, psi (∑ x, p x * F (n - a x))) ≤ B := by
  calc
    _ ≤ ∑ n ∈ S, ∑ x, p x * psi (F (n - a x)) :=
      sum_le_sum fun n _ => jensen hp₀ hp (fun x => F (n - a x)) (fun _ => hF _)
    _ = ∑ x, p x * ∑ n ∈ S, psi (F (n - a x)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ x, p x * B := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp₀ x)
      have h := hB (S.image (fun i => i - a x))
      have hi : Set.InjOn (fun i => i - a x) (S : Set ℤ) := by
        intro i _ j _ he
        change i - a x = j - a x at he
        omega
      rw [sum_image hi] at h
      exact h
    _ = _ := by rw [← sum_mul, hp, one_mul]

/-- Weights in this auxiliary sum are indexed starting at zero. -/
def block (p : α → ℝ) (a : α → ℤ) (w : ℕ → ℝ) (L : ℕ) (n : ℤ) :=
  ∑ j ∈ range L, w j * walkLaw p a (j+1) n

theorem block_nonneg (hp₀ : ∀ x, 0 ≤ p x) (a : α → ℤ)
    {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (L : ℕ) (n : ℤ) :
    0 ≤ block p a w L n :=
  sum_nonneg fun j _ => mul_nonneg (hw j) (walkLaw_nonneg hp₀ a _ _)

theorem block_succ (p : α → ℝ) (a : α → ℤ) (w : ℕ → ℝ) (L : ℕ) (n : ℤ) :
    block p a w (L+1) n =
      (∑ x, p x * block p a (fun j => w (j+1)) L (n - a x)) +
        w 0 * walkLaw p a 1 n := by
  unfold block
  rw [sum_range_succ']
  apply congrArg (· + w 0 * walkLaw p a 1 n)
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset α))]
  refine sum_congr rfl fun j _ => ?_
  rw [walkLaw_succ, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {lo : ℤ}

/-- Every component of the block has at least one increment. -/
theorem block_vanish (p : α → ℝ) (hlo : 0 ≤ lo) (ha : ∀ x, lo ≤ a x)
    (w : ℕ → ℝ) (L : ℕ) {n : ℤ} (hn : n < lo) : block p a w L n = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have hsum (f : Fin (j+1) → α) : lo ≤ ∑ k, a (f k) := by
    rw [Fin.sum_univ_succ]
    exact (ha _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => hlo.trans (ha _)))
  have he : walkLaw p a (j+1) n = 0 :=
    sum_eq_zero fun f _ => if_neg (hn.trans_le (hsum f)).ne
  rw [he, mul_zero]

/-- Split the mass exactly at the jump from one to two increments. -/
theorem block_psi (p : α → ℝ) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    (w : ℕ → ℝ) (L : ℕ) (n : ℤ) :
    psi (block p a w (L+1) n) =
      psi (∑ x, p x * block p a (fun j => w (j+1)) L (n - a x)) +
        psi (w 0 * walkLaw p a 1 n) := by
  rw [block_succ]
  rcases lt_or_ge n (2 * lo) with hn | hn
  · have hzero (x : α) : block p a (fun j => w (j+1)) L (n - a x) = 0 :=
      block_vanish p hlo ha _ _ (by have := ha x; omega)
    simp [hzero]
  · have hzero : walkLaw p a 1 n = 0 := by
      rw [walkLaw_one]
      exact sum_eq_zero fun x _ => if_neg (hb x |>.trans_le hn).ne'
    simp [hzero]

theorem block_bound (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hinj : Injective a) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    (L : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (S : Finset ℤ) :
    (∑ n ∈ S, psi (block p a w L n)) ≤
      (∑ j ∈ range L, psi (w j)) * ∑ x, psi (p x) := by
  induction L generalizing w S with
  | zero => simp [block]
  | succ L ih =>
    simp only [block_psi p hlo ha hb w L, sum_add_distrib, psi_mul (hw 0)]
    rw [sum_range_succ', add_mul, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (one_step hp₀ hinj S) (psi_nonneg (hw 0)))
    let v := fun j => w (j+1)
    have hv (j : ℕ) := hw (j+1)
    exact average_translate hp₀ hp a (block p a v L) (block_nonneg hp₀ a hv L)
      (ih v hv) S

/-- Pad an arbitrary finite set of positive lengths to a consecutive range. -/
theorem sum_pad {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j) (F : ℕ → ℝ) :
    (∑ j ∈ range (J.sup id), if j+1 ∈ J then F (j+1) else 0) = ∑ j ∈ J, F j := by
  let G := fun j => if j ∈ J then F j else 0
  have hsub : J ⊆ Ico 1 (J.sup id + 1) := by
    intro j hj
    exact mem_Ico.mpr ⟨hJ j hj, Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  have h : (∑ j ∈ J, G j) = ∑ j ∈ Ico 1 (J.sup id + 1), G j :=
    sum_subset hsub (fun _ _ hj => if_neg hj)
  rw [sum_Ico_eq_sum_range] at h
  simp only [Nat.add_sub_cancel, add_comm 1] at h
  exact h.symm.trans (sum_congr rfl fun j hj => if_pos hj)

theorem mixture_bound (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hinj : Injective a) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j) {w : ℕ → ℝ} (hw : ∀ j ∈ J, 0 ≤ w j)
    (S : Finset ℤ) :
    (∑ n ∈ S, psi (walkMixture p a J w n)) ≤
      (∑ j ∈ J, psi (w j)) * ∑ x, psi (p x) := by
  let v := fun j => if j+1 ∈ J then w (j+1) else 0
  have hv (j : ℕ) : 0 ≤ v j := by
    unfold v
    split
    · exact hw _ ‹_›
    · exact le_rfl
  have hblock (n : ℤ) : block p a v (J.sup id) n = walkMixture p a J w n := by
    unfold block walkMixture
    simpa only [v, ite_mul, zero_mul] using
      sum_pad hJ (fun j => w j * walkLaw p a j n)
  have hweight : (∑ j ∈ range (J.sup id), psi (v j)) = ∑ j ∈ J, psi (w j) := by
    rw [← sum_pad hJ (fun j => psi (w j))]
    exact sum_congr rfl fun j _ => by unfold v; split <;> simp
  simpa only [hblock, hweight] using block_bound hp₀ hp hinj hlo ha hb (J.sup id) v hv S

theorem weighted_bound (y : α → ℝ) (hy : ∀ x, 0 ≤ y x)
    (hinj : Injective a) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j) {w : ℕ → ℝ} (hw : ∀ j ∈ J, 0 ≤ w j)
    (S : Finset ℤ) :
    let Y := ∑ x, y x
    let Q := walkMixture (fun x => y x / Y) a J w
    (∑ n ∈ S, psi (Y * Q n)) ≤ (∑ j ∈ J, psi (w j)) * ∑ x, psi (y x) := by
  intro Y Q
  have hY : 0 ≤ Y := sum_nonneg fun x _ => hy x
  rcases hY.eq_or_lt with h0 | hpos
  · simp only [← h0, zero_mul, psi_zero, sum_const_zero]
    exact mul_nonneg (sum_nonneg fun _ hj => psi_nonneg (hw _ hj))
      (sum_nonneg fun x _ => psi_nonneg (hy x))
  · let P := fun x => y x / Y
    have hP₀ (x : α) : 0 ≤ P x := div_nonneg (hy x) hpos.le
    have hP : ∑ x, P x = 1 := by
      simp only [P, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hpos.ne'
    have hval : psi Y * ∑ x, psi (P x) = ∑ x, psi (y x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by
        rw [← psi_mul hY, mul_div_cancel₀ (y x) hpos.ne']
    have H := mul_le_mul_of_nonneg_left (mixture_bound hP₀ hP hinj hlo ha hb hJ hw S)
      (psi_nonneg hY)
    rw [mul_left_comm (psi Y) (∑ j ∈ J, psi (w j)), hval] at H
    simp only [psi_mul hY, ← mul_sum]
    exact H

end WalkJensen

variable {I J : Finset ℕ} {y w : ℕ → ℝ}

/-- The 3/2-mass estimate for any set of increments in [lo, 2 lo) and any
finite set of observed shifts. The weights on positive lengths need only be
nonnegative. Zero total step mass and empty windows are allowed. -/
theorem walkMixture_jensen (S : Finset ℤ)
    {lo : ℕ} (hI : ∀ x ∈ I, lo ≤ x ∧ x < 2 * lo) (hy : ∀ x ∈ I, 0 ≤ y x)
    (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * ∑ x ∈ I, y x * Real.sqrt (y x) := by
  let a := fun x : I => (x.val : ℤ)
  have hinj : Injective a := fun _ _ he => Subtype.ext (Nat.cast_inj.mp he)
  have ha (x : I) : (lo : ℤ) ≤ a x := Int.ofNat_le.mpr (hI _ x.property).1
  have hb (x : I) : a x < 2 * (lo : ℤ) := by
    simpa only [a, Nat.cast_mul, Nat.cast_ofNat] using Int.ofNat_lt.mpr (hI _ x.property).2
  have H := WalkJensen.weighted_bound (fun x : I => y x) (fun x => hy _ x.property)
    hinj (Int.natCast_nonneg lo) ha hb hJ hw S
  simpa only [WalkJensen.psi, sum_coe_sort I y,
    sum_coe_sort I (fun x => y x * Real.sqrt (y x))] using H

/-- Apply the interval estimate at the actual scale t of a walk window,
using the least integer at least t / √2 as the lower bound. -/
theorem walkMixture_jensen_window (S : Finset ℤ) {t : ℝ}
    (hI : ∀ x ∈ I, t / Real.sqrt 2 ≤ x ∧ (x : ℝ) < t * Real.sqrt 2)
    (hy : ∀ x ∈ I, 0 ≤ y x) (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * ∑ x ∈ I, y x * Real.sqrt (y x) := by
  let r := t / Real.sqrt 2
  have hscale : t * Real.sqrt 2 = 2 * r := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    unfold r
    rw [← mul_div_assoc, eq_div_iff hs, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    ring
  refine walkMixture_jensen S (lo := ⌈r⌉₊) ?_ hy hJ hw
  intro x hx
  refine ⟨Nat.ceil_le.mpr (hI _ hx).1, ?_⟩
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ((hI _ hx).2.trans_eq hscale).trans_le
    (mul_le_mul_of_nonneg_left (Nat.le_ceil r) (by norm_num))

/-- Form used in the Hölder estimate, after bounding the step mass by √D. -/
theorem walkMixture_jensen_sqrt (S : Finset ℤ) {t D : ℝ}
    (hI : ∀ x ∈ I, t / Real.sqrt 2 ≤ x ∧ (x : ℝ) < t * Real.sqrt 2)
    (hy : ∀ x ∈ I, 0 ≤ y x) (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hD : (∑ x ∈ I, y x * Real.sqrt (y x)) ≤ Real.sqrt D) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * Real.sqrt D := by
  exact (walkMixture_jensen_window S hI hy hJ hw).trans (mul_le_mul_of_nonneg_left hD
    (sum_nonneg fun j hj => mul_nonneg (hw j hj) (Real.sqrt_nonneg _)))

/-- The window estimate summed over all integer shifts. -/
theorem walkMixture_jensen_finsum {t : ℝ}
    (hI : ∀ x ∈ I, t / Real.sqrt 2 ≤ x ∧ (x : ℝ) < t * Real.sqrt 2)
    (hy : ∀ x ∈ I, 0 ≤ y x) (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ᶠ n, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * ∑ x ∈ I, y x * Real.sqrt (y x) := by
  intro Y Q
  have hQ : HasFiniteSupport Q := walkMixture_finite _ _ _ _
  have h : HasFiniteSupport (fun n => (Y * Q n) * Real.sqrt (Y * Q n)) :=
    (hQ.fun_mul_right (fun _ => Y)).fun_mul_left _
  rw [finsum_eq_sum_of_support_subset _ (s := h.toFinset) (by rw [h.coe_toFinset])]
  exact walkMixture_jensen_window _ hI hy hJ hw

end Peng
