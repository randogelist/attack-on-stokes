import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation along integer walks

For a finitely supported real function, its autocorrelation deficit is half the
squared distance to a translate. Telescoping along the walk at each lattice
point and using Cauchy–Schwarz bounds the endpoint deficit by the walk length
times the sum of step deficits. Neither the function nor the steps need a sign
condition.

Averaging over finite independent paths then over their lengths proves the
window estimate with the second moment of the length law. The endpoint
mixture is explicit, so no additional probabilistic assumption is needed.
-/

noncomputable section

namespace Peng

open Finset Function

/-- Autocorrelation at shift n, with the sequence indexed by all integers. -/
def autocorr (Z : ℤ → ℝ) (n : ℤ) := ∑ᶠ i, Z i * Z (i + n)

/-- Squared change at i due to translation by n. -/
def sqChange (Z : ℤ → ℝ) (n i : ℤ) := (Z (i + n) - Z i) ^ 2

variable {Z : ℤ → ℝ}

private theorem finite_translate (hZ : HasFiniteSupport Z) (n : ℤ) :
    HasFiniteSupport (fun i => Z (i + n)) :=
  hZ.fun_comp_of_injective (Equiv.addRight n).injective

private theorem sum_translate (Z : ℤ → ℝ) (n : ℤ) :
    (∑ᶠ i, Z (i + n)) = ∑ᶠ i, Z i :=
  finsum_comp_equiv (Equiv.addRight n) (f := Z)

theorem sqChange_finite (hZ : HasFiniteSupport Z) (n : ℤ) :
    HasFiniteSupport (sqChange Z n) := by
  have h := (finite_translate hZ n).fun_sub hZ
  exact h.fun_comp (g := fun a : ℝ => a ^ 2) (by simp)

theorem sqChange_sum (hZ : HasFiniteSupport Z) (n : ℤ) :
    (∑ᶠ i, sqChange Z n i) = 2 * (autocorr Z 0 - autocorr Z n) := by
  have h0 := hZ.fun_mul_left Z
  have hn := finite_translate h0 n
  have hp := (hZ.fun_mul_left (fun i => Z (i + n))).fun_mul_right (fun _ => 2)
  calc
    _ = ∑ᶠ i, ((Z (i + n) * Z (i + n) + Z i * Z i) - 2 * (Z i * Z (i + n))) := by
        apply finsum_congr
        intro i
        unfold sqChange
        ring
    _ = _ := by
        rw [finsum_sub_distrib (hn.fun_add h0) hp, finsum_add_distrib hn h0,
          sum_translate (fun i => Z i * Z i) n, ← mul_finsum]
        simp only [autocorr, add_zero]
        ring

/-- Telescoping on a finite real sequence followed by Cauchy–Schwarz. -/
theorem sq_endpoint_le (f : ℕ → ℝ) (l : ℕ) :
    (f l - f 0) ^ 2 ≤ (l : ℝ) * ∑ j ∈ range l, (f (j+1) - f j) ^ 2 := by
  simpa only [one_mul, one_pow, sum_range_sub, sum_const, card_range, nsmul_eq_mul, mul_one]
    using sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1 : ℝ))
      (fun j => f (j+1) - f j)

/-- Walk location after the first j increments. -/
def walkPos (d : ℕ → ℤ) (j : ℕ) := ∑ r ∈ range j, d r

theorem sqChange_walk_le (Z : ℤ → ℝ) (d : ℕ → ℤ) (l : ℕ) (i : ℤ) :
    sqChange Z (walkPos d l) i ≤
      (l : ℝ) * ∑ j ∈ range l, sqChange Z (d j) (i + walkPos d j) := by
  simpa only [sqChange, walkPos, sum_range_succ, sum_range_zero, add_zero, add_assoc]
    using sq_endpoint_le (fun j => Z (i + walkPos d j)) l

/-- The endpoint deficit is at most the length times the sum of step deficits.
The empty walk is included. Only the first l values of d are used. -/
theorem autocorr_walk_le (hZ : HasFiniteSupport Z) (d : ℕ → ℤ) (l : ℕ) :
    autocorr Z 0 - autocorr Z (∑ j ∈ range l, d j) ≤
      (l : ℝ) * ∑ j ∈ range l, (autocorr Z 0 - autocorr Z (d j)) := by
  let F : ℕ → ℤ → ℝ := fun j i => sqChange Z (d j) (i + walkPos d j)
  have hF (j : ℕ) : HasFiniteSupport (F j) :=
    finite_translate (sqChange_finite hZ (d j)) (walkPos d j)
  have step (j : ℕ) : (∑ᶠ i, F j i) = 2 * (autocorr Z 0 - autocorr Z (d j)) :=
    (sum_translate (sqChange Z (d j)) (walkPos d j)).trans (sqChange_sum hZ (d j))
  have hs := HasFiniteSupport.sum (f := F) hF (range l)
  have h := finsum_le_finsum' (sqChange_finite hZ (walkPos d l))
    (hs.fun_mul_right (fun _ => (l : ℝ))) (sqChange_walk_le Z d l)
  rw [sqChange_sum hZ, ← mul_finsum,
    finsum_sum_comm (range l) (fun i j => F j i) (fun j _ => hF j)] at h
  simp only [step, ← mul_sum, walkPos] at h
  linarith

/-- The same estimate for an explicitly finite path. -/
theorem autocorr_walk_fin_le (hZ : HasFiniteSupport Z) {l : ℕ} (d : Fin l → ℤ) :
    autocorr Z 0 - autocorr Z (∑ j, d j) ≤
      (l : ℝ) * ∑ j, (autocorr Z 0 - autocorr Z (d j)) := by
  let D := fun j => if h : j < l then d ⟨j, h⟩ else 0
  have H := autocorr_walk_le hZ D l
  rw [← Fin.sum_univ_eq_sum_range D l, ← Fin.sum_univ_eq_sum_range
    (fun j => autocorr Z 0 - autocorr Z (D j)) l] at H
  simpa [D] using H

section Average

variable {α : Type*} [Fintype α] {p : α → ℝ}

/-- Weight of a fixed path of independent steps drawn with probabilities p. -/
def pathMass (p : α → ℝ) {l : ℕ} (f : Fin l → α) := ∏ j, p (f j)

theorem pathMass_sum (hp : ∑ x, p x = 1) (l : ℕ) :
    ∑ f : Fin l → α, pathMass p f = 1 := by
  unfold pathMass
  rw [← Fintype.prod_sum (fun (_ : Fin l) (x : α) => p x)]
  simp [hp]

theorem pathMass_marginal (hp : ∑ x, p x = 1) {l : ℕ} (j : Fin l) (g : α → ℝ) :
    ∑ f : Fin l → α, pathMass p f * g (f j) = ∑ x, p x * g x := by
  let G := fun (i : Fin l) (x : α) => p x * if i = j then g x else 1
  calc
    _ = ∑ f : Fin l → α, ∏ i, G i (f i) := by
      refine sum_congr rfl fun f _ => ?_
      unfold G pathMass
      rw [prod_mul_distrib]
      simp
    _ = ∏ i, ∑ x, G i x := (Fintype.prod_sum G).symm
    _ = _ := by
      rw [prod_eq_single j]
      · simp [G]
      · intro i _ hij
        simp [G, hij, hp]
      · simp

/-- Expected value of g at the endpoint of the l-step walk. -/
def walkMean (p : α → ℝ) (a : α → ℤ) (l : ℕ) (g : ℤ → ℝ) :=
  ∑ f : Fin l → α, pathMass p f * g (∑ j, a (f j))

/-- The endpoint deficit in expectation costs at most l² single-step deficits. -/
theorem autocorr_walk_mean_le (hZ : HasFiniteSupport Z)
    (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (a : α → ℤ) (l : ℕ) :
    (l : ℝ) ^ 2 * ∑ x, p x * autocorr Z (a x) ≤
      ((l : ℝ) ^ 2 - 1) * autocorr Z 0 + walkMean p a l (autocorr Z) := by
  let D := fun x => autocorr Z 0 - autocorr Z (a x)
  have H : (∑ f : Fin l → α, pathMass p f *
      (autocorr Z 0 - autocorr Z (∑ j, a (f j)))) ≤
      ∑ f : Fin l → α, pathMass p f * ((l : ℝ) * ∑ j, D (f j)) := by
    refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (autocorr_walk_fin_le hZ (fun j => a (f j))) ?_
    exact prod_nonneg fun j _ => hp₀ (f j)
  have Hleft : (∑ f : Fin l → α, pathMass p f *
      (autocorr Z 0 - autocorr Z (∑ j, a (f j)))) =
      autocorr Z 0 - walkMean p a l (autocorr Z) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, pathMass_sum hp, one_mul, walkMean]
  have Hright : (∑ f : Fin l → α, pathMass p f * ((l : ℝ) * ∑ j, D (f j))) =
      (l : ℝ) ^ 2 * (autocorr Z 0 - ∑ x, p x * autocorr Z (a x)) := by
    calc
      _ = (l : ℝ) * ∑ j : Fin l, ∑ f : Fin l → α, pathMass p f * D (f j) := by
        rw [sum_comm (s := (univ : Finset (Fin l))), mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [← mul_sum, mul_left_comm]
      _ = _ := by
        simp only [pathMass_marginal hp _ D, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [D, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
        ring
  rw [Hleft, Hright] at H
  linarith

/-- Endpoint law for paths of a single length. -/
def walkLaw (p : α → ℝ) (a : α → ℤ) (l : ℕ) (n : ℤ) :=
  ∑ f : Fin l → α, if n = ∑ j, a (f j) then pathMass p f else 0

private theorem finite_atom (k : ℤ) (b : ℝ) :
    HasFiniteSupport (fun n : ℤ => if n = k then b else 0) := by
  refine (Set.finite_singleton k).subset ?_
  intro n hn
  by_contra h
  exact hn (if_neg h)

theorem walkLaw_finite (p : α → ℝ) (a : α → ℤ) (l : ℕ) :
    HasFiniteSupport (walkLaw p a l) := by
  exact HasFiniteSupport.sum
    (f := fun (f : Fin l → α) (n : ℤ) =>
      if n = ∑ j, a (f j) then pathMass p f else 0)
    (fun f => finite_atom _ _) univ

theorem walkLaw_sum (p : α → ℝ) (a : α → ℤ) (l : ℕ) (g : ℤ → ℝ) :
    (∑ᶠ n, walkLaw p a l n * g n) = walkMean p a l g := by
  simp only [walkLaw, sum_mul]
  rw [finsum_sum_comm _ (fun n (f : Fin l → α) =>
    (if n = ∑ j, a (f j) then pathMass p f else 0) * g n)
    (fun f _ => (finite_atom _ _).fun_mul_left g)]
  unfold walkMean
  refine sum_congr rfl fun f _ => ?_
  rw [finsum_eq_single _ (∑ j, a (f j)) (fun _ hn => by simp [hn]), if_pos rfl]

/-- Distribution Q obtained by choosing the walk length with weights w. -/
def walkMixture (p : α → ℝ) (a : α → ℤ) (J : Finset ℕ) (w : ℕ → ℝ) (n : ℤ) :=
  ∑ l ∈ J, w l * walkLaw p a l n

theorem walkMixture_finite (p : α → ℝ) (a : α → ℤ) (J : Finset ℕ) (w : ℕ → ℝ) :
    HasFiniteSupport (walkMixture p a J w) :=
  HasFiniteSupport.sum (f := fun l n => w l * walkLaw p a l n)
    (fun l => (walkLaw_finite p a l).fun_mul_right _) J

theorem walkMixture_sum (p : α → ℝ) (a : α → ℤ) (J : Finset ℕ) (w : ℕ → ℝ)
    (g : ℤ → ℝ) :
    (∑ᶠ n, walkMixture p a J w n * g n) = ∑ l ∈ J, w l * walkMean p a l g := by
  simp only [walkMixture, sum_mul, mul_assoc]
  rw [finsum_sum_comm J (fun n l => w l * (walkLaw p a l n * g n))
    (fun l _ => ((walkLaw_finite p a l).fun_mul_left g).fun_mul_right _)]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_finsum, walkLaw_sum]

variable {J : Finset ℕ} {w : ℕ → ℝ}

theorem walkMixture_total (hp : ∑ x, p x = 1) (a : α → ℤ)
    (hw : ∑ l ∈ J, w l = 1) : ∑ᶠ n, walkMixture p a J w n = 1 := by
  simpa only [mul_one, walkMean, pathMass_sum hp, hw] using
    walkMixture_sum p a J w (fun _ => 1)

theorem walkMixture_nonneg (hp₀ : ∀ x, 0 ≤ p x) (a : α → ℤ)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (n : ℤ) : 0 ≤ walkMixture p a J w n := by
  refine sum_nonneg fun l hl => mul_nonneg (hw₀ l hl) (sum_nonneg fun f _ => ?_)
  split
  · exact prod_nonneg fun j _ => hp₀ (f j)
  · exact le_rfl

/-- Second moment M of the length distribution. -/
def walkMoment (J : Finset ℕ) (w : ℕ → ℝ) := ∑ l ∈ J, w l * (l : ℝ) ^ 2

/-- Average the fixed-length estimate over the length distribution. -/
theorem autocorr_mixture_le (hZ : HasFiniteSupport Z)
    (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (a : α → ℤ)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (hw : ∑ l ∈ J, w l = 1) :
    walkMoment J w * ∑ x, p x * autocorr Z (a x) ≤
      (walkMoment J w - 1) * autocorr Z 0 + ∑ᶠ n, walkMixture p a J w n * autocorr Z n := by
  rw [walkMixture_sum]
  have h := sum_le_sum (s := J) (fun l hl =>
    mul_le_mul_of_nonneg_left (autocorr_walk_mean_le hZ hp₀ hp a l) (hw₀ l hl))
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul,
    mul_sub, mul_one, sum_sub_distrib, hw] at h
  exact h

/-- The window inequality, allowing zero total weight. For positive Y, the
step distribution is y/Y. At Y = 0 the two sides vanish. -/
theorem autocorr_weighted_walk_le (hZ : HasFiniteSupport Z) (y : α → ℝ)
    (hy : ∀ x, 0 ≤ y x) (a : α → ℤ)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (hw : ∑ l ∈ J, w l = 1) :
    let Y := ∑ x, y x
    walkMoment J w * ∑ x, y x * autocorr Z (a x) ≤
      (walkMoment J w - 1) * Y * autocorr Z 0 +
      Y * ∑ᶠ n, walkMixture (fun x => y x / Y) a J w n * autocorr Z n := by
  intro Y
  have hY : 0 ≤ Y := sum_nonneg fun x _ => hy x
  rcases hY.eq_or_lt with h0 | hpos
  · have hy0 (x : α) : y x = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun t _ => hy t)).mp h0.symm x (mem_univ x)
    simp [← h0, hy0]
  · let P := fun x => y x / Y
    have hP₀ (x : α) : 0 ≤ P x := div_nonneg (hy x) hpos.le
    have hP : ∑ x, P x = 1 := by
      simp only [P, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hpos.ne'
    have hstep : Y * (∑ x, P x * autocorr Z (a x)) = ∑ x, y x * autocorr Z (a x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [← mul_assoc, mul_div_cancel₀ (y x) hpos.ne']
    have h := mul_le_mul_of_nonneg_left (autocorr_mixture_le hZ hP₀ hP a hw₀ hw) hpos.le
    rw [mul_left_comm, hstep, mul_add, ← mul_assoc Y _ (autocorr Z 0), mul_comm Y] at h
    exact h

/-- Positive increments and positive lengths give only positive shifts. -/
theorem walkMixture_eq_zero_of_nonpos (p : α → ℝ) (a : α → ℤ)
    (ha : ∀ x, 0 < a x) (hJ : ∀ l ∈ J, 0 < l) (w : ℕ → ℝ)
    {n : ℤ} (hn : n ≤ 0) : walkMixture p a J w n = 0 := by
  refine sum_eq_zero fun l hl => ?_
  have hpos := hJ l hl
  have hsum (f : Fin l → α) : 0 < ∑ j, a (f j) :=
    sum_pos (fun i _ => ha (f i)) ⟨⟨0, hpos⟩, mem_univ _⟩
  have hzero : walkLaw p a l n = 0 :=
    sum_eq_zero fun f _ => if_neg (hn.trans_lt (hsum f)).ne
  rw [hzero, mul_zero]

/-- Window estimate for any finite set of natural increments I. -/
theorem autocorr_window_le (hZ : HasFiniteSupport Z) (I : Finset ℕ) (y : ℕ → ℝ)
    (hy : ∀ x ∈ I, 0 ≤ y x)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (hw : ∑ l ∈ J, w l = 1) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    walkMoment J w * ∑ x ∈ I, y x * autocorr Z x ≤
      (walkMoment J w - 1) * Y * autocorr Z 0 + Y * ∑ᶠ n, Q n * autocorr Z n := by
  have H := autocorr_weighted_walk_le hZ (fun x : I => y x) (fun x => hy x x.property)
    (fun x => (x.val : ℤ)) hw₀ hw
  simpa only [sum_coe_sort I y, sum_coe_sort I (fun x => y x * autocorr Z x)] using H

end Average

end Peng
