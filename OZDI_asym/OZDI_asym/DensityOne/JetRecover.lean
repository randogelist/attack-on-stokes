import OZDI_asym.DensityOne.JetForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

/-!
# Coefficient recovery after one weighted derivative

For rates other than the selected rate the row system is upper triangular.
For the selected rate it reads the positive orders directly. The zeroth
order at this rate is the only coefficient requiring a value of the form.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem recover_rate_gap {k l : ℕ} (h : k ≠ l) :
    1 ≤ |rate k - rate l| := by
  unfold rate
  rcases lt_or_gt_of_ne h with hkl | hlk
  · have h' : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show k + 1 ≤ l from hkl)
    rw [abs_of_nonpos (show 2 * (k : ℝ) + 3 - (2 * (l : ℝ) + 3) ≤ 0 by linarith)]
    linarith
  · have h' : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show l + 1 ≤ k from hlk)
    rw [abs_of_nonneg (show 0 ≤ 2 * (k : ℝ) + 3 - (2 * (l : ℝ) + 3) by linarith)]
    linarith

private theorem recover_step {s : ℕ} {B E : ℝ}
    (hb : 2 + (s : ℝ) ≤ B) (he : 0 ≤ E) (n : ℕ) {u v : ℝ}
    (hu : |u + v| ≤ E) (hv : |v| ≤ (s : ℝ) * (E * B ^ n)) :
    |u| ≤ E * B ^ (n + 1) := by
  have hb1 : 1 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hpow : E ≤ E * B ^ n := le_mul_of_one_le_right he (one_le_pow₀ hb1)
  have hab : |u + v - v| ≤ |u + v| + |v| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (u + v) v
  rw [add_sub_cancel_right] at hab
  calc
    _ ≤ E * B ^ n + (s : ℝ) * (E * B ^ n) := hab.trans (add_le_add (hu.trans hpow) hv)
    _ = E * B ^ n * (1 + (s : ℝ)) := by ring
    _ ≤ E * B ^ n * B := mul_le_mul_of_nonneg_left (by linarith) (he.trans hpow)
    _ = _ := by rw [pow_succ, mul_assoc]

private theorem recover_other (S : Finset Index) (a : Index → ℝ) (j : Index)
    (htop : ∀ i ∈ S, i.2 ≤ j.2) {s : ℕ} (hdeg : j.2 < s) {B E : ℝ}
    (hb : 2 + (s : ℝ) ≤ B) (he : 0 ≤ E)
    (hrow : ∀ i ∈ S.erase j, |lowerRow S a j.1 i| ≤ E) (n : ℕ) :
    ∀ k m : ℕ, k ≠ j.1 → (k, m) ∈ S → s ≤ m + n → |a (k, m)| ≤ E * B ^ n := by
  induction n with
  | zero =>
    intro k m _ hi hn
    have hm : m ≤ j.2 := htop _ hi
    omega
  | succ n ih =>
    intro k m hk hi hn
    have hm : m ≤ j.2 := htop _ hi
    have hm' : (m : ℝ) + 1 ≤ (s : ℝ) := by
      exact_mod_cast (show m + 1 ≤ s by omega)
    have hb0 : 0 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) s]
    let v := if (k, m+1) ∈ S then ((m : ℝ) + 1) * a (k, m+1) else 0
    have hv : |v| ≤ (s : ℝ) * (E * B ^ n) := by
      unfold v
      by_cases hi' : (k, m+1) ∈ S
      · rw [if_pos hi', abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
        exact mul_le_mul hm' (ih k (m+1) hk hi' (by omega)) (abs_nonneg _) (Nat.cast_nonneg _)
      · rw [if_neg hi', abs_zero]
        positivity
    have hne : (k, m) ≠ j := fun h => hk (congrArg Prod.fst h)
    have hu : |(rate j.1 - rate k) * a (k, m) + v| ≤ E :=
      hrow (k, m) (Finset.mem_erase.mpr ⟨hne, hi⟩)
    have h := recover_step hb he n hu hv
    rw [abs_mul] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) (recover_rate_gap hk.symm)).trans h

private theorem recover_same (S : Finset Index) (a : Index → ℝ) (j : Index)
    (htop : ∀ i ∈ S, i.2 ≤ j.2) (hst : stair S) {E : ℝ}
    (hrow : ∀ i ∈ S.erase j, |lowerRow S a j.1 i| ≤ E) (m : ℕ)
    (hi : (j.1, m+1) ∈ S) : |a (j.1, m+1)| ≤ E := by
  have hm : m + 1 ≤ j.2 := htop _ hi
  have hne : (j.1, m) ≠ j := by
    intro h
    have h' : m = j.2 := congrArg Prod.snd h
    omega
  have h := hrow (j.1, m) (Finset.mem_erase.mpr ⟨hne, hst _ _ hi⟩)
  change |(rate j.1 - rate j.1) * a (j.1, m) +
    (if (j.1, m+1) ∈ S then ((m : ℝ) + 1) * a (j.1, m+1) else 0)| ≤ E at h
  rw [sub_self, zero_mul, zero_add, if_pos hi, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _)
    (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans h

theorem jet_recover (S : Finset Index) (a : Index → ℝ) (j : Index) (_hj : j ∈ S)
    (htop : ∀ i ∈ S, i.2 ≤ j.2) (hst : stair S) {s : ℕ} (hs : 8 ≤ s)
    (hcard : S.card ≤ s) (hdeg : j.2 < s) {B E x : ℝ}
    (hb : 2 + (s : ℝ) ≤ B) (he : 0 ≤ E) (hatom : ∀ i ∈ S, |atom i x| ≤ B)
    (hlow : 1 ≤ B * |atom (j.1, 0) x|) (hval : |jetForm S a x| ≤ E)
    (hrow : ∀ i ∈ S.erase j, |lowerRow S a j.1 i| ≤ E) :
    ∀ i ∈ S, |a i| ≤ E * B ^ (s + 5) := by
  have hs' : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hb1 : 1 ≤ B := by linarith
  have hb0 := zero_le_one.trans hb1
  let z : Index := (j.1, 0)
  have hrest : ∀ i ∈ S, i ≠ z → |a i| ≤ E * B ^ s := by
    rintro ⟨k, m⟩ hi hne
    by_cases hk : k = j.1
    · subst k
      cases m with
      | zero => exact False.elim (hne rfl)
      | succ m =>
        exact (recover_same S a j htop hst hrow m hi).trans
          (le_mul_of_one_le_right he (one_le_pow₀ hb1))
    · exact recover_other S a j htop hdeg hb he hrow s k m hk hi (by omega)
  intro i hi
  by_cases hiz : i = z
  · subst i
    let f (k : Index) := a k * atom k x
    have hv : |∑ k ∈ S.erase z, f k| ≤ (s : ℝ) * (E * B ^ (s + 1)) := by
      calc
        _ ≤ ∑ k ∈ S.erase z, |f k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ S.erase z, E * B ^ (s + 1) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
          unfold f
          rw [abs_mul, pow_succ, ← mul_assoc]
          exact mul_le_mul (hrest k hm hne) (hatom k hm) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_erase_le.trans hcard)) (by positivity)
    have hu : |f z + ∑ k ∈ S.erase z, f k| ≤ E := by
      rw [Finset.add_sum_erase S f hi]
      exact hval
    have hz := recover_step hb he (s + 1) hu hv
    calc
      _ ≤ |a z| * (B * |atom z x|) := le_mul_of_one_le_right (abs_nonneg _) hlow
      _ = |f z| * B := by unfold f; rw [abs_mul]; ring
      _ ≤ E * B ^ (s + 1 + 1) * B := mul_le_mul_of_nonneg_right hz hb0
      _ = E * B ^ (s + 1 + 1 + 1) := by rw [pow_succ B (s + 1 + 1), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) he
  · exact (hrest i hi hiz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) he)

end Secondgen.Admission.OZDIAsym.DensityOne

end
