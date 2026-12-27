import LihWang.WX02.Spine.Prefix
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.SimpRw

/-! §§44–45. Count partial injections through their permutation completions.
Keep the uniform permanent in both sides of the comparison. -/

noncomputable section
namespace LihWang.WX02
open Finset

variable {n m : ℕ}

def d (n : ℕ) : ℝ := (J n).permanent

theorem d_pos (n : ℕ) (hn : 0 < n) : 0 < d n := by
  unfold d Matrix.permanent
  refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
  refine Finset.prod_pos (fun i _ => ?_)
  change (0 : ℝ) < 1 / (n : ℝ)
  exact div_pos zero_lt_one (Nat.cast_pos.mpr hn)

def profile (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ := line A t / d n

theorem profile_one (A : Matrix (Fin n) (Fin n) ℝ) :
    profile A 1 = A.permanent / d n := by
  rw [profile, line_one]

def HalfChord (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
    line A t ≤ (1 - t) * d n + t * A.permanent

theorem of_profile_le {A : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    {t : ℝ} (h : profile A t ≤ 1 - t + t * profile A 1) :
    line A t ≤ (1 - t) * d n + t * A.permanent := by
  have hd := d_pos n hn
  rw [profile_one, profile, div_le_iff₀ hd] at h
  rwa [add_mul, mul_assoc t, div_mul_cancel₀ _ hd.ne'] at h

/-- This is dₙ choose(n,k) qₖ in (95), with uniform factors
on the complement. No double stochasticity is needed for the identity. -/
def mass (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset,
    if k = s.card then
      (∏ i ∈ s, A (σ i) i) * (∏ i ∈ univ \ s, J n (σ i) i)
    else 0

def wt (n : ℕ) (t : ℝ) (k : ℕ) : ℝ := t ^ k * (1 - t) ^ (n - k)

theorem line_masses (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    line A t = ∑ k ∈ range (n + 1), mass A k * wt n t k := by
  unfold line Matrix.permanent mass wt
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Finset.sum_comm]
  symm
  calc
    _ = ∏ i : Fin n, (t * A (σ i) i + (1 - t) * J n (σ i) i) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [Finset.prod_add (fun i => t * A (σ i) i)
        (fun i => (1 - t) * J n (σ i) i) univ]
      refine Finset.sum_congr rfl ?_
      intro s _
      have hs : s.card ≤ n := by
        simpa using Finset.card_le_card (Finset.subset_univ s)
      have hm : s.card ∈ range (n + 1) := mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem s.card hm]
      · rw [if_pos (show s.card = s.card from rfl)]
        simp only [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
          Fintype.card_fin]
        ring
      · intro k _ hne
        rw [if_neg hne, zero_mul]

theorem mass_zero (A : Matrix (Fin n) (Fin n) ℝ) : mass A 0 = d n := by
  have h := line_masses A 0
  rw [line_zero, Finset.sum_range_succ'] at h
  simpa [wt, pow_succ, d] using h.symm

theorem mass_top (A : Matrix (Fin n) (Fin n) ℝ) : mass A n = A.permanent := by
  have h := line_masses A 1
  rw [line_one, Finset.sum_range_succ] at h
  have hz : (∑ k ∈ range n, mass A k * wt n 1 k) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hne : n - k ≠ 0 := by omega
    rw [wt, sub_self, zero_pow hne, mul_zero, mul_zero]
  rw [hz, zero_add] at h
  simpa [wt] using h.symm

theorem line_uniform (n : ℕ) (t : ℝ) : line (J n) t = d n := by
  simp only [line, d, ← add_smul, sub_add_cancel, one_smul]

variable (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)

/-- Index i stands for size i+1. The endpoint mass is absent on range m. -/
def excess (i : ℕ) : ℝ := mass A (i + 1) - mass (J (m + 1)) (i + 1)

def reference (m i : ℕ) : ℝ := d (m + 1) * (m.choose i : ℝ)

theorem line_split (t : ℝ) :
    line A t = d (m + 1) * (1 - t) ^ (m + 1) +
      t * (∑ i ∈ range m, mass A (i + 1) * wt m t i) +
      A.permanent * t ^ (m + 1) := by
  rw [line_masses, Finset.sum_range_succ, Finset.sum_range_succ',
    mass_top, mass_zero]
  have hi (i : ℕ) : mass A (i + 1) * wt (m + 1) t (i + 1) =
      t * (mass A (i + 1) * wt m t i) := by
    unfold wt
    rw [show (m + 1) - (i + 1) = m - i by omega, pow_succ t i]
    <;> ring
  have he : wt (m + 1) t (m + 1) = t ^ (m + 1) := by simp [wt]
  have hz : wt (m + 1) t 0 = (1 - t) ^ (m + 1) := by simp [wt]
  rw [he, hz]
  simp_rw [hi]
  rw [← Finset.mul_sum]
  ring

theorem line_excess (t : ℝ) :
    line A t - d (m + 1) =
      t * (∑ i ∈ range m, excess A i * wt m t i) +
      (A.permanent - d (m + 1)) * t ^ (m + 1) := by
  have hj := line_split (J (m + 1)) t
  rw [line_uniform] at hj
  rw [line_split A]
  simp only [excess, sub_mul, Finset.sum_sub_distrib]
  unfold d at hj ⊢
  linarith only [hj]

theorem reference_total (m : ℕ) (t : ℝ) :
    (∑ i ∈ range m, reference m i * wt m t i) =
      d (m + 1) * (1 - t ^ m) := by
  have hb := add_pow t (1 - t) m
  rw [show t + (1 - t) = 1 by ring, one_pow, Finset.sum_range_succ,
    Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one] at hb
  calc
    _ = d (m + 1) * (∑ i ∈ range m, t ^ i * (1 - t) ^ (m - i) * (m.choose i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold reference wt
      ring
    _ = _ := congrArg (fun y : ℝ => d (m + 1) * y) (eq_sub_iff_add_eq.mpr hb.symm)

/-- The gap in (95) after clearing the denominator. This works also
at t=0 where a comparison of quotients is unnecessary. -/
theorem gap_identity_raw (t : ℝ) :
    (1 - t) * d (m + 1) + t * A.permanent - line A t =
      t * ((A.permanent - d (m + 1)) * (1 - t ^ m) -
        ∑ i ∈ range m, excess A i * wt m t i) := by
  have h := line_excess A t
  rw [pow_succ t m] at h
  linarith only [h]

theorem wt_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (m i : ℕ) :
    0 ≤ wt m t i :=
  mul_nonneg (pow_nonneg ht _) (pow_nonneg (by linarith : 0 ≤ 1 - t) _)

theorem wt_decreases {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2)
    (i : ℕ) (hi : i + 1 < m) : wt m t (i + 1) ≤ wt m t i := by
  have h := mul_le_mul_of_nonneg_left (show t ≤ 1 - t by linarith)
    (wt_nonneg ht hu (m - 1) i)
  unfold wt at h ⊢
  rw [show m - (i + 1) = m - 1 - i by omega,
    show m - i = m - 1 - i + 1 by omega, pow_succ t, pow_succ (1 - t)]
  linarith only [h]

theorem wt_mid {i : ℕ} (hi : i < m) :
    wt m (1 / 2) i = (1 / 2 : ℝ) ^ m := by
  rw [wt, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← pow_add, Nat.add_sub_of_le hi.le]

end LihWang.WX02
