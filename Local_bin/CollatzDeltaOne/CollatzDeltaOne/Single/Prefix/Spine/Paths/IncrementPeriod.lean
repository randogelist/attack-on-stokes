import CollatzDeltaOne.Single.Prefix.Spine.Paths.Core
import CollatzPrefixCount.Spine.Histogram

/-!
Use the positive representatives 1,...,3 * 2^t of the parity and starting
residue period. Their endpoints lie in the first positive stride. Hence a
match of endpoint tags, including tag zero, specifies precisely one lift to
each positive endpoint. No truncation or boundary estimate is required.
-/

namespace CollatzDeltaOne.Single.Prefix.Spine.Paths.IncrementProof
open Finset CollatzAP
open ConditionalClosure.Reciprocal20
open ConditionalClosure.Reciprocal20.Periods
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def signal (n : ℕ) : ℝ := (if n % 3 = 2 then 3 else 0) - 1

def kernel (y : ℕ) (u : ℕ × ℕ) : ℝ :=
  if y % stride u.1 = u.2 then (3 : ℝ)^u.1 else 0

private theorem odds_eq (t n : ℕ) : Inverse.odds t n = recordOdds t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Inverse.odds_cut t 1 n, recordOdds, ih]
    change recordOdds t (H n) + (0 + n % 2) =
      recordOdds t (H n) + (if n % 2 = 0 then 0 else 1)
    split_ifs <;> omega

private theorem orbit_bound (t B n : ℕ) (hn : n ≤ B * 2^t) :
    orbit t n ≤ B * 3^recordOdds t n := by
  induction t generalizing B n with
  | zero => simpa only [orbit_zero, recordOdds, pow_zero, mul_one] using hn
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hn
    rw [orbit_succ_first, recordOdds]
    by_cases he : n % 2 = 0
    · rw [if_pos he, Nat.add_zero]
      apply ih B (H n)
      rw [H, if_pos he]
      omega
    · have h : H n ≤ (3 * B) * 2^t := by
        rw [H, if_neg he, Nat.mul_assoc]
        omega
      rw [if_neg he, pow_succ]
      exact (ih (3 * B) (H n) h).trans (le_of_eq (by ring))

private theorem lift_exists {v s y : ℕ} (hv : 0 < v) (hs : v ≤ s)
    (hy : 0 < y) (he : y % s = v % s) : ∃ k : ℕ, y = v + s * k := by
  have ha := Nat.mod_add_div y s
  rw [he] at ha
  rcases lt_or_eq_of_le hs with hl | heq
  · rw [Nat.mod_eq_of_lt hl] at ha
    exact ⟨y / s, ha.symm⟩
  · subst s
    rw [Nat.mod_self, zero_add] at ha
    cases hk : y / v with
    | zero => rw [hk, Nat.mul_zero] at ha; omega
    | succ k =>
      rw [hk, Nat.mul_succ] at ha
      exact ⟨k, by omega⟩

private def indexOfStart (t n : ℕ) := (n - 1) % period t

private theorem index_lt (t n : ℕ) : indexOfStart t n < period t :=
  Nat.mod_lt _ (by unfold period; positivity)

private theorem decompose (t n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n = indexOfStart t n + 1 + period t * k := by
  refine ⟨(n - 1) / period t, ?_⟩
  unfold indexOfStart
  have ha := Nat.mod_add_div (n - 1) (period t)
  omega

private theorem lifted_index {t i : ℕ} (hi : i < period t) (k : ℕ) :
    indexOfStart t (i + 1 + period t * k) = i := by
  unfold indexOfStart
  rw [show i + 1 + period t * k - 1 = i + period t * k by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private theorem lifted_data (t n k : ℕ) :
    recordOdds t (n + period t * k) = recordOdds t n ∧
    signal (n + period t * k) = signal n := by
  constructor
  · rw [show period t * k = 2^t * (3*k) by unfold period; ring]
    exact (record_lift t n (3*k)).1
  · unfold signal
    rw [period, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem reindex (t y : ℕ) (hy : 0 < y) :
    (∑ n ∈ fiber t y, (3 : ℝ)^recordOdds t n * signal n) =
      ∑ i ∈ range (period t), kernel y (entry t i) * signal (i+1) := by
  unfold kernel
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij (fun n _ => indexOfStart t n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn',he⟩ := mem_fiber.mp hn
    obtain ⟨k,hk⟩ := decompose t n hn'
    rw [hk, orbit_period] at he
    refine mem_filter.mpr ⟨mem_range.mpr (index_lt _ _), ?_⟩
    change y % stride (recordOdds t (indexOfStart t n + 1)) =
      orbit t (indexOfStart t n + 1) % stride (recordOdds t (indexOfStart t n + 1))
    rw [← he, Nat.add_mul_mod_self_left]
  · intro n hn m hm he
    obtain ⟨hn',en⟩ := mem_fiber.mp hn
    obtain ⟨hm',em⟩ := mem_fiber.mp hm
    obtain ⟨k,hk⟩ := decompose t n hn'
    obtain ⟨l,hl⟩ := decompose t m hm'
    rw [hk, he, orbit_period] at en
    rw [hl, orbit_period] at em
    have hp : 0 < stride (recordOdds t (indexOfStart t m + 1)) := by
      unfold stride; positivity
    have hkl : k = l :=
      Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel (en.trans em.symm))
    exact hk.trans (by rw [he, hkl]; exact hl.symm)
  · intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    have hi'' := mem_range.mp hi'
    have hb : orbit t (i+1) ≤ stride (recordOdds t (i+1)) :=
      orbit_bound t 3 (i+1) (Nat.succ_le_of_lt hi'')
    have hp := CollatzDensity.orbit_positive t (i+1) (by omega)
    obtain ⟨k,hk⟩ := lift_exists hp hb hy he
    refine ⟨i+1+period t*k, mem_fiber.mpr ⟨by omega, ?_⟩, lifted_index hi'' k⟩
    rw [orbit_period]
    exact hk.symm
  · intro n hn
    obtain ⟨k,hk⟩ := decompose t n (mem_fiber.mp hn).1
    change (3 : ℝ)^recordOdds t n * signal n =
      3^recordOdds t (indexOfStart t n + 1) * signal (indexOfStart t n + 1)
    obtain ⟨ho,hs⟩ := lifted_data t (indexOfStart t n + 1) k
    rw [← hk] at ho hs
    rw [ho,hs]

private theorem jump_scalar (p a x : ℝ) (hp : 0 < p) :
    p*2 * (a/p * ((x+1)/2) - a/p * 1) = a*(x-1) := by
  field_simp <;> ring

theorem period_sum (t y : ℕ) (hy : 0 < y) :
    (2 : ℝ)^(t+1) * (W (t+1) y - W t y) =
      ∑ i ∈ range (period t), kernel y (entry t i) * signal (i+1) := by
  have hw : W (t+1) y = op t (W 1) y := by
    unfold W
    rw [op_add]
  rw [hw, ← reindex t y hy]
  change (2 : ℝ)^(t+1) * ((∑ n ∈ fiber t y, Inverse.factor t n * W 1 n) -
    ∑ n ∈ fiber t y, Inverse.factor t n * 1) = _
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  rw [W_one (mem_fiber.mp hn).1, Inverse.factor, odds_eq, signal, pow_succ]
  exact jump_scalar _ _ _ (by positivity)

end
end CollatzDeltaOne.Single.Prefix.Spine.Paths.IncrementProof
