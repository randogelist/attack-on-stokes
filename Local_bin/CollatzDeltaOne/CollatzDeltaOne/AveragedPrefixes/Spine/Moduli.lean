import CollatzDeltaOne.AveragedPrefixes.Spine.Parity

/-! Remove powers of two from progression moduli at the level of finite counts.
The odd branch also changes the remaining odd modulus by a factor of three. -/
namespace CollatzDeltaOne.AveragedPrefixes
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem double_iff (x : ℕ) : reachesOne (2*x) ↔ reachesOne x := by
  rw [settled_next (2*x), step_even]

theorem ap_double (u r n : ℕ) : apCount (2*u) (2*r) n = apCount u r n := by
  unfold apCount
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mul_assoc, ← mul_add, double_iff]

theorem ap_odd_residue (u r n : ℕ) :
    apCount (2*u) (2*r+1) n = apCount (3*u) (3*r+2) n := by
  unfold apCount
  apply congrArg Finset.card
  ext i
  rw [mem_filter, mem_filter,
      show 2*u*i+(2*r+1) = 2*(u*i+r)+1 by ring, odd_iff,
      show 3*(u*i+r)+2 = 3*u*i+(3*r+2) by ring]

theorem ap_pow_two (k u r n : ℕ) :
    apCount (2^k*u) (2^k*r) n = apCount u r n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc 2 (2^k) u, mul_assoc 2 (2^k) r, ap_double, ih]

theorem ap_dyadic_odd (k n : ℕ) : apCount (2^(k+1)) (2^k) n = apCount 3 2 n := by
  have h := ap_pow_two k 2 1 n
  rw [mul_one, ← pow_succ] at h
  exact h.trans (ap_odd_residue 1 0 n)

theorem two_families {δ : ℝ} (hd : HasDensity δ) (k : ℕ) :
    Tendsto (fun n : ℕ => (apCount (2^(k+1)) (2^k) n : ℝ) / n) atTop (𝓝 δ) ∧
    Tendsto (fun n : ℕ => (apCount (2^k*3) (2^k*2) n : ℝ) / n) atTop (𝓝 δ) := by
  constructor
  · simp only [ap_dyadic_odd]
    exact ap32_limit hd
  · simp only [ap_pow_two]
    exact ap32_limit hd

/-- Only relative differences at odd moduli. No density parameter is assumed. -/
def OddBalance : Prop :=
  ∀ q r : ℕ, q % 2 = 1 → r < q →
    Tendsto (fun n : ℕ => (apCount q r n : ℝ) / n - (apCount 3 2 n : ℝ) / n)
      atTop (𝓝 0)

private theorem odd_part (u : ℕ) (hu : 0 < u) :
    ∃ k q : ℕ, q % 2 = 1 ∧ u = 2^k*q := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases h : u % 2 = 1
    · exact ⟨0, u, h, by simp⟩
    obtain ⟨k, q, hq, eq⟩ := ih (u/2) (by omega) (by omega)
    refine ⟨k+1, q, hq, ?_⟩
    rw [pow_succ', mul_assoc 2 (2^k) q, ← eq]
    omega

private theorem lift_odd {δ : ℝ} (hd : HasDensity δ) (h : OddBalance) (k : ℕ) :
    ∀ q r : ℕ, q % 2 = 1 → r < 2^k*q →
      Tendsto (fun n : ℕ => (apCount (2^k*q) r n : ℝ) / n) atTop (𝓝 δ) := by
  induction k with
  | zero =>
    intro q r hq hr
    simp only [pow_zero, one_mul] at hr ⊢
    have ht := (h q r hq hr).add (ap32_limit hd)
    simpa only [sub_add_cancel, zero_add] using ht
  | succ k ih =>
    intro q r hq hr
    rw [pow_succ', mul_assoc 2 (2^k) q] at hr ⊢
    by_cases he : r % 2 = 0
    · have eq : r = 2*(r/2) := by omega
      rw [eq]
      simp only [ap_double]
      exact ih q (r/2) hq (by omega)
    · have eq : r = 2*(r/2)+1 := by omega
      rw [eq]
      simp only [ap_odd_residue, show 3*(2^k*q) = 2^k*(3*q) by ring]
      apply ih (3*q) (3*(r/2)+2) (by omega)
      rw [show 2^k*(3*q) = 3*(2^k*q) by ring]
      omega

theorem all_iff_odd_balance {δ : ℝ} (hd : HasDensity δ) :
    AllProgressions δ ↔ OddBalance := by
  constructor
  · intro h q r _ hr
    simpa only [sub_self] using (h q r hr).sub (ap32_limit hd)
  · intro h u r hr
    obtain ⟨k, q, hq, eq⟩ := odd_part u (by omega)
    rw [eq] at hr ⊢
    exact lift_odd hd h k q r hq hr

end CollatzDeltaOne.AveragedPrefixes
