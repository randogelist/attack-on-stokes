import LihWang.WX02.Spine.Collisions
import LihWang.WX02.Spine.Empirical
import Mathlib.Data.Fintype.BigOperators

/-! Marginalization of independent columns by exchanging a fixed group
of coordinates with a fresh tuple. No enumeration of n-column samples. -/

noncomputable section
namespace LihWang.WX02.SixReplay
namespace Blocks
open Finset
variable {n k m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

private theorem projection (b : Fin m ↪ Fin 6) (F : (Fin m → Fin n) → ℝ) :
    (n : ℝ)^m * (∑ e : Fin 6 → Fin n, F (fun i => e (b i))) =
      (n : ℝ)^6 * ∑ g : Fin m → Fin n, F g := by
  classical
  let T := (Fin 6 → Fin n) × (Fin m → Fin n)
  let swap : T → T := fun p => (Function.extend b p.2 p.1, fun i => p.1 (b i))
  have hs : Function.Involutive swap := by
    rintro ⟨e,g⟩
    refine Prod.ext ?_ ?_
    · funext j
      change Function.extend b (fun i => e (b i)) (Function.extend b g e) j = e j
      by_cases hj : ∃ i, b i = j
      · obtain ⟨i,rfl⟩ := hj
        exact b.injective.extend_apply _ _ i
      · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    · funext i
      exact b.injective.extend_apply g e i
  let τ : Equiv.Perm T := ⟨swap,swap,hs,hs⟩
  have he : (∑ p : (Fin 6 → Fin n) × (Fin m → Fin n), F (fun i => p.1 (b i))) =
      ∑ p : (Fin 6 → Fin n) × (Fin m → Fin n), F p.2 :=
    Fintype.sum_equiv τ _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, ← mul_sum] at he
  exact he

theorem iid (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (p : Fin k → Fin m) (b : Fin m ↪ Fin 6)
    (f : (ℕ → ℝ) → ℝ)
    (he : ∀ (σ : Equiv.Perm (Fin 6)) (e : Fin 6 → Fin n),
      f (entries A R (σ,e)) =
        ∏ i : Fin k, X A (R (σ (idx i.val))) (e (b (p i)))) :
    freeSum A R p = (n : ℝ)^m * average A R 3 f := by
  classical
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let F (σ : Equiv.Perm (Fin 6)) (e : Fin m → Fin n) :=
    ∏ i : Fin k, X A (R (σ (idx i.val))) (e (p i))
  have hh : (n : ℝ)^m * (∑ s ∈ samples n 3, f (entries A R s)) =
      (n : ℝ)^6 * (∑ σ : Equiv.Perm (Fin 6), ∑ e : Fin m → Fin n, F σ e) := by
    rw [show samples n 3 = univ by simp [samples], Fintype.sum_prod_type, mul_sum, mul_sum]
    refine sum_congr rfl ?_
    intro σ _
    simp only [he]
    exact projection b (F σ)
  have hc : ((samples n 3).card : ℝ) = 720 * (n : ℝ)^6 := by
    rw [show samples n 3 = univ by simp [samples], card_univ]
    simp only [Labels, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    norm_num [Nat.factorial]
  have hfree : freeSum A R p =
      (d n / 720) * ∑ σ : Equiv.Perm (Fin 6), ∑ e : Fin m → Fin n, F σ e := by
    unfold freeSum symmTensor
    rw [← mul_sum, sum_comm] <;> rfl
  rw [hfree, average, hc, ← mul_div_assoc]
  apply (eq_div_iff (show (720 : ℝ) * (n : ℝ)^6 ≠ 0 by positivity)).mpr
  linarith only [congrArg (fun z : ℝ => d n * z) hh]

theorem free_relabel (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    {p q : Fin k → Fin m} (hk : k ≤ 6) (a b : Fin k → Fin k) (c d' : Fin m → Fin m)
    (ha : ∀ i, b (a i) = i) (hc : ∀ i, d' (c i) = i) (he : ∀ i, p i = c (q (a i))) :
    freeSum A R p = freeSum A R q := by
  let π := permOf a b ha
  let τ := permOf c d' hc
  unfold freeSum
  refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl (Fin n))) _ _ ?_
  intro e
  have he' : (fun i => e (p i)) = fun i => e (τ (q (π i))) := by
    funext i
    exact congrArg e (he i)
  rw [he']
  exact tensor_relabel A R hk π (fun i => e (τ (q i)))

theorem free_4 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p4 = (n : ℝ)^1 * (empirical A R).m4 := by
  refine iid hn A R p4 (pick (by decide)) (monomial [0,10,20,30]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_22 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p22 = (n : ℝ)^2 * (empirical A R).m22 := by
  refine iid hn A R p22 (pick (by decide)) (monomial [0,10,21,31]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_5 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p5 = (n : ℝ)^1 * (empirical A R).m5 := by
  refine iid hn A R p5 (pick (by decide)) (monomial [0,10,20,30,40]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_32 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p23 = (n : ℝ)^2 * (empirical A R).m32 := by
  have h : freeSum A R p23 = freeSum A R (![0,0,0,1,1] : Fin 5 → Fin 2) :=
    free_relabel A R (by decide) ![3,4,0,1,2] ![2,3,4,0,1] ![1,0] ![1,0]
      (by decide) (by decide) (by decide)
  rw [h]
  refine iid hn A R (![0,0,0,1,1] : Fin 5 → Fin 2) (pick (by decide)) (monomial [0,10,20,31,41]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_6 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p6 = (n : ℝ)^1 * (empirical A R).m6 := by
  refine iid hn A R p6 (pick (by decide)) (monomial [0,10,20,30,40,50]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_42 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p24 = (n : ℝ)^2 * (empirical A R).m42 := by
  have h : freeSum A R p24 = freeSum A R (![0,0,0,0,1,1] : Fin 6 → Fin 2) :=
    free_relabel A R (by decide) ![4,5,0,1,2,3] ![2,3,4,5,0,1] ![1,0] ![1,0]
      (by decide) (by decide) (by decide)
  rw [h]
  refine iid hn A R (![0,0,0,0,1,1] : Fin 6 → Fin 2) (pick (by decide)) (monomial [0,10,20,30,41,51]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_33 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p33 = (n : ℝ)^2 * (empirical A R).m33 := by
  refine iid hn A R p33 (pick (by decide)) (monomial [0,10,20,31,41,51]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl

theorem free_222 (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    freeSum A R p222 = (n : ℝ)^3 * (empirical A R).m222 := by
  refine iid hn A R p222 (pick (by decide)) (monomial [0,10,21,31,42,52]) ?_
  intro σ e
  simp only [monomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] <;> rfl


private theorem desc_step {i : ℕ} (hi : i ≤ n) :
    (n.descFactorial (i+1) : ℝ) = ((n : ℝ) - i) * (n.descFactorial i : ℝ) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hi]

set_option maxHeartbeats 600000 in
theorem lift_4 (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R) :
    (empirical A R).lift n 4 = factor n * coeff A 4 := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  have h := diagonal (by omega) hR (by decide : 4 ≤ 6)
  rw [distinct4 hA R, free_4 hn0 A R, free_22 hn0 A R,
    desc_step (show 3 ≤ n by omega),
    desc_step (show 2 ≤ n by omega),
    desc_step (show 1 ≤ n by omega),
    Nat.descFactorial_one] at h
  norm_num [Nat.factorial, Nat.descFactorial] at h
  simp only [Moments.lift, factor]
  refine mul_left_cancel₀ hn' ?_
  have he := congrArg (fun z : ℝ => z * ((n : ℝ)-4) * ((n : ℝ)-5)) h
  linarith only [he]

set_option maxHeartbeats 600000 in
theorem lift_5 (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R) :
    (empirical A R).lift n 5 = factor n * coeff A 5 := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  have h := diagonal (by omega) hR (by decide : 5 ≤ 6)
  rw [distinct5 hA R, free_5 hn0 A R, free_32 hn0 A R,
    desc_step (show 4 ≤ n by omega),
    desc_step (show 3 ≤ n by omega),
    desc_step (show 2 ≤ n by omega),
    desc_step (show 1 ≤ n by omega),
    Nat.descFactorial_one] at h
  norm_num [Nat.factorial, Nat.descFactorial] at h
  simp only [Moments.lift, factor]
  refine mul_left_cancel₀ hn' ?_
  have he := congrArg (fun z : ℝ => z * ((n : ℝ)-5)) h
  linarith only [he]

set_option maxHeartbeats 600000 in
theorem lift_6 (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R) :
    (empirical A R).lift n 6 = factor n * coeff A 6 := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  have h := diagonal (by omega) hR (by decide : 6 ≤ 6)
  rw [distinct6 hA R, free_6 hn0 A R, free_42 hn0 A R, free_33 hn0 A R, free_222 hn0 A R,
    desc_step (show 5 ≤ n by omega),
    desc_step (show 4 ≤ n by omega),
    desc_step (show 3 ≤ n by omega),
    desc_step (show 2 ≤ n by omega),
    desc_step (show 1 ≤ n by omega),
    Nat.descFactorial_one] at h
  norm_num [Nat.factorial, Nat.descFactorial] at h
  simp only [Moments.lift, factor]
  refine mul_left_cancel₀ hn' ?_
  linarith only [h]

end Blocks

/-- The order polynomial specializes to the actual matrix coefficients
in every degree needed by the six-active-row replay. -/
theorem empirical_cycle {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}
    (hn : 10 ≤ n) (hA : DS A) (hR : Frame A R) : CycleIdentity A (empirical A R) := by
  apply cycle_of_high hn hA hR
  intro k hk hu
  rcases (show k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl
  · exact Blocks.lift_4 hn hA hR
  · exact Blocks.lift_5 hn hA hR
  · exact Blocks.lift_6 hn hA hR

end LihWang.WX02.SixReplay
end
