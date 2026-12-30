import CollatzDeltaOne.Single.Prefix.Spine.Paths.Continuity

/-!
The two inverse branches have equal mean weight.  A stopped exponential
estimate controls every suffix at once, with no union bound over time.
-/
namespace CollatzDeltaOne.Single.Prefix.Spine.Paths

open CollatzAP Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The two numerators on denominator 12348 are 16807 and 7776. -/
theorem rate_eq_fraction : rate = (24583:ℝ)/24696 := by norm_num [rate]

theorem rate_bounds : 0 < rate ∧ rate < 1 := by
  rw [rate_eq_fraction]
  norm_num

namespace Survival

private theorem odd_period (t : ℕ) : (3 ^ t : ℕ) % 2 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

/- Both progressions 1,3,... and 2,4,... cover an odd period. -/
private theorem stride {m : ℕ} (hm : m % 2 = 1) (a : ℕ)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → f (n + m) = f n) :
    (∑ i ∈ range m, f (2*i+a)) = ∑ n ∈ Icc 1 m, f n := by
  refine sum_bij
    (fun i _ => if 2*i+a ≤ m then 2*i+a else 2*i+a-m) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    rw [mem_Icc]
    split <;> omega
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    split_ifs at h <;> omega
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    by_cases h : n % 2 = a % 2
    · refine ⟨(n-a)/2, mem_range.mpr (by omega), ?_⟩
      split <;> omega
    · refine ⟨(n+m-a)/2, mem_range.mpr (by omega), ?_⟩
      split <;> omega
  · intro i _
    split
    · rfl
    · rename_i h
      exact (congrArg f (show 2*i+a = 2*i+a-m+m by omega)).trans
        (hf _ (by omega))

private theorem even_sum {t : ℕ} (f : ℕ → ℝ) (hf : Per t f) :
    (∑ y ∈ Icc 1 (3^(t+1)), f (2*y)) =
      3 * ∑ y ∈ Icc 1 (3^t), f y := by
  have hr (m : ℕ) :
      (∑ y ∈ Icc 1 m, f (2*y)) = ∑ i ∈ range m, f (2*i+2) := by
    symm
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ h
      omega
    · intro y hy
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
      exact ⟨y-1, mem_range.mpr (by omega), by omega⟩
    · intro i _
      rw [show 2*i+2 = 2*(i+1) by omega]
  have hstep (i : ℕ) : f (2*(3^t+i)+2) = f (2*i+2) := by
    rw [show 2*(3^t+i)+2 = 2*i+2+3^t+3^t by omega,
      hf (2*i+2+3^t) (by positivity), hf (2*i+2) (by omega)]
  rw [hr, show (3^(t+1) : ℕ) = 3^t+(3^t+3^t) by rw [pow_succ]; omega,
    sum_range_add]
  have hshift (k : ℕ) :
      (∑ i ∈ range k, f (2*(3^t+i)+2)) = ∑ i ∈ range k, f (2*i+2) :=
    sum_congr rfl fun i _ => hstep i
  rw [hshift, sum_range_add, hshift, stride (odd_period t) 2 (by decide)
    (by decide) f hf]
  ring

private theorem odd_sum {t : ℕ} (g : ℕ → ℝ) (hg : Per t g) :
    (∑ y ∈ Icc 1 (3^(t+1)), if y%3 = 2 then 3 * g ((2*y-1)/3) else 0) =
      3 * ∑ y ∈ Icc 1 (3^t), g y := by
  rw [← sum_filter, ← stride (odd_period t) 1 (by decide) (by decide) g hg,
    mul_sum]
  symm
  refine sum_bij (fun i _ => 3*i+2) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    rw [mem_filter, mem_Icc, pow_succ]
    omega
  · intro i _ j _ h
    omega
  · intro y hy
    rw [mem_filter, mem_Icc, pow_succ] at hy
    exact ⟨y/3, mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [show (2*(3*i+2)-1)/3 = 2*i+1 by omega]

private def blend (f g : ℕ → ℝ) (y : ℕ) : ℝ :=
  (f (2*y) + if y%3 = 2 then 3 * g ((2*y-1)/3) else 0) / 2

private theorem blend_per {t : ℕ} {f g : ℕ → ℝ} (hf : Per t f) (hg : Per t g) :
    Per (t+1) (blend f g) := by
  intro y hy
  unfold blend
  rw [pow_succ, show 2*(y+3^t*3) = 2*y+6*3^t by omega,
    hf.mul_shift (2*y) 6 (by positivity)]
  by_cases h : y%3 = 2
  · have hm : (y+3^t*3)%3 = 2 := by omega
    rw [if_pos hm, if_pos h, show (2*y+6*3^t-1)/3 = (2*y-1)/3+2*3^t by omega,
      hg.mul_shift ((2*y-1)/3) 2 (by omega)]
  · rw [if_neg (show (y+3^t*3)%3 ≠ 2 by omega), if_neg h]

private theorem blend_scalar (x y p : ℝ) (hp : 0 < p) :
    (3*x+3*y)/2/(p*3) = (x/p+y/p)/2 := by
  field_simp <;> ring

private theorem blend_avg {t : ℕ} {f g : ℕ → ℝ} (hf : Per t f) (hg : Per t g) :
    avg (t+1) (blend f g) = (avg t f + avg t g)/2 := by
  unfold avg blend
  rw [← sum_div, sum_add_distrib, even_sum f hf, odd_sum g hg, pow_succ (3:ℝ)]
  exact blend_scalar _ _ _ (by positivity)

private theorem op_split (t : ℕ) (f g h : ℕ → ℝ)
    (hs : ∀ n, h n = if orbit t n % 2 = 0 then f n else g n) :
    op (t+1) h = blend (op t f) (op t g) := by
  have hc (z : ℕ) : op t h z = if z%2 = 0 then op t f z else op t g z := by
    by_cases hz : z%2 = 0
    · rw [if_pos hz]
      unfold op
      refine sum_congr rfl ?_
      intro n hn
      rw [hs, fiber_eq hn, if_pos hz]
    · rw [if_neg hz]
      unfold op
      refine sum_congr rfl ?_
      intro n hn
      rw [hs, fiber_eq hn, if_neg hz]
  funext y
  by_cases hy : y = 0
  · simp [hy, blend, op, fiber, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
  rw [Nat.add_comm t 1, op_add, op_one _ (Nat.pos_of_ne_zero hy)]
  unfold blend
  by_cases hh : y%3 = 2
  · have ho : (2*y-1)/3 % 2 ≠ 0 := by omega
    simp only [hc, if_pos hh, if_neg ho, if_pos (show 2*y%2 = 0 by omega)]
  · simp only [hc, if_neg hh, if_pos (show 2*y%2 = 0 by omega)]

private theorem constant_zero (f : ℕ → ℝ) (c : ℝ) (h : ∀ y, 0 < y → f y = c) :
    Per 0 f ∧ avg 0 f = c := by
  constructor
  · intro y hy
    rw [h (y+3^0) (by omega), h y hy]
  · simp [avg, h 1 (by decide)]

private theorem total (t : ℕ) :
    Per t (op t (fun _ => 1)) ∧ avg t (op t (fun _ => 1)) = 1 := by
  induction t with
  | zero =>
    apply constant_zero
    intro y hy
    rw [op_zero _ hy]
  | succ t ih =>
    rw [op_split t (fun _ => 1) (fun _ => 1) (fun _ => 1) (by intro n; simp)]
    refine ⟨blend_per ih.1 ih.1, ?_⟩
    rw [blend_avg ih.1 ih.1, ih.2]
    norm_num

/- The offset is a-b.  A step adds 5 for an odd departure and costs 3.
   Keeping the two counters natural avoids truncated differences. -/
private def hit (l t a b n : ℕ) : Prop :=
  ∃ j ≤ t, l ≤ j ∧ b + 3*j < a + 5 * Inverse.odds j (orbit (t-j) n)

private def mark (l t a b n : ℕ) : ℝ := if hit l t a b n then 1 else 0

private theorem hit_step (l t a b n : ℕ) (h : ¬(l=0 ∧ b<a)) :
    hit l (t+1) a b n ↔ hit (l-1) t (a+5*(orbit t n%2)) (b+3) n := by
  have hs (j : ℕ) (hj : j ≤ t) :
      Inverse.odds (j+1) (orbit (t+1-(j+1)) n) =
        Inverse.odds j (orbit (t-j) n) + orbit t n%2 := by
    rw [show t+1-(j+1) = t-j by omega, Inverse.odds, ← orbit_add,
      show j+(t-j) = t by omega]
  constructor
  · rintro ⟨j,hj,hl,hb⟩
    cases j with
    | zero =>
      simp [Inverse.odds] at hb
      omega
    | succ j =>
      rw [hs j (by omega)] at hb
      exact ⟨j, by omega, by omega, by omega⟩
  · rintro ⟨j,hj,hl,hb⟩
    refine ⟨j+1, by omega, by omega, ?_⟩
    rw [hs j hj]
    omega

private def budget (l a b : ℕ) : ℝ :=
  (7/6 : ℝ)^a * (6/7 : ℝ)^(b+1) * rate^l

private theorem early {a b : ℕ} (hab : b < a) : 1 ≤ budget 0 a b := by
  unfold budget
  rw [pow_zero, mul_one]
  calc
    (1:ℝ) = (7/6:ℝ)^(b+1) * (6/7:ℝ)^(b+1) := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7/6) (show b+1 ≤ a from hab))
      (by positivity)

/- Keep the three variable powers opaque in the scalar calculation. -/
private theorem branch_average (x y z : ℝ) :
    (x*(y*(6/7)^3)*z + (x*(7/6)^5)*(y*(6/7)^3)*z)/2 = x*y*(z*rate) := by
  rw [rate_eq_fraction]
  ring

private theorem budget_step (l a b : ℕ) :
    (budget (l-1) a (b+3) + budget (l-1) (a+5) (b+3))/2 ≤ budget l a b := by
  have hr : rate^(l-1+1) ≤ rate^l := by
    cases l with
    | zero => simpa using rate_bounds.2.le
    | succ l => simp
  calc
    _ = (7/6:ℝ)^a * (6/7:ℝ)^(b+1) * rate^(l-1+1) := by
      unfold budget
      rw [show b+3+1 = b+1+3 by omega, pow_add (6/7:ℝ) (b+1) 3,
        pow_add (7/6:ℝ) a 5, pow_succ rate]
      exact branch_average _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

private theorem control_aux (t l a b : ℕ) :
    Per t (op t (mark l t a b)) ∧ avg t (op t (mark l t a b)) ≤ budget l a b := by
  induction t generalizing l a b with
  | zero =>
    have hzero (y : ℕ) : hit l 0 a b y ↔ l=0 ∧ b<a := by
      constructor
      · rintro ⟨j,hj,hl,hb⟩
        have he : j = 0 := by omega
        subst j
        exact ⟨by omega, by simpa [Inverse.odds] using hb⟩
      · rintro ⟨hl,hb⟩
        exact ⟨0, le_rfl, hl.le, by simpa [Inverse.odds] using hb⟩
    have h := constant_zero (op 0 (mark l 0 a b)) (if l=0 ∧ b<a then 1 else 0) (by
      intro y hy
      rw [op_zero _ hy]
      unfold mark
      by_cases hp : l = 0 ∧ b < a
      · rw [if_pos ((hzero y).mpr hp), if_pos hp]
      · rw [if_neg (mt (hzero y).mp hp), if_neg hp])
    refine ⟨h.1, h.2.trans_le ?_⟩
    split
    · rename_i he
      rw [he.1]
      exact early he.2
    · unfold budget
      exact mul_nonneg (by positivity) (pow_nonneg rate_bounds.1.le _)
  | succ t ih =>
    by_cases he : l=0 ∧ b<a
    · have hmark : mark l (t+1) a b = (fun _ => 1) := by
        funext n
        unfold mark
        exact if_pos ⟨0, Nat.zero_le _, he.1.le, by simpa [Inverse.odds] using he.2⟩
      rw [hmark, he.1]
      exact ⟨(total _).1, (total _).2.trans_le (early he.2)⟩
    have hs (n : ℕ) : mark l (t+1) a b n =
        if orbit t n%2 = 0 then mark (l-1) t a (b+3) n
        else mark (l-1) t (a+5) (b+3) n := by
      unfold mark
      by_cases hp : orbit t n%2 = 0
      · rw [if_pos hp]
        simp only [hit_step l t a b n he, hp, mul_zero, add_zero]
      · have ho : orbit t n%2 = 1 := by omega
        rw [if_neg hp]
        simp only [hit_step l t a b n he, ho, mul_one]
    obtain ⟨h₀,p₀⟩ := ih (l-1) a (b+3)
    obtain ⟨h₁,p₁⟩ := ih (l-1) (a+5) (b+3)
    rw [op_split t (mark (l-1) t a (b+3)) (mark (l-1) t (a+5) (b+3))
      (mark l (t+1) a b) hs]
    refine ⟨blend_per h₀ h₁, ?_⟩
    rw [blend_avg h₀ h₁]
    exact (div_le_div_of_nonneg_right (add_le_add p₀ p₁)
      (by norm_num : (0:ℝ) ≤ 2)).trans (budget_step l a b)

private theorem loss_eq (l t : ℕ) : loss l t = op t (mark l t 0 0) := by
  unfold loss
  apply congrArg (op t)
  funext n
  have equiv : Bad l t n ↔ hit l t 0 0 n := by
    simp only [Bad, hit, zero_add]
  by_cases hb : Bad l t n
  · have hh := equiv.mp hb
    simp only [mark, if_pos hb, if_pos hh]
  · have hh : ¬hit l t 0 0 n := mt equiv.mpr hb
    simp only [mark, if_neg hb, if_neg hh]

private theorem complement (t : ℕ) :
    avg t (K t (fun _ => 1)) + avg t (loss 0 t) = 1 := by
  have h (y : ℕ) : K t (fun _ => 1) y + loss 0 t y = op t (fun _ => 1) y :=
    D_loss t y
  unfold avg
  rw [← add_div, ← sum_add_distrib]
  calc
    _ = avg t (op t (fun _ => 1)) := by
      unfold avg
      rw [sum_congr rfl (fun y (_ : y ∈ Icc 1 (3^t : ℕ)) => h y)]
    _ = 1 := (total t).2

end Survival

theorem per_loss (l t : ℕ) : Per t (loss l t) := by
  rw [Survival.loss_eq]
  exact (Survival.control_aux t l 0 0).1

theorem mean_loss_sharp (l t : ℕ) :
    avg t (loss l t) ≤ (6/7:ℝ) * rate^l := by
  rw [Survival.loss_eq]
  simpa only [Survival.budget, pow_zero, zero_add, pow_one, one_mul] using
    (Survival.control_aux t l 0 0).2

theorem mean_loss {l t : ℕ} (h : l ≤ t) : avg t (loss l t) ≤ rate^l := by
  clear h
  refine (mean_loss_sharp l t).trans ?_
  exact mul_le_of_le_one_left (pow_nonneg rate_bounds.1.le l) (by norm_num)

theorem mean_good (t : ℕ) : (1:ℝ)/7 ≤ avg t (K t (fun _ => 1)) := by
  have hb := mean_loss_sharp 0 t
  rw [pow_zero, mul_one] at hb
  linarith only [Survival.complement t, hb]

end
end CollatzDeltaOne.Single.Prefix.Spine.Paths
