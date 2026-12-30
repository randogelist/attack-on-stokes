import CollatzDeltaOne.Positive.Spine.Orbit

/-!
Section 4 of the windows argument, from the analytic estimates to a
single lower bound valid at every later depth and every representative.

The input arrays e and b may be extended by zero before T.  We only use
their finite partial sum bounds.  From time 2*T+1 on, the same function
of the initial residue majorizes every square root.  Reserving the
unspent e budget for that function avoids an infinite sum over times.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def persistenceResidue (h y : ℕ) : Fin (3^h) :=
  ⟨y % 3^h, Nat.mod_lt _ (by positivity)⟩

def persistenceDepth (t : ℕ) : ℕ := t - 153*t/1000

structure PersistenceData (h : ℕ) where
  V : ℕ → ℕ → ℝ
  A : ℕ → ℕ → ℝ
  initial : Fin (3^h) → ℝ
  early : ℕ → Fin (3^h) → ℝ
  e : ℕ → ℝ
  b : ℕ → ℝ

variable {T h : ℕ}

/-- Analytic inputs.  The bounds on sums over classes are unnormalized. -/
structure PersistenceBounds (T : ℕ) (D : PersistenceData h) : Prop where
  initial_eq : ∀ y : ℕ, 0 < y → D.V T y = D.initial (persistenceResidue h y)
  early_eq : ∀ v ≤ T, ∀ y : ℕ, 0 < y → D.A v y = D.early v (persistenceResidue h y)
  initial_nn : ∀ a, 0 ≤ D.initial a
  initial_cap : ∀ a, D.initial a ≤ 10^6
  initial_lower : 44/100 * (3 : ℝ)^h < ∑ a, D.initial a
  initial_upper : (∑ a, D.initial a) ≤ (3 : ℝ)^h
  early_nn : ∀ v ≤ T, ∀ a, 0 ≤ D.early v a
  early_upper : ∀ v ≤ T, (∑ a, D.early v a) ≤ (3 : ℝ)^h
  tested : ∀ t ≥ T, ∀ y : ℕ, 0 < y → D.A t y ≤ D.V t y
  full : ∀ t ≥ T, ∀ y : ℕ, 0 < y →
    D.V t y ≤ mass (univ : Finset (Word t)) y
  change : ∀ t ≥ T, ∀ y : ℕ, 0 < y →
    |D.V (t+1) y - D.V t y| ≤ D.e t * Real.sqrt (D.A (persistenceDepth t) y) + D.b t
  e_nn : ∀ t, 0 ≤ D.e t
  b_nn : ∀ t, 0 ≤ D.b t
  e_sum : ∀ q, (∑ t ∈ range q, D.e t) ≤ 349/1000
  b_sum : ∀ q, (∑ t ∈ range q, D.b t) ≤ 1/1000

def PersistenceInputs (T h : ℕ) : Prop :=
  ∃ D : PersistenceData h, PersistenceBounds T D

namespace PersistenceData

variable (D : PersistenceData h)

/-- The tangent at one majorizes the square root on nonnegative inputs. -/
private theorem tangent {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ (x+1)/2 := by
  nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]

def late (a : Fin (3^h)) : ℝ := (2 * D.initial a + 1)/2

def proxy (T t : ℕ) (a : Fin (3^h)) : ℝ :=
  if persistenceDepth t ≤ T then (D.early (persistenceDepth t) a + 1)/2
  else D.late a

def spent (q : ℕ) : ℝ := ∑ t ∈ range q, D.e t

def weighted (T q : ℕ) (a : Fin (3^h)) : ℝ :=
  ∑ t ∈ range q, D.e t * D.proxy T t a

def cost (T q : ℕ) (a : Fin (3^h)) : ℝ :=
  D.weighted T q a + ∑ t ∈ range q, D.b t

def reserve (T : ℕ) (a : Fin (3^h)) : ℝ :=
  D.weighted T (2*T+1) a + (349/1000 - D.spent (2*T+1)) * D.late a + 1/1000

private theorem late_nn (H : PersistenceBounds T D) (a : Fin (3^h)) :
    0 ≤ D.late a := by
  unfold late
  linarith only [H.initial_nn a]

private theorem proxy_nn (H : PersistenceBounds T D) (t : ℕ) (a : Fin (3^h)) :
    0 ≤ D.proxy T t a := by
  unfold proxy
  split
  · next ht => linarith only [H.early_nn _ ht a]
  · exact D.late_nn H a

theorem cost_nn (H : PersistenceBounds T D) (q : ℕ) (a : Fin (3^h)) :
    0 ≤ D.cost T q a := by
  unfold cost weighted
  exact add_nonneg
    (sum_nonneg fun t _ => mul_nonneg (H.e_nn t) (D.proxy_nn H t a))
    (sum_nonneg fun t _ => H.b_nn t)

private theorem tail_identity (T q : ℕ) (hq : 2*T+1 ≤ q) (a : Fin (3^h)) :
    D.weighted T q a = D.weighted T (2*T+1) a +
      (D.spent q - D.spent (2*T+1)) * D.late a := by
  induction q, hq using Nat.le_induction with
  | base => ring
  | succ q hq ih =>
    have he : D.proxy T q a = D.late a := by
      have hn : ¬ persistenceDepth q ≤ T := by unfold persistenceDepth; omega
      rw [proxy, if_neg hn]
    have hw : D.weighted T (q+1) a = D.weighted T q a + D.e q * D.proxy T q a :=
      sum_range_succ _ _
    have hs : D.spent (q+1) = D.spent q + D.e q := sum_range_succ _ _
    rw [hw, hs, ih, he]
    ring

theorem cost_le (H : PersistenceBounds T D) (q : ℕ) (a : Fin (3^h)) :
    D.cost T q a ≤ D.reserve T a := by
  unfold cost reserve
  refine add_le_add ?_ (H.b_sum q)
  by_cases hq : 2*T+1 ≤ q
  · rw [D.tail_identity T q hq a]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub (show D.spent q ≤ 349/1000 from H.e_sum q) le_rfl) (D.late_nn H a))
  · have hm : D.weighted T q a ≤ D.weighted T (2*T+1) a :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega : q ≤ 2*T+1))
        (fun t _ _ => mul_nonneg (H.e_nn t) (D.proxy_nn H t a))
    exact hm.trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (H.e_sum _)) (D.late_nn H a)))

private theorem sum_const_classes (h : ℕ) (c : ℝ) :
    (∑ _a : Fin (3^h), c) = (3:ℝ)^h * c := by
  simp [nsmul_eq_mul]

private theorem late_sum :
    (∑ a, D.late a) ≤ (∑ a, D.initial a) + 56/100 * (3:ℝ)^h := by
  unfold late
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const_classes]
  linarith only [show (0:ℝ) ≤ 3^h by positivity]

private theorem proxy_sum (H : PersistenceBounds T D) (t : ℕ) :
    (∑ a, D.proxy T t a) ≤ (∑ a, D.initial a) + 56/100 * (3:ℝ)^h := by
  by_cases ht : persistenceDepth t ≤ T
  · simp only [proxy, if_pos ht]
    rw [← sum_div, sum_add_distrib, sum_const_classes]
    linarith only [H.early_upper _ ht, H.initial_lower]
  · simp only [proxy, if_neg ht]
    exact D.late_sum

theorem reserve_sum (H : PersistenceBounds T D) :
    (∑ a, D.reserve T a) ≤
      349/1000 * ((∑ a, D.initial a) + 56/100 * (3:ℝ)^h) + 1/1000 * (3:ℝ)^h := by
  let L : ℝ := (∑ a, D.initial a) + 56/100 * (3:ℝ)^h
  let J := 2*T+1
  have hw : (∑ a, D.weighted T J a) ≤ D.spent J * L := by
    unfold weighted spent
    rw [sum_comm, sum_mul]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (D.proxy_sum H t) (H.e_nn t)
  have hr : 0 ≤ 349/1000 - D.spent J := sub_nonneg.mpr (H.e_sum J)
  have hl : (∑ a, D.late a) ≤ L := D.late_sum
  unfold reserve
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const_classes]
  calc
    _ ≤ D.spent J * L + (349/1000 - D.spent J) * L + (3:ℝ)^h * (1/1000) :=
      add_le_add (add_le_add hw (mul_le_mul_of_nonneg_left hl hr)) le_rfl
    _ = _ := by unfold L; ring

theorem propagate (H : PersistenceBounds T D) {y : ℕ} (hy : 0 < y)
    (a : Fin (3^h)) (ha : persistenceResidue h y = a)
    (hs : D.reserve T a ≤ D.initial a) (q : ℕ) (hq : T ≤ q) :
    |D.V q y - D.initial a| ≤ D.cost T q a := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases he : q = T
    · rw [he, H.initial_eq y hy, ha, sub_self, abs_zero]
      exact D.cost_nn H _ _
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, q = t + 1 := ⟨q-1, by omega⟩
    have ht : T ≤ t := by omega
    have hp : Real.sqrt (D.A (persistenceDepth t) y) ≤ D.proxy T t a := by
      unfold proxy
      split
      · next hm =>
          rw [H.early_eq _ hm y hy, ha]
          exact tangent (H.early_nn _ hm a)
      · next hm =>
          have hm' : T ≤ persistenceDepth t := by omega
          have hb := ih (persistenceDepth t) (by unfold persistenceDepth; omega) hm'
          have hv := (le_abs_self _).trans ((hb.trans (D.cost_le H _ a)).trans hs)
          have hu : D.A (persistenceDepth t) y ≤ 2 * D.initial a := by
            linarith only [hv, H.tested _ hm' y hy]
          exact (Real.sqrt_le_sqrt hu).trans
            (tangent (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (H.initial_nn a)))
    have hstep := (H.change t ht y hy).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp (H.e_nn t)) le_rfl)
    calc
      _ = |(D.V (t+1) y - D.V t y) + (D.V t y - D.initial a)| := by
        rw [sub_add_sub_cancel]
      _ ≤ |D.V (t+1) y - D.V t y| + |D.V t y - D.initial a| := abs_add_le _ _
      _ ≤ (D.e t * D.proxy T t a + D.b t) + D.cost T t a :=
        add_le_add hstep (ih t (Nat.lt_succ_self t) ht)
      _ = D.cost T (t+1) a := by
        unfold cost weighted
        rw [sum_range_succ, sum_range_succ]
        ring

end PersistenceData

/-- One profile for all future depths, including a second moment bound. -/
theorem persistence (H : PersistenceInputs T h) :
    ∃ P : Fin (3^h) → ℝ, (∀ a, 0 ≤ P a) ∧
      (∀ t ≥ T, ∀ y : ℕ, 0 < y →
        P ⟨y % 3^h, Nat.mod_lt _ (by positivity)⟩ ≤ mass (univ : Finset (Word t)) y) ∧
      1/16 < (∑ a, P a) / (3:ℝ)^h ∧
      (∑ a, P a ^ 2) ≤ 10^6 * (3:ℝ)^h := by
  obtain ⟨D,H⟩ := H
  let P := fun a => max (D.initial a - D.reserve T a) 0
  have hn (a) : 0 ≤ P a := le_max_right _ _
  have hu (a) : P a ≤ D.initial a :=
    max_le (sub_le_self _ ((D.cost_nn H T a).trans (D.cost_le H T a))) (H.initial_nn a)
  refine ⟨P,hn,?_,?_,?_⟩
  · intro t ht y hy
    let a := persistenceResidue h y
    change P a ≤ _
    by_cases hs : D.reserve T a ≤ D.initial a
    · have hp := (D.propagate H hy a rfl hs t ht).trans (D.cost_le H t a)
      have hb := (abs_le.mp hp).1
      have he : P a = D.initial a - D.reserve T a := max_eq_left (sub_nonneg.mpr hs)
      rw [he]
      exact le_trans (by linarith only [hb] : D.initial a - D.reserve T a ≤ D.V t y)
        (H.full t ht y hy)
    · have he : P a = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hs))
      rw [he]
      unfold mass
      refine sum_nonneg fun w _ => ?_
      split <;> positivity
  · have hp : (∑ a, (D.initial a - D.reserve T a)) ≤ ∑ a, P a :=
      sum_le_sum fun _ _ => le_max_left _ _
    rw [sum_sub_distrib] at hp
    apply (lt_div_iff₀ (by positivity : (0:ℝ) < 3^h)).mpr
    linarith only [hp, D.reserve_sum H, H.initial_lower, show (0:ℝ) < 3^h by positivity]
  · calc
      _ ≤ ∑ a, (10:ℝ)^6 * D.initial a := by
        refine sum_le_sum fun a _ => ?_
        rw [sq]
        exact mul_le_mul ((hu a).trans (H.initial_cap a)) (hu a) (hn a) (by norm_num)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left H.initial_upper (by norm_num)

end CollatzDeltaOne.Positive.Windows
end
