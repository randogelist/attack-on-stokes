import HLChan.Composite194.main

/-!
One-sided comparison along finite directed paths. Path weights allow a mixture
of lengths. Coverage concerns ordered endpoints. Traffic counts every edge
occurrence, including repeated uses of the same edge on one path.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

variable {V E P : Type*}

def endpointMass [Fintype P] (w : P → ℝ) (len : P → ℕ) (visit : P → ℕ → V)
    (u v : V) : ℝ :=
  ∑ p : P, if visit p (len p) = v then (if visit p 0 = u then w p else 0) else 0

def edgeTraffic [Fintype P] (w : P → ℝ) (len : P → ℕ) (tag : P → ℕ → E)
    (e : E) : ℝ :=
  ∑ p : P, ∑ i ∈ Finset.range (len p), if tag p i = e then w p else 0

private theorem weighted_at [Fintype V] (x : V) (w : ℝ) (g : V → ℝ) :
    (∑ y : V, (if x = y then w else 0) * g y) = w * g x := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [if_pos rfl]
  · intro y _ h
    rw [if_neg (Ne.symm h), zero_mul]

theorem endpointMass_apply [Fintype V] [Fintype P]
    (w : P → ℝ) (len : P → ℕ) (visit : P → ℕ → V) (g : V → V → ℝ) :
    (∑ u : V, ∑ v : V, endpointMass w len visit u v * g u v) =
      ∑ p : P, w p * g (visit p 0) (visit p (len p)) := by
  unfold endpointMass
  simp only [Finset.sum_mul]
  calc
    _ = ∑ u : V, ∑ p : P, (if visit p 0 = u then w p else 0) * g u (visit p (len p)) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro p _
      exact weighted_at (visit p (len p)) (if visit p 0 = u then w p else 0) (g u)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro p _
      exact weighted_at (visit p 0) (w p) (fun u => g u (visit p (len p)))

theorem edgeTraffic_apply [Fintype E] [Fintype P]
    (w : P → ℝ) (len : P → ℕ) (tag : P → ℕ → E) (g : E → ℝ) :
    (∑ e : E, edgeTraffic w len tag e * g e) =
      ∑ p : P, w p * ∑ i ∈ Finset.range (len p), g (tag p i) := by
  unfold edgeTraffic
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact weighted_at (tag p i) (w p) g

/-- Telescoping and Cauchy control an increase using only positive increments. -/
theorem path_increase (g : ℕ → ℝ) (d : ℕ) :
    (max (g d - g 0) 0) ^ 2 ≤
      (d : ℝ) * ∑ i ∈ Finset.range d, (max (g (i + 1) - g i) 0) ^ 2 := by
  let a (i : ℕ) := max (g (i + 1) - g i) 0
  have h : max (g d - g 0) 0 ≤ ∑ i ∈ Finset.range d, a i := by
    refine max_le ?_ (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    calc
      _ = ∑ i ∈ Finset.range d, (g (i + 1) - g i) := (Finset.sum_range_sub g d).symm
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  refine (pow_le_pow_left₀ (le_max_right _ _) h 2).trans ?_
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d) (fun _ => (1 : ℝ)) a
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_range, a] using hc

private theorem split_increase (x y : ℝ) :
    (x - y) ^ 2 = (max (x - y) 0) ^ 2 + (max (y - x) 0) ^ 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

theorem ordered_increase [Fintype V] (f : V → ℝ) :
    (∑ u : V, ∑ v : V, (f v - f u) ^ 2) =
      2 * ∑ u : V, ∑ v : V, (max (f v - f u) 0) ^ 2 := by
  have h : (∑ u : V, ∑ v : V, (max (f u - f v) 0) ^ 2) =
      ∑ u : V, ∑ v : V, (max (f v - f u) 0) ^ 2 := Finset.sum_comm
  calc
    _ = ∑ u : V, ∑ v : V,
        ((max (f v - f u) 0) ^ 2 + (max (f u - f v) 0) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      exact Finset.sum_congr rfl (fun v _ => split_increase (f v) (f u))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [h, two_mul]

/-- Any weighted routing with the stated coverage and traffic suffices.
Neither reversible edges nor a lower bound for negative increments is needed. -/
theorem directed_comparison [Fintype V] [Fintype E] [Fintype P]
    (src dst : E → V) (w : P → ℝ) (len : P → ℕ)
    (visit : P → ℕ → V) (tag : P → ℕ → E) (L : ℕ) (c A : ℝ)
    (hw : ∀ p, 0 ≤ w p) (hlen : ∀ p, len p ≤ L)
    (hstep : ∀ p i, i < len p →
      src (tag p i) = visit p i ∧ dst (tag p i) = visit p (i + 1))
    (hcover : ∀ u v, c ≤ endpointMass w len visit u v)
    (hload : ∀ e, edgeTraffic w len tag e ≤ A)
    (f : V → ℝ) :
    c * (∑ u : V, ∑ v : V, (f v - f u) ^ 2) ≤
      2 * (L : ℝ) * A * ∑ e : E, (max (f (dst e) - f (src e)) 0) ^ 2 := by
  let g (u v : V) := (max (f v - f u) 0) ^ 2
  let a (e : E) := g (src e) (dst e)
  have hp (p : P) : g (visit p 0) (visit p (len p)) ≤
      (L : ℝ) * ∑ i ∈ Finset.range (len p), a (tag p i) := by
    have he : (∑ i ∈ Finset.range (len p), a (tag p i)) =
        ∑ i ∈ Finset.range (len p), g (visit p i) (visit p (i + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hs, hd⟩ := hstep p i (Finset.mem_range.mp hi)
      unfold a
      rw [hs, hd]
    rw [he]
    refine (path_increase (fun i => f (visit p i)) (len p)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen p)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb : c * (∑ u : V, ∑ v : V, g u v) ≤ (L : ℝ) * (A * ∑ e : E, a e) := by
    calc
      _ ≤ ∑ u : V, ∑ v : V, endpointMass w len visit u v * g u v := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro u _
        exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcover u v) (sq_nonneg _)
      _ = ∑ p : P, w p * g (visit p 0) (visit p (len p)) :=
        endpointMass_apply w len visit g
      _ ≤ (L : ℝ) * ∑ p : P, w p * ∑ i ∈ Finset.range (len p), a (tag p i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro p _
        exact (mul_le_mul_of_nonneg_left (hp p) (hw p)).trans_eq (by ring)
      _ = (L : ℝ) * ∑ e : E, edgeTraffic w len tag e * a e := by
        rw [edgeTraffic_apply]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hload e) (sq_nonneg _)
  rw [ordered_increase]
  change c * (2 * ∑ u : V, ∑ v : V, g u v) ≤ 2 * (L : ℝ) * A * ∑ e : E, a e
  linarith only [hb]

end MasterPackage.HardyLittlewood.PrimeRoot
