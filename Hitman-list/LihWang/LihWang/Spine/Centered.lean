import LihWang.Spine.Energy
import LihWang.Spine.Scaling
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Two independent contractions of the row and column labels. Centering
is used only on the axis currently being contracted. The other axis may
already contain arbitrary identifications of its labels. -/

namespace LihWang
open Finset Function

private theorem sum_update_prod {ι α : Type} [Fintype ι] [DecidableEq ι]
    (I : Finset α) (H : ι → α → ℝ) (i : ι) (x : ι → α)
    (hz : ∑ b ∈ I, H i b = 0) :
    (∑ b ∈ I, ∏ a : ι, H a (update x i b a)) = 0 := by
  calc
    _ = ∑ b ∈ I, H i b * ∏ a ∈ univ.erase i, H a (x a) := by
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_prod_erase univ (fun a => H a (update x i b a)) (mem_univ i), update_self]
      refine congrArg (fun t => H i b * t) (prod_congr rfl ?_)
      intro a ha
      rw [update_of_ne (mem_erase.mp ha).1]
    _ = 0 := by rw [← sum_mul, hz, zero_mul]

private theorem centered_labels {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] (d : α) (I : Finset α) (U : α → α → ℝ)
    {r z : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z) (hc : (I.card : ℝ) ≤ r)
    (hu : ∀ i j, |U i j| ≤ 1) (hm : ∀ i, ∑ j, |U i j| ≤ z)
    (hrow : ∀ i, ∑ j, U i j = 0) (hcol : ∀ j, ∑ i ∈ I, U i j = 0) :
    |∑ x ∈ labels d I (univ : Finset ι),
      ∑ y ∈ labels d univ (univ : Finset ι), ∏ a, U (x a) (y a)| ≤
        derangementWeight r (Fintype.card ι) *
          (derangementWeight z (Fintype.card ι) * ((∑ i, ∑ j, U i j ^ 2) / (r * z))) := by
  let E := (∑ i, ∑ j, U i j ^ 2) / (r * z)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hE : 0 ≤ E := div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hr0 hz0)
  let F (x : ι → α) := ∑ y ∈ labels d univ (univ : Finset ι), ∏ a, U (x a) (y a)
  refine labelSum_bound d I F hr
    (mul_nonneg (derangementWeight_nonneg hz0 _) hE) ?_ ?_
  · intro i x
    unfold F
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    exact sum_update_prod I (fun a b => U b (y a)) i x (hcol (y i))
  intro R p hp
  let G (y : ι → α) := ∑ x ∈ labels d I R, ∏ a, U (x (p a)) (y a)
  unfold F
  rw [sum_comm, mul_left_comm (r ^ R.card)]
  refine labelSum_bound d univ G hz (mul_nonneg (pow_nonneg hr0 R.card) hE) ?_ ?_
  · intro i y
    unfold G
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    exact sum_update_prod univ (fun a b => U (x (p a)) b) i y (hrow (x (p i)))
  intro S q hq
  unfold G
  rw [sum_comm, mul_left_comm (z ^ S.card)]
  exact energy_bound d I U hr hz hc hu hm hp hq

/-- The ordered distinct-label estimate for arbitrary normalized centered
matrices. No sign hypothesis on the individual entries is needed. -/
theorem centered_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : CenteredBound n k := by
  intro I U r z hr hz hc hu hm hrow hcol hoff
  let d : Fin n := ⟨0, hn⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let F (x : Fin k → Fin n) :=
    ∑ y : Fin k ↪ Fin n, ∏ a : Fin k, U (x a) (y a)
  have ho : ∀ (x : Fin k → Fin n) (i : Fin k), x i ∉ I → F x = 0 := by
    intro x i hi
    unfold F
    refine sum_eq_zero fun y _ => ?_
    exact prod_eq_zero (mem_univ i) (hoff (x i) hi (y i))
  have he : (∑ e : Fin k ↪ Fin n, F e) = ∑ x ∈ labels d I (univ : Finset (Fin k)),
      ∑ y ∈ labels d univ (univ : Finset (Fin k)), ∏ a, U (x a) (y a) := by
    rw [sum_embeddings_labels d I F ho]
    refine sum_congr rfl fun x _ => ?_
    exact sum_embeddings_labels d univ (fun y : Fin k → Fin n => ∏ a, U (x a) (y a))
      (fun y i hi => (hi (mem_univ (y i))).elim)
  have hb := centered_labels (ι := Fin k) d I U hr hz hc hu hm hrow hcol
  rw [← he, Fintype.card_fin] at hb
  exact hb

theorem cycle_weighted {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DS A) (hs : RowSupport A r) (hrn : r ≤ n)
    (k : ℕ) (hk : 3 ≤ k) (hkr : k ≤ r) :
    |coeff A k| * ((k.factorial : ℝ) * (n : ℝ) *
      ((n : ℝ) - (r : ℝ) + 1)^(k-2)) ≤
      coeff A 2 * ((r : ℝ)-1)^(k-2) *
        (derangementWeight (r : ℝ) k * derangementWeight (2*(n : ℝ)/(r : ℝ)) k) :=
  weighted_of_ordered hA hrn hk hkr
    (ordered_weighted hA hs hrn hk hkr (centered_bound (by omega) (by omega)))

/-- The three finite inputs hold before the quadratic cutoff is used. -/
theorem cycleInput_of_ds {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 3 ≤ n) (hA : DS A) (hs : RowSupport A r) (hrn : r ≤ n) : CycleInput A r :=
  ⟨cycle_quadratic (by omega) hA, cycle_cubic hn hA, cycle_weighted hA hs hrn⟩

end LihWang
