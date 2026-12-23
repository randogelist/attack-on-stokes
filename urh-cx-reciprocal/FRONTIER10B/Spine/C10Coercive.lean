import FRONTIER10B.Spine.C10Atoms

/-! A rational lower bound on the constant pairing. Each Cauchy pivot
removes one coordinate at the cost of a nonnegative square. -/
set_option autoImplicit false
namespace FRONTIER10B.C10
open Finset

variable {m : ℕ}

private def region (S : Finset (Fin m)) (v : Fin m → ℚ) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S, v i * entry (fun _ => 1) i.val j.val * v j

def pivotRatio (a i : Fin m) : ℚ :=
  ((i.val : ℚ) - a.val) / (11 + (a.val : ℚ) + i.val)

private def residual (a : Fin m) (v : Fin m → ℚ) (i : Fin m) : ℚ :=
  pivotRatio a i * v i

private theorem pivot_identity (S : Finset (Fin m)) (a : Fin m) (v : Fin m → ℚ) :
    region S v = 2 * (11 + 2 * (a.val : ℚ)) *
        (∑ i ∈ S, v i / (11 + (a.val : ℚ) + i.val)) ^ 2 +
      region S (residual a v) := by
  unfold region
  rw [pow_two, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold entry residual pivotRatio
  field_simp
  <;> ring

private theorem remove_pivot (S : Finset (Fin m)) (a : Fin m) (ha : a ∉ S)
    (v : Fin m → ℚ) : region S (residual a v) ≤ region (insert a S) v := by
  have hz : residual a v a = 0 := by simp [residual, pivotRatio]
  have hr : region (insert a S) (residual a v) = region S (residual a v) := by
    simp [region, Finset.sum_insert, ha, hz]
  rw [pivot_identity (insert a S) a v, hr]
  exact le_add_of_nonneg_left (by positivity)

private theorem region_nonneg (S : Finset (Fin m)) (v : Fin m → ℚ) : 0 ≤ region S v := by
  induction S using Finset.induction_on generalizing v with
  | empty => simp [region]
  | @insert a S ha ih => exact (ih _).trans (remove_pivot S a ha v)

/-- Peel off all the indices in S except the distinguished coordinate i,
which is inserted separately. The surviving coefficient is explicit. -/
private theorem isolate (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S)
    (v : Fin m → ℚ) :
    (2 / (11 + (i.val : ℚ) + i.val) * ∏ a ∈ S, pivotRatio a i ^ 2) * v i ^ 2 ≤
      region (insert i S) v := by
  revert hi v
  induction S using Finset.induction_on with
  | empty =>
    intro _ v
    apply le_of_eq
    simp [region, entry]
    <;> ring
  | @insert a S ha ih =>
    intro hi v
    have hia : i ≠ a := fun e => hi (by simp [e])
    have hiS : i ∉ S := fun h => hi (Finset.mem_insert.mpr (.inr h))
    have ha' : a ∉ insert i S := by simp [hia.symm, ha]
    have hs : insert i (insert a S) = insert a (insert i S) := by
      ext t
      simp [or_left_comm]
    rw [Finset.prod_insert ha, hs]
    refine le_trans ?_ (remove_pivot (insert i S) a ha' v)
    refine le_trans (le_of_eq ?_) (ih hiS (residual a v))
    unfold residual
    ring

/-- Rational weight left by eliminating every coordinate other than i. -/
def cauchyWeight (i : Fin m) : ℚ :=
  2 / (11 + (i.val : ℚ) + i.val) * ∏ a ∈ univ.erase i, pivotRatio a i ^ 2

theorem cauchyWeight_pos (i : Fin m) : 0 < cauchyWeight i := by
  unfold cauchyWeight
  refine mul_pos (by positivity) (Finset.prod_pos ?_)
  intro a ha
  have hai : a ≠ i := (Finset.mem_erase.mp ha).1
  have hd : (i.val : ℚ) ≠ (a.val : ℚ) := by
    exact_mod_cast (show i.val ≠ a.val from fun e => hai (Fin.ext e.symm))
  have hr : pivotRatio a i ≠ 0 := by
    unfold pivotRatio
    exact div_ne_zero (sub_ne_zero.mpr hd) (by positivity)
  exact sq_pos_of_ne_zero hr

theorem cauchy_coordinate (v : Fin m → ℚ) (i : Fin m) :
    cauchyWeight i * v i ^ 2 ≤ pairing (fun _ => 1) v := by
  have h := isolate (univ.erase i) i (by simp) v
  rw [Finset.insert_erase (mem_univ i)] at h
  exact h

/-- The extra 1 makes the bound valid even on the empty grid. -/
def cauchyConstant (m : ℕ) : ℚ :=
  1 / (1 + ∑ i : Fin m, 1 / cauchyWeight i)

theorem cauchy_bound (m : ℕ) :
    0 < cauchyConstant m ∧ ∀ v : Fin m → ℚ,
      cauchyConstant m * (∑ i, v i ^ 2) ≤ pairing (fun _ => 1) v := by
  have hp : (0 : ℚ) < 1 + ∑ i : Fin m, 1 / cauchyWeight i :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ => (one_div_pos.mpr (cauchyWeight_pos i)).le)
  refine ⟨one_div_pos.mpr hp, ?_⟩
  intro v
  have hn : 0 ≤ pairing (fun _ => 1) v := region_nonneg univ v
  have hterm (i : Fin m) : v i ^ 2 ≤ pairing (fun _ => 1) v * (1 / cauchyWeight i) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (cauchyWeight_pos i), mul_comm (v i ^ 2)]
    exact cauchy_coordinate v i
  unfold cauchyConstant
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i : Fin m, pairing (fun _ => 1) v * (1 / cauchyWeight i) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_add, mul_one]
      exact le_add_of_nonneg_left hn

theorem cauchy_gap (m : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ v : Fin m → ℚ,
    δ * (∑ i, v i ^ 2) ≤ pairing (fun _ => 1) v :=
  ⟨cauchyConstant m, cauchy_bound m⟩

end FRONTIER10B.C10
