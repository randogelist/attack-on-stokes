import CollatzDeltaOne.Positive.Single.Stopped.Spine.Rank
import CollatzDeltaOne.Positive.Single.Stopped.Spine.Survival

/-!
Use decreasing finite tests. At horizon n, retain a surviving word if
the j-th odd step has yet to occur or if its required residue is right.
The infimum is the mass passing every horizon. Unfinished words cost at
most 6^j (3/4)^n, even after the factor 3^j. No density input is used.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Pass {t : ℕ} (j y : ℕ) (w : Word t) : Prop :=
  PairSafe w ∧ (j ≤ wt w → OnClass j y w)

def pay {t : ℕ} (j y : ℕ) (w : Word t) : ℝ :=
  if Pass j y w then (3:ℝ)^j / 2^t else 0

def finiteMass (j y t : ℕ) : ℝ := ∑ w : Word t, pay j y w

def stopped (y j : ℕ) : ℝ := ⨅ t : ℕ, finiteMass j y t

theorem finite_nonneg (j y t : ℕ) : 0 ≤ finiteMass j y t :=
  sum_nonneg fun w _ => by unfold pay; split <;> positivity

private theorem finite_bdd (j y : ℕ) : BddBelow (Set.range (finiteMass j y)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact finite_nonneg j y t

theorem stopped_nonneg (y j : ℕ) : 0 ≤ stopped y j :=
  le_ciInf (finite_nonneg j y)

private theorem half_pay {t : ℕ} (j y : ℕ) (b : Bool) (w : Word t) :
    pay j y (firstBit t (b,w)) ≤ pay j y w / 2 := by
  by_cases h : Pass j y (firstBit t (b,w))
  · have hw : Pass j y w := by
      refine ⟨pairSafe_tail b w h.1, ?_⟩
      intro hj
      exact onClass_tail b w hj (h.2 (by rw [wt_head]; omega))
    unfold pay
    rw [if_pos h, if_pos hw, pow_succ (2:ℝ) t]
    exact le_of_eq (by field_simp <;> ring)
  · have hp : 0 ≤ pay j y w := by unfold pay; split <;> positivity
    rw [pay, if_neg h]
    exact div_nonneg hp (by norm_num)

theorem finite_anti (j y : ℕ) : Antitone (finiteMass j y) := by
  apply antitone_nat_of_succ_le
  intro t
  unfold finiteMass
  rw [CollatzUniformPrefixBound.sum_cons]
  refine sum_le_sum fun w _ => ?_
  linarith only [half_pay j y false w, half_pay j y true w]

theorem finite_limit (j y : ℕ) :
    Tendsto (finiteMass j y) atTop (𝓝 (stopped y j)) :=
  tendsto_atTop_ciInf (finite_anti j y) (finite_bdd j y)

theorem stopped_mod {j x y : ℕ} (h : x ≡ y [MOD 3^j]) :
    stopped x j = stopped y j := by
  have he (t : ℕ) : finiteMass j x t = finiteMass j y t := by
    unfold finiteMass
    refine sum_congr rfl fun w _ => ?_
    have hw : OnClass j x w ↔ OnClass j y w :=
      ⟨fun hx => (h.mul_left (2^t)).symm.trans hx, fun hy => (h.mul_left (2^t)).trans hy⟩
    have hp : Pass j x w ↔ Pass j y w := by simp only [Pass,hw]
    unfold pay
    by_cases hpass : Pass j x w
    · rw [if_pos hpass, if_pos (hp.mp hpass)]
    · rw [if_neg hpass, if_neg (mt hp.mpr hpass)]
  unfold stopped
  exact congrArg (fun f : ℕ → ℝ => ⨅ n, f n) (funext he)

private theorem marked_pay {j y t : ℕ} (w : Word t) :
    pay j y w ≤ arrived j y w + ((6:ℝ)^j / 2^t) * (1/2:ℝ)^wt w := by
  have hn : 0 ≤ arrived j y w := by unfold arrived; split <;> positivity
  by_cases h : Pass j y w
  · rw [pay, if_pos h]
    by_cases hj : j ≤ wt w
    · have he : j ≤ wt w ∧ OnClass j y w := ⟨hj,h.2 hj⟩
      rw [arrived, if_pos he]
      exact le_add_of_nonneg_right (by positivity)
    · refine le_trans ?_ (le_add_of_nonneg_left hn)
      calc
        _ = ((6:ℝ)^j / 2^t) * (1/2:ℝ)^j := by
          rw [div_mul_eq_mul_div, ← mul_pow, show (6:ℝ)*(1/2) = 3 by norm_num]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge hj)) (by positivity)
  · rw [pay, if_neg h]
    exact add_nonneg hn (by positivity)

theorem stopped_tail {j y : ℕ} (hj : 0 < j) (hy : 0 < y) :
    stopped y j ≤ band j y + (6*(3/4:ℝ)^16)^j := by
  refine (ciInf_le (finite_bdd j y) (16*j)).trans ?_
  unfold finiteMass
  refine (sum_le_sum (fun w _ => marked_pay (j := j) (y := y) w)).trans ?_
  rw [sum_add_distrib, ← mul_sum, weight_moment]
  refine add_le_add (arrived_bound hj hy (16*j)) (le_of_eq ?_)
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num, mul_pow (6:ℝ), ← pow_mul (3/4:ℝ) 16 j,
    div_mul_eq_mul_div, mul_div_assoc, ← div_pow, show (3/2:ℝ)/2 = 3/4 by norm_num]

/-- Every surviving word has at least one paying residue. -/
private theorem all_classes {t : ℕ} (j : ℕ) (w : Word t) :
    (if PairSafe w then (3:ℝ)^j / 2^t else 0) ≤
      ∑ y ∈ range (3^j), pay j y w := by
  have hn (y : ℕ) (_ : y ∈ range (3^j)) : 0 ≤ pay j y w := by
    unfold pay
    split <;> positivity
  by_cases h : PairSafe w
  · rw [if_pos h]
    let f := fun y : ℕ => 2^t * y % 3^j
    have hi : Set.InjOn f ↑(range (3^j)) := by
      intro x hx y hy he
      have hc : Nat.Coprime (3^j) (2^t) :=
        ((show Nat.Coprime 3 2 by decide).pow_left j).pow_right t
      have hm : 2^t*x ≡ 2^t*y [MOD 3^j] := he
      exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt
        (mem_range.mp hx) (mem_range.mp hy)
    have hall : (range (3^j)).image f = range (3^j) := by
      refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).symm.le
      intro z hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < (3:ℕ)^j))
    have hz : offset w % 3^j ∈ (range (3^j)).image f := by
      rw [hall]
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    obtain ⟨y,hy,he⟩ := mem_image.mp hz
    have hp : Pass j y w := ⟨h,fun _ => he⟩
    exact (le_of_eq (show (3:ℝ)^j / 2^t = pay j y w by rw [pay,if_pos hp])).trans
      (single_le_sum hn hy)
  · rw [if_neg h]
    exact sum_nonneg hn

theorem finite_mean (j n : ℕ) :
    (92/1000:ℝ) * (3:ℝ)^j ≤ ∑ y ∈ range (3^j), finiteMass j y (2*n) := by
  let S := univ.filter (fun w : Word (2*n) => PairSafe w)
  unfold finiteMass
  rw [sum_comm]
  calc
    _ = (92/1000:ℝ) * 4^n * ((3:ℝ)^j / 2^(2*n)) := by
      rw [pow_mul (2:ℝ) 2 n, show (2:ℝ)^2 = 4 by norm_num]
      field_simp <;> ring
    _ ≤ (S.card:ℝ) * ((3:ℝ)^j / 2^(2*n)) :=
      mul_le_mul_of_nonneg_right (pair_survival n) (by positivity)
    _ = ∑ w : Word (2*n), if PairSafe w then (3:ℝ)^j / 2^(2*n) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun w _ => all_classes j w)

theorem stopped_mean (j : ℕ) :
    (92/1000:ℝ) * (3:ℝ)^j ≤ ∑ y ∈ range (3^j), stopped y j := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (by intro n hn; omega)
  have hl (y : ℕ) : Tendsto (fun n : ℕ => finiteMass j y (2*n)) atTop (𝓝 (stopped y j)) :=
    (finite_limit j y).comp ht
  exact ge_of_tendsto (tendsto_finsetSum (range (3^j)) (fun y _ => hl y))
    (Eventually.of_forall (finite_mean j))

theorem high_class (j : ℕ) :
    ∃ a : ℕ, a < 3^j ∧ 92/1000 ≤ stopped a j := by
  by_contra! h
  have hw : (range (3^j)).Nonempty :=
    ⟨0,mem_range.mpr (by positivity : 0 < (3:ℕ)^j)⟩
  have he : (∑ a ∈ range (3^j), stopped a j) < ∑ _a ∈ range (3^j), (92/1000:ℝ) :=
    sum_lt_sum_of_nonempty hw (fun a ha => h a (mem_range.mp ha))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at he
  exact (not_lt_of_ge (stopped_mean j)) he

#print axioms stopped_mean
#print axioms stopped_tail

end CollatzDeltaOne.Positive.Single
end
