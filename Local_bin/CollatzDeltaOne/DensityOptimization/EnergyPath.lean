import CollatzDeltaOne.Positive.EnergyDamp
import CollatzDeltaOne.Positive.EnergySparse

/-! Each absolute unit of carry forces a factor of at least 69/67 in
the product of charges, up to a single terminal potential. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

private theorem local_charge (x y : ℝ) (c : ℕ) (m : ℤ)
    (he : 4*y = (3:ℝ)^c*x + m) (hm : |m| ≤ 6) :
    (69/67:ℝ)^m.natAbs ≤ tax x c * pot y := by
  have ha : (69/67:ℝ)^m.natAbs ≤ 1 + (m:ℝ)^2*(2/67) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hm
    interval_cases m <;> norm_num [Int.natAbs]
  refine ha.trans ?_
  have h : (m:ℝ) = 4*y - (3:ℝ)^c*x := by linarith only [he]
  rw [h, tax, pot]
  nlinarith only [sq_nonneg ((3:ℝ)^c*x + (160/27)*y), sq_nonneg ((3:ℝ)^c*x*y)]

private theorem product (x : ℕ → ℝ) (c : ℕ → ℕ) (m : ℕ → ℤ) (n : ℕ)
    (hs : ∀ i < n, (69/67:ℝ)^(m i).natAbs ≤ tax (x i) (c i) * pot (x (i+1))) :
    (69/67:ℝ)^fuel m n ≤ (∏ i ∈ range n, pot (x i) * tax (x i) (c i)) * pot (x n) := by
  induction n with
  | zero => simp [fuel,pot,sq_nonneg]
  | succ n ih =>
    have h := ih (fun i hi => hs i (by omega))
    rw [fuel, sum_range_succ, pow_add, prod_range_succ]
    refine le_trans (mul_le_mul h (hs n (by omega)) (by positivity)
      (by unfold pot tax; positivity)) ?_
    exact le_of_eq (by ring)

private theorem update {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ)
    (i : ℕ) (hi : 2*(i+1)+2 ≤ t) :
    4*coord (pairPhase z t j c (i+1)) =
      (3:ℝ)^(c i)*coord (pairPhase z t j c i) + (phaseCarry z t j c i:ℝ) := by
  have he : 4*(phaseLift z t j c (i+1):ℝ) =
      (3:ℝ)^(c i)*(phaseLift z t j c i:ℝ) + (phaseCarry z t j c i:ℝ)*3^(h+1) := by
    exact_mod_cast phaseCarry_step z t j c i hi
  change 4*((phaseLift z t j c (i+1):ℝ) / 3^(h+1)) =
    (3:ℝ)^(c i)*((phaseLift z t j c i:ℝ) / 3^(h+1)) + _
  field_simp
  linarith only [he]

private theorem path_bound (h : ℕ) (z : Res h) (t j n : ℕ)
    (ht : 2*n+2 ≤ t) (w : Word (2*n)) :
    (69/67:ℝ)^fuel (phaseCarry z t j (pc w)) n ≤
      (∏ i ∈ range n, pot (coord (phaseAt h z t j w i)) *
        tax (coord (phaseAt h z t j w i)) (pc w i)) * (35/27) := by
  let x := fun i => coord (pairPhase z t j (pc w) i)
  have hc : Chain (3^(h+1)) (pc w) (phaseLift z t j (pc w)) (phaseCarry z t j (pc w)) n :=
    fun i hi => phaseCarry_step z t j _ i (by omega)
  have hb : Centered (3^(h+1)) (phaseLift z t j (pc w)) n :=
    fun k _ => phaseLift_centered z t j _ k
  have hm := carry_bound (by positivity) (fun i _ => pc_le_two w i) hc hb
  have hh := product x (pc w) (phaseCarry z t j (pc w)) n
    (fun i hi => local_charge _ _ _ _ (update z t j (pc w) i (by omega)) (hm i hi))
  have hp : pot (x n) ≤ 35/27 := by
    have ht' : |x n| ≤ 1/2 := centered _
    unfold pot
    nlinarith [sq_abs (x n), abs_nonneg (x n)]
  have he (i : ℕ) : x i = coord (phaseAt h z t j w i) := by
    simp only [x,pairPhase,sum_pc,phaseAt]
  simp only [he] at hh hp
  exact hh.trans (mul_le_mul_of_nonneg_left hp (by unfold pot tax; positivity))

theorem many (h : ℕ) (z : Res h) (t j n K : ℕ) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hs : ∀ w ∈ S, K ≤ fuel (phaseCarry z t j (pc w)) n) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ (35/27)*(67/69:ℝ)^K * 4^n := by
  let bill := fun w : Word (2*n) => ∏ i ∈ range n, charge (phaseAt h z t j w i) (pc w i)
  have hn (w : Word (2*n)) : 0 ≤ bill w := by
    unfold bill charge
    exact prod_nonneg (fun _ _ => mul_nonneg (damp_nonneg _ _) (by unfold pot tax; positivity))
  have hall : ∑ w ∈ S, bill w ≤ 4^n :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun w _ _ => hn w)).trans (total h z t j n)
  have hp : (0:ℝ) < (69/67)^K := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  calc
    _ ≤ ∑ w ∈ S, bill w * (35/27) := by
      refine sum_le_sum ?_
      intro w hw
      have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 69/67) (hs w hw)).trans
        (path_bound h z t j n ht w)
      refine (mul_le_mul_of_nonneg_left hh (prodDamp_nonneg h z t j w)).trans_eq ?_
      unfold bill charge prodDamp
      simp only [prod_mul_distrib, mul_assoc]
    _ ≤ 4^n * (35/27) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hall (by norm_num)
    _ = _ := by
      have he : (67/69:ℝ)^K * (69/67)^K = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(35/27)*(4:ℝ)^n * he

#print axioms many

end CollatzDeltaOne.Positive.Sharp.Energy
end
