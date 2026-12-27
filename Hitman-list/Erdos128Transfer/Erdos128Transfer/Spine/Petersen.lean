import Erdos128Transfer.Spine.Imports

/-!
BX26.12. Finite averaging for the Petersen partition.

The type α indexes admissible half profiles. The input cost is in the
original normalization. Trial costs use masses multiplied by 10, hence
costs multiplied by 100. The combinatorial inputs to the two tests are
listed in Certificate. This module does not construct the partition.
-/

noncomputable section

namespace Erdos128Transfer.Petersen

open scoped BigOperators

private theorem sum_const_fin (n : ℕ) (r : ℝ) :
    (∑ _i : Fin n, r) = (n : ℝ) * r := by
  simp [nsmul_eq_mul]

private theorem take_one {n : ℕ} (i₀ : Fin n) (f : Fin n → ℝ)
    (hs : (∑ i, f i) ≤ (n : ℝ) * 2) : ∃ i, f i ≤ 2 := by
  by_contra! hn
  have ht : (∑ _i : Fin n, (2 : ℝ)) < ∑ i, f i :=
    Finset.sum_lt_sum (fun i _ => (hn i).le)
      ⟨i₀, Finset.mem_univ _, hn i₀⟩
  rw [sum_const_fin] at ht
  exact (not_lt_of_ge hs) ht

/-- Two successive fills of a sorted four-label star. -/
structure StarTrial (D : ℝ) where
  a : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  u : ℝ
  v : ℝ
  hac : a ≤ c
  hcd : c ≤ d
  hde : d ≤ e
  hu : 1 - 4 * D ≤ u
  hv : 0 ≤ v
  mass : a + c + d + e + u + v = 5

namespace StarTrial

variable {D : ℝ}

def excess (s : StarTrial D) : ℝ := s.a + s.c + s.d + s.e - 4

def spread (s : StarTrial D) : ℝ := s.e - s.a

def template (s : StarTrial D) : ℝ :=
  (s.a + s.c) * s.u + (s.a + s.d) * s.v

theorem template_bound (s : StarTrial D) (hD : D ≤ 1 / 100) :
    s.template ≤ 2 - (3 / 2) * s.excess - (12 / 25) * s.spread := by
  have h₁ : s.a + s.c ≤ (4 + s.excess - s.spread) / 2 := by
    unfold excess spread
    linarith [s.hcd]
  have h₂ : s.a + s.d ≤ (4 + s.excess) / 2 := by
    unfold excess
    linarith [s.hac, s.hde]
  have h₃ : 24 / 25 ≤ s.u := by linarith [s.hu]
  have h₄ : 0 ≤ s.spread := by
    unfold spread
    linarith [s.hac, s.hcd, s.hde]
  have hm : s.u + s.v = 1 - s.excess := by
    unfold excess
    linarith [s.mass]
  have hu : 0 ≤ s.u := by linarith
  calc
    s.template ≤ (4 + s.excess - s.spread) / 2 * s.u +
        (4 + s.excess) / 2 * s.v :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ hu)
        (mul_le_mul_of_nonneg_right h₂ s.hv)
    _ = (4 + s.excess) / 2 * (s.u + s.v) - s.spread * s.u / 2 := by ring
    _ ≤ 2 - (3 / 2) * s.excess - (12 / 25) * s.spread := by
      rw [hm]
      nlinarith [sq_nonneg s.excess, mul_le_mul_of_nonneg_left h₃ h₄]

end StarTrial

/-- Numeric form of the missing-edge charge (28). -/
theorem missing_ratio {B D J L : ℝ}
    (hB : B ≤ 6 / 1000) (hD : D ≤ 1 / 100)
    (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hc : (1 - D) * J ≤ 2 * B * L) :
    (165 / 2) * J ≤ L := by
  nlinarith [mul_le_mul_of_nonneg_right hB hL,
    mul_le_mul_of_nonneg_right hD hJ]

theorem missing_gain {D J L : ℝ}
    (hD : D ≤ 1 / 100) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hm : (165 / 2) * J ≤ L) :
    J - (2 / 15) * (1 - 5 * D / (1 - D)) * L ≤ -9 * J := by
  have hd : 0 < 1 - D := by linarith
  have hr : 5 * D / (1 - D) ≤ 3 / 50 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have ht : 47 / 50 ≤ 1 - 5 * D / (1 - D) := by linarith
  linarith [mul_le_mul_of_nonneg_right ht hL]

/-- Pointwise version of the second-moment bound. -/
theorem adjustment {D x y : ℝ} (hD : 0 ≤ D) (hy : 0 ≤ y) :
    D * |x + y| ≤ (D ^ 2 + x ^ 2) / 2 + D * y := by
  rcases le_total 0 (x + y) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (D - x)]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (D + x), mul_nonneg hD hy]

/-- Explicit partition, incidence and cost obligations for the two tests.
The five stars and thirty complementary choices may yield repeated profiles. -/
structure Certificate {α : Type*} (cost : α → ℝ) where
  initialMissing : ℝ
  B : ℝ
  b : ℝ
  D : ℝ
  J : ℝ
  L : ℝ
  U : ℝ
  R : ℝ
  initial_bound : initialMissing ≤ 9 / 100000
  bad_charge : (3 / 100) * B ≤ 2 * initialMissing
  b_nonneg : 0 ≤ b
  b_le : b ≤ B
  D_nonneg : 0 ≤ D
  deviation : D ≤ 4 / 1000 + B
  J_nonneg : 0 ≤ J
  L_nonneg : 0 ≤ L
  normal_charge : (1 - D) * J ≤ 2 * B * L
  star : Fin 5 → StarTrial D
  choiceA : Fin 5 → α
  sum_excess : (∑ i, (star i).excess) = -2 * b
  sum_spread : 2 * (D - b / 10) ≤ ∑ i, (star i).spread
  costA : ∀ i, 100 * cost (choiceA i) ≤ (star i).template + J
  choiceB : Fin 30 → α
  initial : Fin 30 → ℝ
  offsetMass : Fin 30 → ℝ
  y : Fin 30 → ℝ
  y_bounds : ∀ i, 0 ≤ y i ∧ y i ≤ b
  sum_y : (∑ i, y i) = 6 * b
  sum_delta : (∑ i, offsetMass i) = -15 * b
  sum_initial : (∑ i, initial i) = 60 - 12 * b + 4 * R
  sum_delta_sq : (∑ i, (offsetMass i) ^ 2) = 7 * U - 8 * R + 8 * b ^ 2
  U_bound : U ≤ 10 * D ^ 2
  /-- Aggregate bound since the missing-edge saving is an average. -/
  costB : (∑ i, 100 * cost (choiceB i)) ≤
    (∑ i, (initial i - offsetMass i - y i + D * |offsetMass i + y i| +
      (18 / 100 + B) * y i + (y i) ^ 2 / 2)) +
      30 * (J - (2 / 15) * (1 - 5 * D / (1 - D)) * L)

namespace Certificate

variable {α : Type*} {cost : α → ℝ} (p : Certificate cost)

theorem bad_bound : p.B ≤ 6 / 1000 := by
  linarith [p.bad_charge, p.initial_bound]

theorem D_bound : p.D ≤ 1 / 100 := by
  linarith [p.deviation, p.bad_bound]

theorem charge_gain :
    p.J - (2 / 15) * (1 - 5 * p.D / (1 - p.D)) * p.L ≤ -9 * p.J :=
  missing_gain p.D_bound p.J_nonneg p.L_nonneg
    (missing_ratio p.bad_bound p.D_bound p.J_nonneg p.L_nonneg p.normal_charge)

/-- Sum over five possible centers, including all extra edges. -/
theorem testA_sum :
    (∑ i, 100 * cost (p.choiceA i)) ≤
      5 * (2 + (62 / 100) * p.b - (192 / 1000) * p.D + p.J) := by
  calc
    _ ≤ ∑ i : Fin 5, (2 - (3 / 2) * (p.star i).excess -
        (12 / 25) * (p.star i).spread + p.J) := by
      apply Finset.sum_le_sum
      intro i _
      exact (p.costA i).trans
        (add_le_add ((p.star i).template_bound p.D_bound) (le_refl p.J))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, sum_const_fin, sum_const_fin,
        p.sum_excess]
      norm_num only [Nat.cast_ofNat]
      linarith [p.sum_spread, p.b_nonneg]

private theorem trialB_bound (i : Fin 30) :
    p.initial i - p.offsetMass i - p.y i + p.D * |p.offsetMass i + p.y i| +
      (18 / 100 + p.B) * p.y i + (p.y i) ^ 2 / 2 ≤
    p.initial i - p.offsetMass i + (1 / 2) * (p.offsetMass i) ^ 2 +
      (p.D - 1 + 18 / 100 + p.B + p.b / 2) * p.y i + p.D ^ 2 / 2 := by
  obtain ⟨hy, hyb⟩ := p.y_bounds i
  have ha := adjustment (x := p.offsetMass i) p.D_nonneg hy
  linarith [mul_le_mul_of_nonneg_right hyb hy]

/-- Sum over the thirty trials. The quadratic term cancels the disjoint-pair
moment R. This argument uses no choice of a particular missing-edge pattern. -/
theorem testB_sum :
    (∑ i, 100 * cost (p.choiceB i)) ≤
      30 * (2 - (59 / 1000) * p.b - 9 * p.J + (5 / 3) * p.D ^ 2) := by
  refine p.costB.trans ?_
  calc
    _ ≤ (∑ i : Fin 30, (p.initial i - p.offsetMass i + (1 / 2) * (p.offsetMass i) ^ 2 +
          (p.D - 1 + 18 / 100 + p.B + p.b / 2) * p.y i + p.D ^ 2 / 2)) +
          30 * (-9 * p.J) := by
      apply add_le_add
      · exact Finset.sum_le_sum fun i _ => p.trialB_bound i
      · exact mul_le_mul_of_nonneg_left p.charge_gain (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_const_fin, p.sum_initial, p.sum_delta, p.sum_y, p.sum_delta_sq]
      have hb : p.b ≤ 6 / 1000 := p.b_le.trans p.bad_bound
      have hb₂ := mul_le_mul_of_nonneg_right hb p.b_nonneg
      have hDb := mul_le_mul_of_nonneg_right p.D_bound p.b_nonneg
      have hBb := mul_le_mul_of_nonneg_right p.bad_bound p.b_nonneg
      norm_num only [Nat.cast_ofNat]
      linarith [p.U_bound, p.b_nonneg]

/-- Failing the first test supplies enough linear gain for the second. -/
theorem second_of_first_fails
    (hf : (19 / 100) * p.D < (62 / 100) * p.b + p.J) :
    (5 / 3) * p.D ^ 2 < (59 / 1000) * p.b + 9 * p.J := by
  have hs := mul_le_mul_of_nonneg_right p.D_bound p.D_nonneg
  linarith [p.D_nonneg, p.J_nonneg]

theorem choose_scaled :
    (∃ i, 100 * cost (p.choiceA i) ≤ 2) ∨
    (∃ i, 100 * cost (p.choiceB i) ≤ 2) := by
  rcases le_or_gt ((62 / 100) * p.b + p.J) ((19 / 100) * p.D) with h | h
  · left
    apply take_one (0 : Fin 5) (fun i => 100 * cost (p.choiceA i))
    have ht := p.testA_sum
    norm_num only [Nat.cast_ofNat]
    linarith [p.D_nonneg]
  · right
    apply take_one (0 : Fin 30) (fun i => 100 * cost (p.choiceB i))
    have ht := p.testB_sum
    have hs := p.second_of_first_fails h
    norm_num only [Nat.cast_ofNat]
    linarith

end Certificate

theorem sparse_of_certificate {α : Type*} {cost : α → ℝ} (p : Certificate cost) :
    ∃ a : α, cost a ≤ 1 / 50 := by
  rcases p.choose_scaled with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨p.choiceA i, by linarith⟩
  · exact ⟨p.choiceB i, by linarith⟩

theorem descent_of_certificate {α : Type*} {cost : α → ℝ}
    (p : Certificate cost) {x : α} (hx : 1 / 50 < cost x) :
    ∃ a : α, cost a < cost x := by
  obtain ⟨a, ha⟩ := sparse_of_certificate p
  exact ⟨a, ha.trans_lt hx⟩

end Erdos128Transfer.Petersen
