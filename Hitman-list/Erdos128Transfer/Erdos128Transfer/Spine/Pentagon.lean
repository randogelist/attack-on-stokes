import Erdos128Transfer.Spine.Imports

/-!
BX26.11. Real mass units in this file are 160 times the original ones.
The combinatorial inputs are explicit. In particular this file does not
assume the existence of an anchor in every triangle-free graph.
-/

noncomputable section

namespace Erdos128Transfer.Pentagon

open Finset

section Anchor

variable {V : Type*}

theorem deficit_total (v : Finset V) (w d : V → ℝ) (M : ℝ)
    (ht : ∑ i ∈ v, w i = 160)
    (hd : ∑ i ∈ v, w i * d i = 2 * 160 ^ 2 * M)
    (hm : 10209 / 51200 ≤ M) :
    ∑ i ∈ v, w i * (64 - d i) ≤ 31 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, hd]
  linarith

theorem discarded_mass (v : Finset V) (w δ : V → ℝ)
    (hw : ∀ i ∈ v, 0 ≤ w i) (hδ : ∀ i ∈ v, 5 / 2 ≤ δ i)
    (h : ∑ i ∈ v, w i * δ i ≤ 31) : ∑ i ∈ v, w i ≤ 62 / 5 := by
  have hb : (∑ i ∈ v, w i) * (5 / 2) ≤ 31 := by
    rw [sum_mul]
    exact le_trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hδ i hi) (hw i hi)) h
  linarith

theorem short_odd_cycle {L : ℕ} (hodd : Odd L) (hL : 5 ≤ L)
    (hdeg : (491 / 10 : ℝ) * L ≤ 320) : L = 5 := by
  have h : (L : ℝ) < 7 := by linarith
  have hlt : L < 7 := by exact_mod_cast h
  obtain ⟨k, hk⟩ := hodd
  omega

/-- In step-two order, deleting one class leaves two disjoint pairs.
The four pair inequalities below control both ends of (25). -/
theorem class_interval {a b c d e B T : ℝ}
    (ht : a + b + c + d + e + B = 160) (hB : B ≤ T)
    (hab : a + b ≤ 64) (hbc : b + c ≤ 64)
    (hcd : c + d ≤ 64) (hde : d + e ≤ 64) (hea : e + a ≤ 64) :
    32 - T ≤ a ∧ a ≤ 32 + T := by
  constructor <;> linarith

theorem anchor_control (x δ : Fin 5 → ℝ) (T : ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (ht : ∑ i, δ i = T)
    (hX : ∀ i, 32 - T ≤ x i) (hc : T ≤ 25 / 2)
    (hcharge : ∑ i, x i * δ i ≤ 31) : T ≤ 1 := by
  have h : (32 - T) * T ≤ 31 := by
    calc
      _ = ∑ i, (32 - T) * δ i := by rw [← mul_sum, ht]
      _ ≤ ∑ i, x i * δ i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hX i) (hδ i)
      _ ≤ _ := hcharge
  by_contra! hbad
  have hprod := mul_pos (show 0 < T - 1 by linarith)
    (show 0 < 31 - T by linarith)
  nlinarith only [h, hprod]

theorem class_pair_bounds {x y T : ℝ} (ht : T ≤ 1)
    (hx : 32 - T ≤ x) (hy : 32 - T ≤ y) (hp : x + y ≤ 64) :
    31 ≤ x ∧ x ≤ 33 ∧ 62 ≤ x + y ∧ x + y ≤ 64 := by
  refine ⟨?_, ?_, ?_, hp⟩ <;> linarith

end Anchor

section Cover

private theorem cover_cs {m r s f P : ℝ} (hf : 0 ≤ f)
    (h : f ≤ m + r + s) (hp : r ^ 2 + s ^ 2 ≤ P) :
    2 * f ^ 2 ≤ 5 * (2 * m ^ 2 + P) := by
  have h0 := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ m + r + s + f by linarith)
  nlinarith only [h0, hp, sq_nonneg (2*m-r), sq_nonneg (2*m-s), sq_nonneg (r-s)]

/-- Rotate a minimum weight m to the first position. The three
listed covers of the residual path give all the comparisons required. -/
theorem cover_square {m a b c d f K : ℝ}
    (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hd : m ≤ d)
    (hf : 0 ≤ f) (h₁ : f ≤ m + a + c) (h₂ : f ≤ m + b + c)
    (h₃ : f ≤ m + b + d)
    (hK : m*a + a*b + b*c + c*d + d*m ≤ K) :
    2 * f ^ 2 ≤ 5 * K := by
  have a0 := hm.trans ha
  have b0 := hm.trans hb
  have c0 := hm.trans hc
  have d0 := hm.trans hd
  have hk : 2*m^2 + (a*b + b*c + c*d) ≤ K := by
    nlinarith only [hK, mul_le_mul_of_nonneg_left ha hm, mul_le_mul_of_nonneg_left hd hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 5))
  by_cases hba : b ≤ a
  · by_cases hcd : c ≤ d
    · apply cover_cs hf h₂
      nlinarith only [mul_le_mul_of_nonneg_left hba b0,
        mul_le_mul_of_nonneg_left hcd c0, mul_nonneg b0 c0]
    · apply cover_cs hf h₃
      nlinarith only [mul_le_mul_of_nonneg_left hba b0,
        mul_le_mul_of_nonneg_left (show d ≤ c by linarith) d0, mul_nonneg b0 c0]
  · have hab : a ≤ b := by linarith
    by_cases hcd : c ≤ d
    · apply cover_cs hf h₁
      nlinarith only [mul_le_mul_of_nonneg_left hab a0,
        mul_le_mul_of_nonneg_left hcd c0, mul_nonneg b0 c0]
    · have hdc : d ≤ c := by linarith
      by_cases h : b - a ≤ c - d
      · apply cover_cs hf h₃
        have h' : b ≤ a + c := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left h' b0,
          mul_le_mul_of_nonneg_left hdc d0]
      · apply cover_cs hf h₁
        have h' : c ≤ b + d := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left h' c0,
          mul_le_mul_of_nonneg_left hab a0]

/-- Here u,v are the two intended neighbor masses. The other three
classes contribute a,b,c. The central one sees both intended classes. -/
theorem cover_gap {u v a b c l K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : u ≤ 33) (hv : v ≤ 33) (hs : 62 ≤ u + v + l)
    (hk : a*u + b*v + c*(u+v) ≤ K) :
    (a+b+c)*(29-l) ≤ K := by
  have h₁ : 29-l ≤ u := by linarith
  have h₂ : 29-l ≤ v := by linarith
  have h₃ : 29-l ≤ u+v := by linarith
  nlinarith only [hk, mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ hb, mul_le_mul_of_nonneg_left h₃ hc]

/-- The pointwise assignment inequality (26). -/
theorem assignment26 {f l K : ℝ} (hl : 0 ≤ l)
    (hgap : f*(29-l) ≤ K) (hsq : 2*f^2 ≤ 5*K) :
    32*f ≤ 5*(l+K) := by
  by_cases h : f ≤ 1
  · have h29 : 29*f ≤ l+K := by
      nlinarith only [hgap, mul_nonneg hl (sub_nonneg.mpr h)]
    have hk : 0 ≤ K := by nlinarith only [hsq, sq_nonneg f]
    linarith
  · have hf : 0 < f := by linarith
    have hpoly : 0 < 2*f^2 - 34*f + 145 := by
      nlinarith only [sq_nonneg (2*f - 17)]
    have hp := mul_pos hf hpoly
    have hs := mul_le_mul_of_nonneg_left hsq (show 0 ≤ f-1 by linarith)
    have hscaled : f * (32*f) ≤ f * (5*(l+K)) := by
      nlinarith only [hgap, hs, hp]
    exact le_of_mul_le_mul_left hscaled hf

end Cover

section Charge

variable {V : Type*}

/-- Missing incidences of the endpoints cover a common class of mass
at least 31. Count ordered pairs and divide by two. -/
theorem common_class_charge (E : Finset V) (μ l : V → ℝ) (extra : V → V → ℝ)
    (hw : ∀ i ∈ E, 0 ≤ μ i)
    (hmiss : ∀ i ∈ E, ∀ j ∈ E, 31 * extra i j ≤ l i + l j) :
    31 * ((∑ i ∈ E, μ i * ∑ j ∈ E, μ j * extra i j) / 2) ≤
      (∑ i ∈ E, μ i) * (∑ i ∈ E, μ i * l i) := by
  have hi (i : V) (hi : i ∈ E) :
      31 * (∑ j ∈ E, μ j * extra i j) ≤
        (∑ j ∈ E, μ j) * l i + ∑ j ∈ E, μ j * l j := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    nlinarith only [mul_le_mul_of_nonneg_left (hmiss i hi j hj) (hw j hj)]
  have h :
      31 * (∑ i ∈ E, μ i * ∑ j ∈ E, μ j * extra i j) ≤
      2 * ((∑ i ∈ E, μ i) * (∑ i ∈ E, μ i * l i)) := by
    calc
      _ ≤ ∑ i ∈ E, ((∑ j ∈ E, μ j) * (μ i * l i) + μ i * (∑ j ∈ E, μ j * l j)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi'
        nlinarith only [mul_le_mul_of_nonneg_left (hi i hi') (hw i hi')]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul]
        ring
  linarith

/-- The assignment sum, the common-class charge and the old missing
mass K together imply (27). -/
theorem total27 (E : Finset V) (μ f l : V → ℝ) (K L F₂ : ℝ)
    (hw : ∀ i ∈ E, 0 ≤ μ i)
    (h26 : ∀ i ∈ E, 32 * f i ≤ 5 * (l i + K))
    (hb : (∑ i ∈ E, μ i) ≤ 1) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hmiss : (∑ i ∈ E, μ i * l i) + K ≤ L)
    (h₂ : 31 * F₂ ≤ (∑ i ∈ E, μ i) * L) :
    (∑ i ∈ E, μ i * f i) + F₂ ≤ (5/32 + 1/31) * L := by
  have h₁ : 32 * (∑ i ∈ E, μ i * f i) ≤
      5 * ((∑ i ∈ E, μ i * l i) + (∑ i ∈ E, μ i) * K) := by
    rw [sum_mul, ← sum_add_distrib, mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_le_mul_of_nonneg_left (h26 i hi) (hw i hi)]
  linarith only [h₁, hmiss, h₂, mul_le_mul_of_nonneg_right hb hk,
    mul_le_mul_of_nonneg_right hb hl]

end Charge

section Average

/-- Pair mass s and the mass a of either eligible third class. -/
theorem fill_fraction {s a : ℝ} (hs : 62 ≤ s) (hs' : s ≤ 65)
    (ha : 31 ≤ a) (ha' : a ≤ 34) :
    15/34 ≤ (80-s)/a ∧ (80-s)/a ≤ 18/31 ∧ s + a*((80-s)/a) = 80 := by
  have hp : 0 < a := by linarith
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · linarith
  · linarith
  · field_simp <;> ring

def extraRate : ℝ := 2/5 + (18/31)^2/5

theorem charge_rates :
    3/34 = (2/10 : ℝ) * (15/34) ∧
    1/5 + (18/31)/5 ≤ extraRate ∧
    extraRate * (5/32 + 1/31) < 3/34 := by
  norm_num [extraRate]

def ideal (s : ℝ) : ℝ := s * (80-s) / 2

theorem ideal_sum (s : Fin 10 → ℝ) (hmean : ∑ i, (s i - 64) = 0) :
    ∑ i, ideal (s i) = 5120 - (∑ i, (s i - 64)^2) / 2 := by
  have h (u : ℝ) : ideal u = 512 - 24 * (u-64) - (u-64)^2 * (1/2) := by
    unfold ideal
    ring
  simp only [h]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hmean, ← sum_mul]
  norm_num
  <;> ring

/-- The incidence estimate 'herr' is the outstanding combinatorial
input about the ten choices. It compares total actual and model cost.
The saving for any positive L is retained with a rational margin. -/
theorem ten_choice_sum (s cost : Fin 10 → ℝ) (L F : ℝ)
    (hmean : ∑ i, (s i - 64) = 0)
    (hl : 0 ≤ L) (h27 : F ≤ (5/32 + 1/31)*L)
    (herr : (∑ i, (cost i - ideal (s i))) ≤
      10 * (extraRate * F - (3/34)*L)) :
    (∑ i, cost i) ≤ 5120 - (∑ i, (s i - 64)^2) / 2 - L/1000 := by
  have hc : extraRate * (5/32 + 1/31) ≤ 3/34 - 1/10000 := by
    norm_num [extraRate]
  have hr : 0 ≤ extraRate := by norm_num [extraRate]
  rw [sum_sub_distrib, ideal_sum s hmean] at herr
  nlinarith only [herr, mul_le_mul_of_nonneg_left h27 hr,
    mul_le_mul_of_nonneg_right hc hl]

theorem ten_choice_witness (s cost : Fin 10 → ℝ) (L F : ℝ)
    (hmean : ∑ i, (s i - 64) = 0)
    (hl : 0 ≤ L) (h27 : F ≤ (5/32 + 1/31)*L)
    (herr : (∑ i, (cost i - ideal (s i))) ≤
      10 * (extraRate * F - (3/34)*L)) :
    ∃ i, cost i / 160^2 ≤ 1/50 := by
  have h := ten_choice_sum s cost L F hmean hl h27 herr
  have hvar : 0 ≤ ∑ i, (s i - 64)^2 :=
    sum_nonneg fun i _ => sq_nonneg _
  by_contra! hbad
  have hlt : (∑ _i : Fin 10, (512 : ℝ)) < ∑ i, cost i := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    linarith only [hbad i]
  norm_num at hlt
  linarith

theorem ten_choice_strict (s cost : Fin 10 → ℝ) (L F : ℝ)
    (hmean : ∑ i, (s i - 64) = 0)
    (hl : 0 ≤ L) (h27 : F ≤ (5/32 + 1/31)*L)
    (herr : (∑ i, (cost i - ideal (s i))) ≤
      10 * (extraRate * F - (3/34)*L))
    (hstrict : 0 < L ∨ ∃ i, s i ≠ 64) :
    ∃ i, cost i < 512 := by
  have h := ten_choice_sum s cost L F hmean hl h27 herr
  by_contra! hbad
  have hlo : (∑ _i : Fin 10, (512 : ℝ)) ≤ ∑ i, cost i :=
    sum_le_sum fun i _ => hbad i
  norm_num at hlo
  rcases hstrict with hp | ⟨i, hi⟩
  · have hvar : 0 ≤ ∑ j, (s j - 64)^2 :=
      sum_nonneg fun j _ => sq_nonneg _
    linarith
  · have hvar : (s i - 64)^2 ≤ ∑ j, (s j - 64)^2 := by
      exact single_le_sum (f := fun j => (s j - 64)^2)
        (fun j _ => sq_nonneg _) (mem_univ i)
    have hpos : 0 < (s i - 64)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    linarith

/-- A finite collection of errors. The exposure of a missing edge
is bounded below, and that of a new edge is bounded above. -/
theorem incidence_sum {α β : Type*} (A : Finset α) (B : Finset β)
    (lost : α → ℝ) (added : β → ℝ) (save : Fin 10 → α → ℝ)
    (pay : Fin 10 → β → ℝ) (s cost : Fin 10 → ℝ)
    (hl : ∀ i ∈ A, 0 ≤ lost i) (ha : ∀ i ∈ B, 0 ≤ added i)
    (hs : ∀ i ∈ A, 2 * (15/34) ≤ ∑ j, save j i)
    (hp : ∀ i ∈ B, (∑ j, pay j i) ≤ 4 + 2 * (18/31)^2)
    (hd : ∀ j, cost j - ideal (s j) ≤
      (∑ i ∈ B, added i * pay j i) - (∑ i ∈ A, lost i * save j i)) :
    (∑ j, (cost j - ideal (s j))) ≤
      10 * (extraRate * (∑ i ∈ B, added i) - (3/34) * (∑ i ∈ A, lost i)) := by
  have hx : (∑ j, ∑ i ∈ B, added i * pay j i) ≤
      (4 + 2 * (18/31)^2) * (∑ i ∈ B, added i) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum, mul_comm (4 + 2 * (18/31 : ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (hp i hi) (ha i hi)
  have hy : 2 * (15/34) * (∑ i ∈ A, lost i) ≤
      (∑ j, ∑ i ∈ A, lost i * save j i) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum, mul_comm (2 * (15/34 : ℝ))]
    exact mul_le_mul_of_nonneg_left (hs i hi) (hl i hi)
  have hz := sum_le_sum (s := univ) (fun j _ => hd j)
  rw [sum_sub_distrib, sum_sub_distrib] at hz
  rw [sum_sub_distrib]
  unfold extraRate
  linarith only [hx, hy, hz]

end Average

end Erdos128Transfer.Pentagon
