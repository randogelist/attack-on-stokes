import SupportGroup

/-! Payment of a finite group cover. All sums here are over the actual
positive support. Indices may be arbitrarily large. -/
noncomputable section
namespace Peng.Support
open Finset

def pair (z : ℕ → ℝ) (b d : ℕ) :=
  if b < d ∧ d ≤ 4*b then z b ^ 2 * z d else 0

def credit (S : Finset ℕ) (z : ℕ → ℝ) (b : ℕ) :=
  z b^3 + (20/111) * (∑ d ∈ S, pair z b d)

def outgoing (G : Finset ℕ) (g : ℕ → ℝ) (q : ℝ) :=
  ∑ j ∈ G, 4*g j ^ 3 / ((535/1000:ℝ)^2 * q^2)

def incoming (S : Finset ℕ) (q : ℕ → ℝ) (b : ℕ) :=
  ∑ a ∈ S, if 14*a < b then q a else 0

/-- A witness supplies disjoint groups for each step, the charges on the
groups, and a price for the step. The last two fields are the numerical
budget conditions to establish by the rank and path argument. -/
structure Plan (S : Finset ℕ) (w : ℕ → ℕ → ℝ) where
  G : ℕ → Finset ℕ
  B : ℕ → ℕ → Finset ℕ
  g : ℕ → ℕ → ℝ
  q : ℕ → ℝ
  sub : ∀ a ∈ S, ∀ j ∈ G a, B a j ⊆ S
  sep : ∀ a ∈ S, ∀ j ∈ G a, ∀ b ∈ B a j, 14*a < b
  width : ∀ a ∈ S, ∀ j ∈ G a, ∀ b ∈ B a j, ∀ d ∈ B a j, d ≤ 4*b
  uniq : ∀ a ∈ S, ∀ i ∈ G a, ∀ j ∈ G a, ∀ b ∈ B a i, b ∈ B a j → i = j
  gn : ∀ a ∈ S, ∀ j ∈ G a, 0 ≤ g a j
  qp : ∀ a ∈ S, ∀ j ∈ G a, 0 < q a
  qn : ∀ a ∈ S, 0 ≤ q a
  charges : ∀ a ∈ S, ∀ b ∈ S, w a b = ∑ j ∈ G a, if b ∈ B a j then g a j else 0
  capacity : ∀ b ∈ S, incoming S q b ≤ 333/100
  balance : ∀ b ∈ S, outgoing (G b) (g b) (q b) + incoming S q b ≤ 333/100

variable {S : Finset ℕ} {w : ℕ → ℕ → ℝ} {z : ℕ → ℝ}

theorem pair_nn (hz : ∀ i, 0 ≤ z i) (b d) : 0 ≤ pair z b d := by
  unfold pair
  split
  · exact mul_nonneg (sq_nonneg _) (hz d)
  · exact le_rfl

theorem credit_nn (hz : ∀ i, 0 ≤ z i) (b) : 0 ≤ credit S z b :=
  add_nonneg (pow_nonneg (hz _) _) (mul_nonneg (by norm_num)
    (sum_nonneg fun d _ => pair_nn hz b d))

theorem one_group (p : Plan S w) (hz : ∀ i, 0 ≤ z i)
    {a j} (ha : a ∈ S) (hj : j ∈ p.G a) :
    3*p.g a j*z a*(∑ b ∈ p.B a j, z b ^ 2) ≤
    4*p.g a j^3/((535/1000:ℝ)^2*p.q a^2)*z a^3 +
    ∑ b ∈ p.B a j, p.q a * credit S z b := by
  apply (group_cost _ z hz _ _ _ (p.gn a ha j hj) (p.qp a ha j hj) (hz a)).trans
  apply add_le_add le_rfl
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.qn _ ha)
  simp only [credit,sum_add_distrib,← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum; intro b hb
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := pair z b)
    (p.sub a ha j hj) (fun d _ _ => pair_nn hz b d))
  apply sum_le_sum; intro d hd
  simp [pair,p.width a ha j hj b hb d hd]

theorem total_credit (p : Plan S w) (hz : ∀ i, 0 ≤ z i)
    {a} (ha : a ∈ S) :
    (∑ j ∈ p.G a, ∑ b ∈ p.B a j, p.q a * credit S z b) ≤
      ∑ b ∈ S, (if 14*a < b then p.q a else 0) * credit S z b := by
  have he (j) (hj : j ∈ p.G a) :
      (∑ b ∈ p.B a j, p.q a * credit S z b) =
      ∑ b ∈ S, if b ∈ p.B a j then p.q a * credit S z b else 0 := by
    rw [← sum_filter]
    congr 1
    ext b
    simp only [mem_filter]
    exact ⟨fun h => ⟨p.sub a ha j hj h,h⟩,fun h => h.2⟩
  rw [sum_congr rfl he, sum_comm]
  apply sum_le_sum
  intro b _
  by_cases h : ∃ j ∈ p.G a, b ∈ p.B a j
  · obtain ⟨j,hj,hb⟩ := h
    rw [sum_eq_single_of_mem j hj,if_pos hb,if_pos (p.sep a ha j hj b hb)]
    intro i hi hne
    exact if_neg (fun hi' => hne (p.uniq a ha i hi j hj b hi' hb))
  · have hh (j) (hj : j ∈ p.G a) : b ∉ p.B a j := fun hb => h ⟨j,hj,hb⟩
    rw [sum_eq_zero (fun j hj => if_neg (hh j hj))]
    apply mul_nonneg _ (credit_nn hz b)
    split; exact p.qn a ha; exact le_rfl

theorem step_payment (p : Plan S w) (hz : ∀ i, 0 ≤ z i)
    {a} (ha : a ∈ S) :
    3 * (∑ b ∈ S, w a b * z a * z b^2) ≤
    outgoing (p.G a) (p.g a) (p.q a) * z a^3 +
    ∑ b ∈ S, (if 14*a < b then p.q a else 0)*credit S z b := by
  have cmp := sum_le_sum (s := p.G a) (fun _ hj => one_group p hz ha hj)
  rw [sum_add_distrib,← sum_mul] at cmp
  refine le_trans (le_of_eq ?_) (cmp.trans (add_le_add le_rfl (total_credit p hz ha)))
  rw [mul_sum]
  have he (b) (hb : b ∈ S) :
      3 * (w a b * z a * z b^2) =
      ∑ j ∈ p.G a, if b ∈ p.B a j then 3*p.g a j*z a*z b^2 else 0 := by
    rw [p.charges a ha b hb, sum_mul,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  rw [sum_congr rfl he, sum_comm]
  apply sum_congr rfl; intro j hj
  rw [← sum_filter,mul_sum]
  have eq : S.filter (fun b => b ∈ p.B a j) = p.B a j := by
    ext b
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨p.sub a ha j hj h,h⟩⟩
  rw [eq]

theorem payment (p : Plan S w) (hz : ∀ i, 0 ≤ z i) :
    (∑ a ∈ S, ∑ b ∈ S, w a b * z a * z b^2) ≤
    111/100 * (∑ b ∈ S, z b^3) + 1/5 * (∑ b ∈ S, ∑ d ∈ S, pair z b d) := by
  have h := sum_le_sum (s := S) (fun _ ha => step_payment p hz ha)
  rw [← mul_sum, sum_add_distrib, sum_comm (f := fun a b =>
    (if 14*a < b then p.q a else 0)*credit S z b)] at h
  have e (b) : (∑ a ∈ S, (if 14*a < b then p.q a else 0)*credit S z b) =
      incoming S p.q b * credit S z b := by rw [← sum_mul]; rfl
  simp only [e] at h
  rw [← sum_add_distrib] at h
  have j : (∑ b ∈ S, (outgoing (p.G b) (p.g b) (p.q b)*z b^3 +
      incoming S p.q b * credit S z b)) ≤
      ∑ b ∈ S, (333/100*z b^3 + 3/5*(∑ d ∈ S, pair z b d)) := by
    apply sum_le_sum
    intro b hb
    have d := sum_nonneg (s := S) (fun d _ => pair_nn hz b d)
    unfold credit
    linarith only [mul_le_mul_of_nonneg_right (p.balance b hb) (pow_nonneg (hz b) 3),
      mul_le_mul_of_nonneg_right (p.capacity b hb) d]
  have u := h.trans j
  rw [sum_add_distrib,← mul_sum,← mul_sum] at u
  linarith only [u]

end Peng.Support
