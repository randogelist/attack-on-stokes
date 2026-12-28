import Upper
import ShellBounds

/-! A signed expansion in the critical basis. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606
variable {N k l m : ℕ}

theorem mix_bounds (hk : k ∈ Icc 1 N) (hl : l ∈ Icc 1 N) (hm : m ∈ Icc 1 N) :
    9/20 ≤ mix N k l m ∧ mix N k l m ≤ 54 := by
  have ord {a b c} (ha : a ∈ Icc 1 N) (_hb : b ∈ Icc 1 N) (hc : c ∈ Icc 1 N)
      (hab : a ≤ b) (hbc : b ≤ c) :
      9/20 ≤ mix N a b c ∧ mix N a b c ≤ 54 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact ⟨mix_ordered_lower h1 h2 hab hbc,
      ordered_upper T_lower (complete_lower h2) h1 hab hbc (mem_Icc.mp hc).2⟩
  rcases le_total k l with h|h
  · rcases le_total l m with g|g
    · exact ord hk hl hm h g
    rw [mix23 N k m l]
    rcases le_total k m with j|j
    · exact ord hk hm hl j g
    rw [mix12 N m k l]
    exact ord hm hk hl j h
  · rw [mix12 N l k m]
    rcases le_total k m with g|g
    · exact ord hl hk hm h g
    rw [mix23 N l m k]
    rcases le_total l m with j|j
    · exact ord hl hm hk j g
    rw [mix12 N m l k]
    exact ord hm hl hk j h


def drops (x : ℕ → ℝ) (i : ℕ) := max (diff x i) 0
def rises (x : ℕ → ℝ) (i : ℕ) := max (-diff x i) 0
def totalDrops (N : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Icc 1 N, drops x i
def totalRises (N : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Icc 1 N, rises x i

theorem signed_lower {a b c d e f V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hl : 9/20 ≤ V) (hu : V ≤ 54) :
    9/20*(a*b*c) - 54*(d*b*c+a*e*c+a*b*f+d*e*f) ≤
    (a-d)*((b-e)*((c-f)*V)) := by
  have hpos : 0 ≤ V := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ a*b*c by positivity)
  have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ d*b*c+a*e*c+a*b*f+d*e*f by positivity)
  have h3 : 0 ≤ V*(d*e*c+d*b*f+a*e*f) := by positivity
  linarith only [h1,h2,h3]

theorem signed_terms (x : ℕ → ℝ)
    (hk : k ∈ Icc 1 N) (hl : l ∈ Icc 1 N) (hm : m ∈ Icc 1 N) :
    9/20*(drops x k*drops x l*drops x m) -
    54*(rises x k*drops x l*drops x m + drops x k*rises x l*drops x m +
        drops x k*drops x l*rises x m + rises x k*rises x l*rises x m) ≤
    diff x k * (diff x l * (diff x m * mix N k l m)) := by
  have hd (i) : 0 ≤ drops x i := le_max_right _ _
  have hu (i) : 0 ≤ rises x i := le_max_right _ _
  have he (i) : drops x i - rises x i = diff x i := by
    unfold drops rises; rcases le_total (diff x i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  have p := mix_bounds hk hl hm
  simpa only [he] using signed_lower (hd k) (hd l) (hd m) (hu k) (hu l) (hu m) p.1 p.2

/-- The signed estimate holds without any monotonicity or nonnegativity premise. -/
theorem variation_bound (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0) :
    3/20 * totalDrops N x ^ 3 -
       18 * (3 * totalDrops N x ^ 2 * totalRises N x + totalRises N x ^ 3)
      ≤ 2 * A N x * E3 N x - C N x := by
  have cmp := sum_le_sum (s := Icc 1 N) (fun _ hk =>
    sum_le_sum (s := Icc 1 N) (fun _ hl =>
      sum_le_sum (s := Icc 1 N) (fun _ hm => signed_terms x hk hl hm)))
  have he := eval_mix cut
  simp only [wt,lin,mul_sum] at he
  rw [he] at cmp
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at cmp
  unfold totalDrops totalRises
  linarith only [cmp]

theorem totalRises_nonneg (N) (x : ℕ → ℝ) : 0 ≤ totalRises N x :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem variation_remainder (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0)
    (cond : 400 * totalRises N x ≤ totalDrops N x) :
    (1/100:ℝ) * totalDrops N x ^ 3 ≤ 2 * A N x * E3 N x - C N x := by
  apply le_trans _ (variation_bound N x cut)
  have hp : 0 ≤ totalDrops N x := sum_nonneg fun _ _ => le_max_right _ _
  have hn := totalRises_nonneg N x
  have hh : totalRises N x ≤ totalDrops N x / 400 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hh (sq_nonneg (totalDrops N x))
  have h2 := pow_le_pow_left₀ hn hh 3
  linarith only [h1,h2,pow_nonneg hp 3]

theorem critical_variation (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0)
    (cond : 400 * totalRises N x ≤ totalDrops N x) :
    C N x ≤ 2 * A N x * E3 N x := by
  have hp : 0 ≤ totalDrops N x := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [variation_remainder N x cut cond,pow_nonneg hp 3]

end Peng.Critical
