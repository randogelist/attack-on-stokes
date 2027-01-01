import CollatzUniformPrefixBound.Spine.Paths
import Mathlib.Analysis.Real.Pi.Bounds

/-!
For a centered set of successors, remove the two extremes first.
The sum-of-cosines identity bounds their joint weight solely in terms
of their separation. Four successors cost at most 2.63, and a fifth
can occur only when the two outermost terms are both very small.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def weight (D x : ℤ) : ℝ := max 0 (Real.cos (π * (x:ℝ) / (D:ℝ)))

theorem weight_nonneg (D x : ℤ) : 0 ≤ weight D x :=
  le_max_left _ _

theorem weight_le_one (D x : ℤ) : weight D x ≤ 1 :=
  max_le zero_le_one (Real.cos_le_one _)

private theorem packed {D : ℤ} (S : Finset ℤ) (b : ℤ → ℤ)
    (hs : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → 2498 * D ≤ 10000 * |b a - b a'|)
    (L U : ℤ) (hr : ∀ a ∈ S, L ≤ 10000 * b a ∧ 10000 * b a < U)
    (n : ℕ) (hw : U ≤ L + (n : ℤ) * (2498 * D)) : S.card ≤ n := by
  induction n generalizing S L with
  | zero =>
    by_contra hn
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨hl, hu⟩ := hr a ha
    norm_num at hw
    omega
  | succ n ih =>
    by_cases h : S.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S b h
      have hs' : ∀ x ∈ S.erase a, ∀ y ∈ S.erase a, x ≠ y →
          2498 * D ≤ 10000 * |b x - b y| := by
        intro x hx y hy
        exact hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      have hr' : ∀ x ∈ S.erase a,
          L + 2498 * D ≤ 10000 * b x ∧ 10000 * b x < U := by
        intro x hx
        obtain ⟨hne, hx'⟩ := mem_erase.mp hx
        have hd := hs x hx' a ha hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin x hx'))] at hd
        have hl := (hr a ha).1
        exact ⟨by omega, (hr x hx').2⟩
      have hw' : U ≤ L + 2498 * D + (n : ℤ) * (2498 * D) := by
        rw [Nat.cast_succ, add_mul, one_mul] at hw
        omega
      have hh := ih (S := S.erase a) (L := L + 2498 * D) hs' hr' hw'
      rw [card_erase_of_mem ha] at hh
      omega
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _

private theorem cos_cut {x y s c : ℝ} (hx : 0 ≤ x/20000) (hy : x/20000 ≤ y)
    (hs : 0 ≤ s) (hl : s ≤ x/20000 - y^3/6) (hu : 1 - 2*s^2 ≤ c) :
    Real.cos (x/10000) ≤ c := by
  have ht : s ≤ Real.sin (x/20000) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube hx)
    linarith only [hl, pow_le_pow_left₀ hx hy 3]
  rw [show x/10000 = 2*(x/20000) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [hu, pow_le_pow_left₀ hs ht 2]

private def envelope (m : ℕ) := Real.cos (((m:ℝ)*1249) * π / 10000)

private theorem cap_one : envelope (0+1) ≤ 92401/100000 := by
  norm_num [envelope]
  exact cos_cut (x := 1249*π) (y := 1962/10000) (s := 19493/100000) (by positivity)
    (by linarith only [Real.pi_lt_d4]) (by norm_num)
    (by linarith only [Real.pi_gt_d6]) (by norm_num)

private theorem cap_two : envelope (1+1) ≤ 71/100 := by
  norm_num [envelope]
  exact cos_cut (x := 2498*π) (y := 3924/10000) (s := 3823/10000) (by positivity)
    (by linarith only [Real.pi_lt_d4]) (by norm_num)
    (by linarith only [Real.pi_gt_d6]) (by norm_num)

private theorem cap_three : envelope (2+1) ≤ 3849/10000 := by
  norm_num [envelope]
  exact cos_cut (x := 3747*π) (y := 5886/10000) (s := 55458/100000) (by positivity)
    (by linarith only [Real.pi_lt_d4]) (by norm_num)
    (by linarith only [Real.pi_gt_d6]) (by norm_num)

private theorem cap_four : envelope (3+1) ≤ 1/100 := by
  norm_num [envelope]
  exact cos_cut (x := 4996*π) (y := 7848/10000) (s := 7042/10000) (by positivity)
    (by linarith only [Real.pi_lt_d4]) (by norm_num)
    (by linarith only [Real.pi_gt_d6]) (by norm_num)

private theorem pair_weight {D p q : ℤ} (hD : 0 < D)
    (hp : 2*|p| ≤ D) (hq : 2*|q| ≤ D)
    {m : ℕ} (hspan : (m:ℤ)*(2498*D) ≤ 10000*q - 10000*p) :
    weight D p + weight D q ≤ 2 * envelope m := by
  let x := π * (p:ℝ) / (D:ℝ)
  let y := π * (q:ℝ) / (D:ℝ)
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have centered (a : ℤ) (ha : 2*|a| ≤ D) :
      |π * (a:ℝ) / (D:ℝ)| ≤ π/2 := by
    have hr : 2*|(a:ℝ)| ≤ (D:ℝ) := by exact_mod_cast ha
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hd, div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hx : |x| ≤ π/2 := centered p hp
  have hy : |y| ≤ π/2 := centered q hq
  have cn (u : ℝ) (hu : |u| ≤ π/2) : 0 ≤ Real.cos u := by
    obtain ⟨hl, hh⟩ := abs_le.mp hu
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hl], hh⟩
  have hs : (m:ℝ)*(2498*(D:ℝ)) ≤ 10000*(q:ℝ) - 10000*(p:ℝ) := by
    exact_mod_cast hspan
  have hlo : ((m:ℝ)*1249)*π/10000 ≤ (y-x)/2 := by
    unfold y x
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← sub_div, le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hpos : 0 ≤ (y-x)/2 := le_trans (by positivity) hlo
  have hu : (y-x)/2 ≤ π/2 := by
    linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2]
  have hn : 0 ≤ Real.cos ((y-x)/2) := by
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos, hpos], hu⟩
  have hcos : Real.cos ((y-x)/2) ≤ envelope m := by
    unfold envelope
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith only [Real.pi_pos, hu]) hlo
  change max 0 (Real.cos x) + max 0 (Real.cos y) ≤ _
  rw [max_eq_right (cn x hx), max_eq_right (cn y hy)]
  calc
    _ = Real.cos ((x+y)/2 - (y-x)/2) + Real.cos ((x+y)/2 + (y-x)/2) := by
      rw [show (x+y)/2 - (y-x)/2 = x by ring, show (x+y)/2 + (y-x)/2 = y by ring]
    _ = 2 * Real.cos ((x+y)/2) * Real.cos ((y-x)/2) := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    _ ≤ 2 * 1 * Real.cos ((y-x)/2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by norm_num)) hn
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hcos (by norm_num)

private theorem extremes {D : ℤ} (hD : 0 < D) (S : Finset ℤ) (b : ℤ → ℤ)
    (hc : ∀ a ∈ S, 2 * |b a| ≤ D)
    (hs : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → 2498 * D ≤ 10000 * |b a - b a'|)
    (m : ℕ) (hm : S.card = m+2) :
    ∃ T ⊆ S, T.card = m ∧
      (∑ a ∈ S, weight D (b a)) ≤ 2 * envelope (m+1) + ∑ a ∈ T, weight D (b a) := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S b hn
  obtain ⟨c, hc', hmax⟩ := Finset.exists_max_image S b hn
  have hspan : ((m+1:ℕ):ℤ)*(2498*D) ≤ 10000 * b c - 10000 * b a := by
    by_contra hlo
    have hr : ∀ z ∈ S, 10000 * b a ≤ 10000 * b z ∧ 10000 * b z < 10000 * b c + 1 := by
      intro z hz
      have hl := hmin z hz
      have hu := hmax z hz
      constructor <;> omega
    have hh := packed S b hs (10000 * b a) (10000 * b c + 1) hr (m+1) (by omega)
    omega
  have hne : c ≠ a := by
    intro he
    have hp : (0:ℤ) < ((m+1:ℕ):ℤ)*(2498*D) := by positivity
    rw [he] at hspan
    omega
  have hca : c ∈ S.erase a := mem_erase.mpr ⟨hne, hc'⟩
  refine ⟨(S.erase a).erase c, ?_, ?_, ?_⟩
  · exact fun _ hz => mem_of_mem_erase (mem_of_mem_erase hz)
  · rw [card_erase_of_mem hca, card_erase_of_mem ha]
    omega
  · have hpair := pair_weight hD (hc a ha) (hc c hc') hspan
    rw [← add_sum_erase S (fun z => weight D (b z)) ha,
      ← add_sum_erase (S.erase a) (fun z => weight D (b z)) hca, ← add_assoc]
    exact add_le_add hpair le_rfl

/-- A nonzero first residue keeps the first phase away from zero. -/
theorem quarter_weight {D p : ℤ} (hD : 0 < D) (hp : 2*|p| ≤ D)
    (hl : 2498*D ≤ 10000*|p|) : weight D p ≤ 71/100 := by
  have hh : weight D (-p) = weight D p := by
    simp only [weight, Int.cast_neg, mul_neg, neg_div, Real.cos_neg]
  have hw : weight D (-p) + weight D p ≤ 2 * envelope (1+1) := by
    by_cases h : 0 ≤ p
    · exact pair_weight hD (by rw [abs_neg]; exact hp) hp
        (by rw [abs_of_nonneg h] at hl; norm_num; omega)
    · rw [add_comm]
      exact pair_weight hD hp (by rw [abs_neg]; exact hp)
        (by rw [abs_of_neg (lt_of_not_ge h)] at hl; norm_num; omega)
  rw [hh] at hw
  linarith only [hw, cap_two]

theorem tight_fan {D : ℤ} (hD : 0 < D) (S : Finset ℤ) (b : ℤ → ℤ)
    (hc : ∀ a ∈ S, 2 * |b a| ≤ D)
    (hs : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → 2498 * D ≤ 10000 * |b a - b a'|) :
    S.card ≤ 5 ∧ (∑ a ∈ S, weight D (b a)) ≤ 2618/1000 := by
  have hc5 : S.card ≤ 5 := by
    refine packed S b hs (-(5000 * D)) (5001 * D) ?_ 5 ?_
    · intro a ha
      have h := hc a ha
      have hl := neg_abs_le (b a)
      have hu := le_abs_self (b a)
      constructor <;> omega
    · norm_num
      omega
  refine ⟨hc5, ?_⟩
  have crude (T : Finset ℤ) : (∑ a ∈ T, weight D (b a)) ≤ (T.card : ℝ) := by
    calc
      _ ≤ ∑ _a ∈ T, (1:ℝ) := sum_le_sum (fun _ _ => weight_le_one _ _)
      _ = _ := by simp
  have step (T : Finset ℤ) (ht : T ⊆ S) (m : ℕ) (hm : T.card = m+2) :
      ∃ U ⊆ S, U.card = m ∧
        (∑ a ∈ T, weight D (b a)) ≤ 2 * envelope (m+1) + ∑ a ∈ U, weight D (b a) := by
    obtain ⟨U, hu, hcard, hsum⟩ := extremes hD T b
      (fun a ha => hc a (ht ha)) (fun a ha c hc' => hs a (ht ha) c (ht hc')) m hm
    exact ⟨U, fun _ hz => ht (hu hz), hcard, hsum⟩
  have hid : S ⊆ S := fun _ hz => hz
  have hcase : S.card ≤ 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases hcase with h|h|h|h
  · have hu : (S.card:ℝ) ≤ 2 := by exact_mod_cast h
    linarith only [crude S, hu]
  · obtain ⟨T, _, ht, hw⟩ := step S hid 1 h
    have hu := crude T
    rw [ht, Nat.cast_one] at hu
    linarith only [hu, hw, cap_two]
  · obtain ⟨T, ht, ht', hw⟩ := step S hid 2 h
    obtain ⟨U, _, hu, hw'⟩ := step T ht 0 ht'
    have hh := crude U
    rw [hu, Nat.cast_zero] at hh
    linarith only [hh, hw, hw', cap_one, cap_three]
  · obtain ⟨T, ht, ht', hw⟩ := step S hid 3 h
    obtain ⟨U, _, hu, hw'⟩ := step T ht 1 ht'
    have hh := crude U
    rw [hu, Nat.cast_one] at hh
    linarith only [hh, hw, hw', cap_two, cap_four]

theorem fan_bound {D : ℤ} (hD : 0 < D) (S : Finset ℤ) (b : ℤ → ℤ)
    (hc : ∀ a ∈ S, 2 * |b a| ≤ D)
    (hs : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → 2498 * D ≤ 10000 * |b a - b a'|) :
    S.card ≤ 5 ∧ (∑ a ∈ S, weight D (b a)) ≤ 263/100 := by
  obtain ⟨hc',hw⟩ := tight_fan hD S b hc hs
  exact ⟨hc',hw.trans (by norm_num)⟩

def toll (c : ℕ) : ℝ := if c = 1 then 2618/1000 else 4

def cost (c : ℕ) : ℝ := if c = 1 then 263/100 else 4

private theorem prefix_sum {g d : ℕ} (h : g ≤ d) :
    (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w k)) =
      (4 : ℝ)^d * (663/200)^g := by
  induction g generalizing d with
  | zero =>
    norm_num [Word, Fintype.card_fun, pow_mul]
  | succ g ih =>
    cases d with
    | zero => omega
    | succ d =>
      calc
        _ = (663/50 : ℝ) * (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w k)) := by
          rw [Nat.mul_succ 2 d]
          refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
            ∏ k ∈ range (g+1), cost (pc w k))).trans ?_
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro w _
          simp only [prod_range_succ', pc_head, pc_tail, Bool.toNat_false, Bool.toNat_true,
            Nat.zero_add, Nat.add_zero, show (1 : ℕ) + 1 = 2 by rfl,
            show cost 0 = 4 by norm_num [cost],
            show cost 1 = 263/100 by norm_num [cost],
            show cost 2 = 4 by norm_num [cost]]
          ring
        _ = _ := by
          rw [ih (show g ≤ d by omega), pow_succ, pow_succ]
          ring

theorem suffix_sum {g d : ℕ} (h : g+1 ≤ d) :
    (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w (k+1))) =
      (4 : ℝ)^d * (663/200)^g := by
  cases d with
  | zero => omega
  | succ d =>
    calc
      _ = 4 * (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w k)) := by
        rw [Nat.mul_succ 2 d]
        refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
          ∏ k ∈ range g, cost (pc w (k+1)))).trans ?_
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro w _
        simp only [pc_tail]
        ring
      _ = _ := by
        rw [prefix_sum (show g ≤ d by omega), pow_succ]
        ring

/-- Skip the pairs before the first full four-way lift. -/
theorem later_sum {g d : ℕ} (h : g+1 ≤ d) (hg : 2 ≤ g) :
    (∑ w : Word (2*d), ∏ k ∈ range (g-2), cost (pc w (2+k+1))) =
      (4 : ℝ)^d * (663/200)^(g-2) := by
  have shift (j n a : ℕ) (hl : a+j ≤ n) :
      (∑ w : Word (2*n), ∏ k ∈ range a, cost (pc w (j+k))) =
        (4 : ℝ)^n * (663/200)^a := by
    induction j generalizing n with
    | zero => simpa only [Nat.zero_add] using prefix_sum (g := a) (d := n) (by omega)
    | succ j ih =>
      cases n with
      | zero => omega
      | succ n =>
        calc
          _ = 4 * (∑ w : Word (2*n), ∏ k ∈ range a, cost (pc w (j+k))) := by
            rw [Nat.mul_succ 2 n]
            refine (sum_pairs (2*n) (fun w : Word (2*n+2) =>
              ∏ k ∈ range a, cost (pc w (j+1+k)))).trans ?_
            rw [mul_sum]
            refine sum_congr rfl ?_
            intro w _
            simp only [show ∀ k : ℕ, j+1+k = j+k+1 by intro k; omega, pc_tail]
            ring
          _ = _ := by rw [ih n (by omega), pow_succ]; ring
  have he (k : ℕ) : 2+k+1 = 3+k := by omega
  simp only [he]
  exact shift 3 d (g-2) (by omega)

end CollatzDeltaOne.Positive.TowardOne.Fan
end
