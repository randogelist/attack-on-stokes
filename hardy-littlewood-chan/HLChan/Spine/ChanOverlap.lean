import HLChan.Spine.ChanEndpoints

/-!
Cost of pairs of translates with a common entry. The bound includes both
orientations and the full diagonal. The center is kept at every start.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

private theorem abs_finite_sum_le {A : Finset ℕ} {f : ℕ → ℝ} {M : ℝ}
    (h : ∀ i ∈ A, |f i| ≤ M) : |∑ i ∈ A, f i| ≤ (A.card : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ A, M := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Recover the center from the actual truncated sum and its discrepancy.
This avoids any separate asymptotic evaluation of the center. -/
theorem row_uniform_le {s : Finset ℕ} {x : ℕ} (hx : 0 < x)
    {U : ℝ} (hu : 1 ≤ U)
    (hw : ∀ n ∈ Finset.Icc 1 x, |weight s x n| ≤ U)
    (hd : ∀ n ∈ Finset.Icc 1 x, |truncated (cut x) (tupleProduct s n)| ≤ U ∧
        |crossing (cut x) (tupleProduct s n)| ≤ U)
    (hm : |localMain s x| ≤ U)
    (he : |smallError s x| ≤ 2 * U * U * (cut x : ℝ)) :
    ∀ n ∈ Finset.Icc 1 x, |row s x n| ≤ 7 * U ^ 2 := by
  have hx' : 0 < (x : ℝ) := by positivity
  have hu' : 0 ≤ U := zero_le_one.trans hu
  have hz : (cut x : ℝ) ≤ 2 * (x : ℝ) := by
    exact_mod_cast Nat.sqrt_le_self (2 * x)
  let T := ∑ n ∈ Finset.Icc 1 x, weight s x n * truncated (cut x) (tupleProduct s n)
  have ht : |T| ≤ (x : ℝ) * U ^ 2 := by
    have hc : (Finset.Icc 1 x).card = x := by simp [Nat.card_Icc]
    unfold T
    refine (abs_finite_sum_le (M := U ^ 2) ?_).trans_eq (by rw [hc])
    intro n hn
    rw [abs_mul, sq]
    exact mul_le_mul (hw n hn) (hd n hn).1 (abs_nonneg _) hu'
  have he' : |smallError s x| ≤ 4 * (x : ℝ) * U ^ 2 := by
    refine (he.trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq ?_
    ring
  have hm' : |(x : ℝ) * localMain s x| ≤ (x : ℝ) * U ^ 2 := by
    rw [abs_mul, abs_of_pos hx', sq]
    exact mul_le_mul_of_nonneg_left (hm.trans (le_mul_of_one_le_right hu' hu)) hx'.le
  have htM : |totalMain s x| ≤ 6 * (x : ℝ) * U ^ 2 := by
    have heq : totalMain s x = T - smallError s x - (x : ℝ) * localMain s x := by
      unfold totalMain smallError T
      ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans (add_le_add ht he')) hm').trans_eq ?_
    ring
  have hc : |totalMain s x / (x : ℝ)| ≤ 6 * U ^ 2 := by
    rw [abs_div, abs_of_pos hx', div_le_iff₀ hx']
    exact htM.trans_eq (by ring)
  intro n hn
  have hcross : |weight s x n * crossing (cut x) (tupleProduct s n)| ≤ U ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hw n hn) (hd n hn).2 (abs_nonneg _) hu'
  unfold row
  exact ((abs_sub _ _).trans (add_le_add hcross hc)).trans_eq (by ring)

/-- Each partner has the form m = n + h - g for a pair of shifts. -/
private theorem partner_card (s : Finset ℕ) (n x : ℕ) :
    ((Finset.Icc 1 x).filter (fun m => ¬ Disjoint (entries s n) (entries s m))).card ≤
      s.card ^ 2 := by
  let d := fun a : ℕ × ℕ => n + a.1 - a.2
  have hs : (Finset.Icc 1 x).filter (fun m => ¬ Disjoint (entries s n) (entries s m)) ⊆
      (s ×ˢ s).image d := by
    intro m hm
    obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm).2
    obtain ⟨h, hh, he⟩ := Finset.mem_image.mp hy
    obtain ⟨g, hg, ge⟩ := Finset.mem_image.mp hy'
    refine Finset.mem_image.mpr ⟨(h,g), Finset.mem_product.mpr ⟨hh,hg⟩, ?_⟩
    change n + h - g = m
    omega
  exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans_eq
    (by rw [Finset.card_product, sq])

theorem overlap_le {s : Finset ℕ} {x : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ n ∈ Finset.Icc 1 x, |row s x n| ≤ M) :
    |overlap s x| ≤ (x : ℝ) * ((s.card : ℝ) ^ 2 * M ^ 2) := by
  have hc : (Finset.Icc 1 x).card = x := by simp [Nat.card_Icc]
  unfold overlap
  refine (abs_finite_sum_le (M := (s.card : ℝ) ^ 2 * M ^ 2) ?_).trans_eq (by rw [hc])
  intro n hn
  let A := (Finset.Icc 1 x).filter (fun m => ¬ Disjoint (entries s n) (entries s m))
  have he : (∑ m ∈ Finset.Icc 1 x,
        if Disjoint (entries s n) (entries s m) then 0 else row s x n * row s x m) =
      ∑ m ∈ A, row s x n * row s x m := by
    unfold A
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m _
    by_cases h : Disjoint (entries s n) (entries s m) <;> simp [h]
  have ha : (A.card : ℝ) ≤ (s.card : ℝ) ^ 2 := by exact_mod_cast partner_card s n x
  rw [he]
  refine (abs_finite_sum_le (M := M ^ 2) ?_).trans
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  intro m hm
  rw [abs_mul, sq]
  exact mul_le_mul (hr n hn) (hr m (Finset.mem_filter.mp hm).1) (abs_nonneg _) hM

end MasterPackage.HardyLittlewood.ChanEndpoints
