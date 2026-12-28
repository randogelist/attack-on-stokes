import RoyalCourtWOB.PrimeReal.Spine.Separation
import RoyalCourtWOB.PrimeReal.Spine.BX31

/-! Equation (52). The state stores the last marker and the product
of all denominators up to and including that marker. -/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
open scoped Classical

private theorem root_two {r : ℕ} (h : Root r) : 2 ≤ r :=
  le_trans (show 2 ≤ (2 : ℕ)^20 by norm_num) h.1.le

private theorem later_marker {C : Set ℕ} (unb : ∀ m : ℕ, ∃ t ∈ C, m < t)
    (n r d : ℕ) (hr : 2 ≤ r) (hd : 0 < d) :
    ∃ t ∈ C, r < t ∧ weight t ≤ weight r / 4 ∧
      (d : ℚ) * weight t * (2 : ℚ)^(n+4) ≤ 1 := by
  have hp := weight_pos hr
  have he : 0 < min (weight r / 4) (1 / ((d : ℚ) * 2^(n+4))) :=
    lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := BX31_cap_small he
  obtain ⟨t, ht, hmt⟩ := unb (max r N)
  have hrt : r < t := lt_of_le_of_lt (le_max_left _ _) hmt
  have hNt : N < t := lt_of_le_of_lt (le_max_right _ _) hmt
  cases t with
  | zero => omega
  | succ k =>
    have hw : weight (k+1) ≤ min (weight r / 4) (1 / ((d : ℚ) * 2^(n+4))) :=
      calc
        _ ≤ tailCap k - tailCap (k+1) := weight_step (by omega)
        _ ≤ tailCap k := sub_le_self _ (tailCap_nonneg _)
        _ ≤ _ := (hN k (by omega)).le
    refine ⟨k+1, ht, hrt, le_trans hw (min_le_left _ _), ?_⟩
    calc
      _ = weight (k+1) * ((d : ℚ) * 2^(n+4)) := by ring
      _ ≤ 1 := (le_div_iff₀ (show 0 < (d : ℚ) * 2^(n+4) by positivity)).mp
        (le_trans hw (min_le_right _ _))

/-- Select the least initial candidate and then the least later candidate
meeting the two rational tests. Unboundedness is only needed for the search. -/
theorem BX32_markers (C : Set ℕ) (roots : ∀ r ∈ C, Root r)
    (unb : ∀ m : ℕ, ∃ t ∈ C, m < t) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, s n ∈ C) ∧ MarkerGap (weight ∘ s) ∧
      Fast (weight ∘ s) (commonDen (weight ∘ s)) := by
  have start : ∃ r, r ∈ C := by
    obtain ⟨r, hr, _⟩ := unb 0
    exact ⟨r, hr⟩
  let S := {r : ℕ // r ∈ C} × {d : ℕ // 0 < d}
  let init : S :=
    (⟨Nat.find start, Nat.find_spec start⟩,
      ⟨(weight (Nat.find start)).den, (weight (Nat.find start)).den_pos⟩)
  have search (n : ℕ) (x : S) :=
    later_marker unb n x.1.val x.2.val (root_two (roots _ x.1.property)) x.2.property
  let step (n : ℕ) (x : S) : S :=
    (⟨Nat.find (search n x), (Nat.find_spec (search n x)).1⟩,
      ⟨x.2.val * (weight (Nat.find (search n x))).den,
        Nat.mul_pos x.2.property (weight (Nat.find (search n x))).den_pos⟩)
  let run : ℕ → S := Nat.rec (motive := fun _ => S) init step
  let s (n : ℕ) := (run n).1.val
  let d (n : ℕ) := (run n).2.val
  have mem (n : ℕ) : s n ∈ C := (run n).1.property
  have spec (n : ℕ) : s n < s (n+1) ∧ weight (s (n+1)) ≤ weight (s n) / 4 ∧
      (d n : ℚ) * weight (s (n+1)) * (2 : ℚ)^(n+4) ≤ 1 :=
    (Nat.find_spec (search n (run n))).2
  have den (n : ℕ) : commonDen (weight ∘ s) n = d n := by
    induction n with
    | zero =>
      change (∏ i ∈ Finset.range (0+1), (weight (s i)).den) = (weight (s 0)).den
      rw [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    | succ n ih =>
      change commonDen (weight ∘ s) (n+1) = d n * (weight (s (n+1))).den
      rw [← ih]
      unfold commonDen
      rw [Finset.prod_range_succ]
  refine ⟨s, strictMono_nat_of_lt_succ (fun n => (spec n).1), mem, ?_, ?_⟩
  · exact ⟨fun n => weight_pos (root_two (roots _ (mem n))), fun n => (spec n).2.1⟩
  · intro n
    rw [den n]
    change (d n : ℝ) * (weight (s (n+1)) : ℝ) * (2 : ℝ)^(n+4) ≤ 1
    exact_mod_cast (spec n).2.2

end RoyalCourtWOB.PrimeReal
