import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-!
The inclusive count at 2k splits into odd successes and doubles of
successes through k. Each step between consecutive even endpoints
therefore charges exactly one possible odd start.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Finset Inverse
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Odd successes through the even endpoint 2k. -/
def oddHits (k : ℕ) : Finset ℕ :=
  (hits (2*k)).filter fun x => x % 2 = 1

theorem mem_oddHits (k x : ℕ) :
    x ∈ oddHits k ↔ x ≤ 2*k ∧ hit x ∧ x % 2 = 1 := by
  rw [oddHits, mem_filter, mem_hits, and_assoc]

private theorem double_hit (n : ℕ) : hit (2*n) ↔ hit n := by
  rw [← hit_step (2*n), CollatzAP.h_double]

/-- The project count excludes its cutoff, hence the two successors. -/
theorem odd_count (k : ℕ) :
    (oddHits k).card + DensityCounts.count hit (k+1) =
      DensityCounts.count hit (2*k+1) := by
  let f (n : ℕ) := 2*n
  have hi : Set.InjOn f (↑(hits k) : Set ℕ) := by
    intro x _ y _ he
    change 2*x = 2*y at he
    omega
  have hd : Disjoint (oddHits k) ((hits k).image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    have ho := ((mem_oddHits k _).mp hx).2.2
    change (2*y) % 2 = 1 at ho
    omega
  have he : hits (2*k) = oddHits k ∪ (hits k).image f := by
    ext x
    rw [mem_hits, mem_union, mem_oddHits, mem_image]
    constructor
    · rintro ⟨hx,hh⟩
      by_cases ho : x % 2 = 1
      · exact Or.inl ⟨hx,hh,ho⟩
      have hx' : 2*(x/2) = x := by omega
      refine Or.inr ⟨x/2, (mem_hits k _).mpr ⟨by omega, ?_⟩, hx'⟩
      exact (double_hit (x/2)).mp (by rw [hx']; exact hh)
    · rintro (⟨hx,hh,_⟩ | ⟨y,hy,rfl⟩)
      · exact ⟨hx,hh⟩
      obtain ⟨hy',hh⟩ := (mem_hits k y).mp hy
      exact ⟨Nat.mul_le_mul_left 2 hy', (double_hit y).mpr hh⟩
  rw [← hits_count k, ← hits_count (2*k), he, card_union_of_disjoint hd,
    card_image_of_injOn hi]

theorem oddShare_mul {k : ℕ} (hk : 0 < k) :
    (k:ℝ) * oddShare k = ((oddHits k).card:ℝ) / 2 := by
  have hc : (DensityCounts.count hit (2*k+1):ℝ) =
      ((oddHits k).card:ℝ) + (DensityCounts.count hit (k+1):ℝ) := by
    exact_mod_cast (odd_count k).symm
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold oddShare share
  rw [hc, Nat.cast_mul, Nat.cast_ofNat]
  field_simp <;> ring

private theorem odd_next (k : ℕ) :
    (oddHits (k+2)).card =
      (oddHits (k+1)).card + (if hit (2*k+3) then 1 else 0) := by
  by_cases hh : hit (2*k+3)
  · have he : oddHits (k+2) = insert (2*k+3) (oddHits (k+1)) := by
      ext x
      rw [mem_oddHits, mem_insert, mem_oddHits]
      constructor
      · rintro ⟨hx,hs,ho⟩
        by_cases he : x = 2*k+3
        · exact Or.inl he
        · exact Or.inr ⟨by omega,hs,ho⟩
      · rintro (rfl | ⟨hx,hs,ho⟩)
        · exact ⟨by omega,hh,by omega⟩
        · exact ⟨by omega,hs,ho⟩
    have hn : 2*k+3 ∉ oddHits (k+1) := by
      intro hx
      have := ((mem_oddHits _ _).mp hx).1
      omega
    rw [if_pos hh, he, card_insert_of_notMem hn]
  · have he : oddHits (k+2) = oddHits (k+1) := by
      ext x
      rw [mem_oddHits, mem_oddHits]
      constructor
      · rintro ⟨hx,hs,ho⟩
        have hne : x ≠ 2*k+3 := fun e => hh (e ▸ hs)
        exact ⟨by omega,hs,ho⟩
      · rintro ⟨hx,hs,ho⟩
        exact ⟨by omega,hs,ho⟩
    simp only [if_neg hh, he, Nat.add_zero]

/-- Round the denominator of a successful odd start down by one. -/
theorem term_eq (k : ℕ) :
    term k = if hit (2*k+3) then 1 / (2*((k:ℝ)+1)) else 0 := by
  have ha := oddShare_mul (show 0 < k+1 by omega)
  have hb := oddShare_mul (show 0 < k+2 by omega)
  rw [Nat.cast_add, Nat.cast_one] at ha
  rw [Nat.cast_add, Nat.cast_ofNat] at hb
  rw [increment, hb, ha, odd_next, Nat.cast_add]
  by_cases h : hit (2*k+3)
  · simp only [if_pos h, Nat.cast_one]
    field_simp <;> ring
  · simp only [if_neg h, Nat.cast_zero, add_zero, sub_self, zero_div]

theorem term_nonneg (k : ℕ) : 0 ≤ term k := by
  rw [term_eq]
  split <;> positivity

/-- Each selected start belongs to a different summand of the window. -/
theorem starts_le_window (t : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, hit x ∧ x % 2 = 1 ∧ 2*(left t+1) < x ∧ x ≤ 2*(right t+1)) :
    reciprocal S ≤ window t := by
  let f (x : ℕ) := x/2 - 1
  have hex (x : ℕ) (hx : x ∈ S) : x = 2*f x+3 := by
    obtain ⟨_,ho,hl,_⟩ := hS x hx
    unfold f
    omega
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy he
    calc
      x = 2*f x+3 := hex x hx
      _ = 2*f y+3 := by rw [he]
      _ = y := (hex y hy).symm
  have hsub : S.image f ⊆ Ico (left t) (right t) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨_,ho,hl,hr⟩ := hS x hx
    apply mem_Ico.mpr
    unfold f
    constructor <;> omega
  calc
    reciprocal S ≤ ∑ x ∈ S, term (f x) := by
      unfold reciprocal
      refine sum_le_sum ?_
      intro x hx
      have hh : hit (2*f x+3) := by
        rw [← hex x hx]
        exact (hS x hx).1
      have hle : 2*(f x+1) ≤ x := by
        have := hex x hx
        omega
      rw [term_eq, if_pos hh, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
    _ = ∑ k ∈ S.image f, term k := (sum_image hi).symm
    _ ≤ window t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => term_nonneg k)

#print axioms odd_count
#print axioms term_eq
#print axioms starts_le_window

end CollatzDeltaOne.PrimeTransfer.Prices
end
