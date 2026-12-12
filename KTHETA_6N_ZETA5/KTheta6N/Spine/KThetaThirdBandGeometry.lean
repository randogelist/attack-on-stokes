import KTheta6N.Spine.KThetaHighBandArithmetic

/-!
Exact finite geometry of the third high-prime band. Candidate proofs for
external Lean 4.33.0; no local compilation or audit was run. These elementary
counting statements do not imply a p-adic determinant bound on their own.
-/

open Finset
namespace KTheta.ThirdBandGeometry

/-- The distance from the top retained pole to p is less than p/2. -/
theorem offset_below_half (n p : ℕ) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) :
    2*(8*n-p) < p := by
  omega

/-- In the third band, all retained poles above p form one exact interval. -/
theorem high_poles_eq_interval (n p : ℕ) (h16 : 16*n < 3*p) :
    (Family.poles n).filter (fun a => p < a) = Icc (p+1) (8*n) := by
  ext a
  simp only [Finset.mem_filter, Family.poles, Finset.mem_Icc]
  omega

/-- The number of retained poles strictly above p is exactly 8n-p. -/
theorem high_poles_card (n p : ℕ) (h16 : 16*n < 3*p) :
    ((Family.poles n).filter (fun a => p < a)).card = 8*n-p := by
  rw [high_poles_eq_interval n p h16, Nat.card_Icc]
  omega

/-- Each offset up to 8n-p indexes one high pole and its low complementary
pole. The complementary index is retained even when s itself is not. -/
theorem offset_poles (n p s : ℕ) (h16 : 16*n < 3*p)
    (h8 : p ≤ 8*n) (hs : s ∈ Icc 1 (8*n-p)) :
    p+s ∈ Family.poles n ∧ p-s ∈ Family.poles n := by
  have hs' := Finset.mem_Icc.mp hs
  simp only [Family.poles, Finset.mem_Icc]
  omega

/-- The offset itself is retained precisely in the unprotected case s>n. -/
theorem offset_mem_poles_iff (n p s : ℕ) (h16 : 16*n < 3*p)
    (h8 : p ≤ 8*n) (hs : s ∈ Icc 1 (8*n-p)) :
    s ∈ Family.poles n ↔ n < s := by
  have hs' := Finset.mem_Icc.mp hs
  simp only [Family.poles, Finset.mem_Icc]
  omega

/-- Every high retained pole has exactly one offset in the displayed range. -/
theorem high_pole_unique_offset (n p a : ℕ) (ha : a ∈ Family.poles n)
    (hp : p < a) : ∃! s : ℕ, s ∈ Icc 1 (8*n-p) ∧ a = p+s := by
  have ha' := Finset.mem_Icc.mp ha
  refine ⟨a-p, ⟨?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_Icc]
    omega
  · omega
  · intro s hs
    omega

/-- For each high offset, its low complementary index lies strictly above
s and strictly below p, and no offset is the midpoint p/2. -/
theorem offset_order (n p s : ℕ) (h16 : 16*n < 3*p)
    (h8 : p ≤ 8*n) (hs : s ∈ Icc 1 (8*n-p)) :
    2*s < p ∧ s < p-s ∧ p-s < p ∧ p < p+s := by
  have hs' := Finset.mem_Icc.mp hs
  omega

/-- Protected offsets are exactly the first min(n,8n-p) integers. -/
theorem protected_offsets_card (n p : ℕ) :
    ((Icc 1 (8*n-p)).filter (fun s => s ≤ n)).card = min n (8*n-p) := by
  have heq : (Icc 1 (8*n-p)).filter (fun s => s ≤ n) =
      Icc 1 (min n (8*n-p)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    tauto
  rw [heq, Nat.card_Icc]
  omega

/-- Unprotected offsets are the remainder after the first n. -/
theorem unprotected_offsets_card (n p : ℕ) :
    ((Icc 1 (8*n-p)).filter (fun s => n < s)).card = 8*n-p-n := by
  have heq : (Icc 1 (8*n-p)).filter (fun s => n < s) =
      Icc (n+1) (8*n-p) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [heq, Nat.card_Icc]
  omega

end KTheta.ThirdBandGeometry
