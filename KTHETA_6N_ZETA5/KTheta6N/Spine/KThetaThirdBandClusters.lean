import KTheta6N.Spine.KThetaThirdBandGeometry

/-!
Concrete nonzero square-class clusters in the third high-prime band.
These are proof candidates for the external Lean compiler and axiom audit.
They isolate finite pole geometry, not a high-band determinant estimate.
-/

open Finset
namespace KTheta.ThirdBandClusters

/-- Representatives in [p,2p) reduce by one copy of p. -/
theorem mod_of_one_subtraction (p a : ℕ) (hlo : p ≤ a) (hhi : a < 2*p) :
    a % p = a-p := by
  rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega : a-p < p)]

/-- For a positive offset below the collision cutoff, an index no larger
than 8n lies in its signed residue class exactly at the three obvious
integer representatives. The last possible representative 2p-s lies
strictly above 8n in this band. -/
theorem signed_residue_iff (n p s a : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (ha : a ∈ Family.poles n) :
    (a % p = s ∨ (a+s) % p = 0) ↔
      (a=s ∨ a=p-s ∨ a=p+s) := by
  have hs' := Finset.mem_Icc.mp hs
  have ha' := Finset.mem_Icc.mp ha
  have hslt : 2*s < p := (ThirdBandGeometry.offset_order n p s h16 h8 hs).1
  have hp : 0 < p := by omega
  have halt : a < 2*p := by omega
  have haslt : a+s < 2*p := by omega
  constructor
  · intro h
    rcases h with hpos | hneg
    · by_cases hap : a < p
      · have hm : a % p = a := Nat.mod_eq_of_lt hap
        rw [hm] at hpos
        exact Or.inl hpos
      · have hm : a % p = a-p := mod_of_one_subtraction p a (by omega) halt
        rw [hm] at hpos
        exact Or.inr (Or.inr (by omega))
    · by_cases has : a+s < p
      · have hm : (a+s) % p = a+s := Nat.mod_eq_of_lt has
        rw [hm] at hneg
        omega
      · have hm : (a+s) % p = a+s-p :=
          mod_of_one_subtraction p (a+s) (by omega) haslt
        rw [hm] at hneg
        exact Or.inr (Or.inl (by omega))
  · intro h
    rcases h with h | h | h
    · left
      rw [h, Nat.mod_eq_of_lt (by omega : s < p)]
    · right
      have he : a+s=p := by omega
      rw [he, Nat.mod_self]
    · left
      have he : a = p+s := h
      rw [he, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt (by omega : s < p)]
      simp [Nat.mod_eq_of_lt (show s < p by omega)]

/-- The actual poles in the signed class of the high pole p+s. -/
def cluster (n p s : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => a % p = s ∨ (a+s) % p = 0)

/-- The complete cluster consists of p−s and p+s, with s included exactly
when the low pole is retained. -/
theorem cluster_eq (n p s : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) :
    cluster n p s =
      insert (p-s) (insert (p+s) (if n < s then {s} else ∅)) := by
  classical
  have hpair := ThirdBandGeometry.offset_poles n p s h16 h8 hs
  have hsret := ThirdBandGeometry.offset_mem_poles_iff n p s h16 h8 hs
  ext a
  constructor
  · intro ha
    have ha' := Finset.mem_filter.mp ha
    have hclass := (signed_residue_iff n p s a h16 h8 hs ha'.1).mp ha'.2
    rcases hclass with h | h | h
    · subst a
      have h : n < s := hsret.mp ha'.1
      simp [h]
    · simp [h]
    · simp [h]
  · intro ha
    have hor : a = p-s ∨ a = p+s ∨ (n < s ∧ a=s) := by
      by_cases h : n < s <;> simpa [h] using ha
    have hmem : a ∈ Family.poles n := by
      rcases hor with h | h | ⟨h, he⟩
      · simpa [h] using hpair.2
      · simpa [h] using hpair.1
      · rw [he]
        exact hsret.mpr h
    apply Finset.mem_filter.mpr
    refine ⟨hmem, (signed_residue_iff n p s a h16 h8 hs hmem).mpr ?_⟩
    rcases hor with h | h | ⟨_, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

/-- Each cluster has two poles, or three when its offset itself is retained. -/
theorem cluster_card (n p s : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) :
    (cluster n p s).card = if n < s then 3 else 2 := by
  classical
  have hord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  rw [cluster_eq n p s h16 h8 hs]
  by_cases h : n < s
  · have h1 : p-s ≠ p+s := by omega
    have h2 : p-s ≠ s := by omega
    have h3 : p+s ≠ s := by omega
    have hmem1 : p-s ∉ insert (p+s) ({s} : Finset ℕ) := by
      simp [h1, h2]
    have hmem2 : p+s ∉ ({s} : Finset ℕ) := by
      simpa using h3
    simp only [if_pos h]
    rw [Finset.card_insert_of_notMem hmem1, Finset.card_insert_of_notMem hmem2]
    simp
  · have h1 : p-s ≠ p+s := by omega
    simp [h, h1]

/-- Distinct high offsets give disjoint clusters. This makes the collision
partition usable without counting a retained pole in two different classes. -/
theorem cluster_disjoint (n p s t : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (ht : t ∈ Icc 1 (8*n-p))
    (hne : s ≠ t) : Disjoint (cluster n p s) (cluster n p t) := by
  have hsord := ThirdBandGeometry.offset_order n p s h16 h8 hs
  have htord := ThirdBandGeometry.offset_order n p t h16 h8 ht
  rw [Finset.disjoint_left]
  intro a has hat
  have has' := Finset.mem_filter.mp has
  have hat' := Finset.mem_filter.mp hat
  have hsa := (signed_residue_iff n p s a h16 h8 hs has'.1).mp has'.2
  have hta := (signed_residue_iff n p t a h16 h8 ht hat'.1).mp hat'.2
  rcases hsa with hsa | hsa | hsa <;>
    rcases hta with hta | hta | hta <;> omega

end KTheta.ThirdBandClusters
