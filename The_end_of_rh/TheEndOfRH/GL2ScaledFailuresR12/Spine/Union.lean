import Mathlib

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open scoped Classical

/-- A finite cover with a common upper bound on the size of each member.
The members need not be disjoint. -/
theorem finite_cover_card_le {α ι : Type*} (s : Finset α) (I : Finset ι)
    (f : ι → Finset α) (B : ℝ)
    (hcover : ∀ x ∈ s, ∃ i ∈ I, x ∈ f i)
    (hbound : ∀ i ∈ I, ((f i).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ (I.card : ℝ) * B := by
  have hsub : s ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hcover x hx)
  have hcount : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := by
    apply Finset.card_biUnion_le
  calc
    (s.card : ℝ) ≤ ((∑ i ∈ I, (f i).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans hcount
    _ = ∑ i ∈ I, ((f i).card : ℝ) := by simp
    _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum hbound
    _ = (I.card : ℝ) * B := by simp

/-- The finite counting step in §91 (284). A generator may violate
several entries, and the witnessing power and height can vary with it. -/
theorem zeroGrid_union_bound {α ι : Type*} (s : Finset α) (J : ℕ)
    (H : Finset ι) (D : α → ℕ → ι → ℕ) (r B : ℝ) (hB : 0 ≤ B)
    (hentry : ∀ j ∈ Finset.Icc 1 J, ∀ h ∈ H,
      ((s.filter (fun x => (D x j h : ℝ) ≤ r)).card : ℝ) ≤ (j : ℝ) * B) :
    ((s.filter (fun x => ∃ j ∈ Finset.Icc 1 J, ∃ h ∈ H,
      (D x j h : ℝ) ≤ r)).card : ℝ) ≤ (H.card : ℝ) * (J : ℝ)^2 * B := by
  let bad (j : ℕ) := s.filter (fun x => ∃ h ∈ H, (D x j h : ℝ) ≤ r)
  have heach : ∀ j ∈ Finset.Icc 1 J,
      ((bad j).card : ℝ) ≤ (H.card : ℝ) * ((J : ℝ) * B) := by
    intro j hj
    refine finite_cover_card_le (bad j) H
      (fun h => s.filter (fun x => (D x j h : ℝ) ≤ r)) ((J : ℝ) * B) ?_ ?_
    · intro x hx
      obtain ⟨hxs, h, hh, hd⟩ := Finset.mem_filter.mp hx
      exact ⟨h, hh, Finset.mem_filter.mpr ⟨hxs, hd⟩⟩
    · intro h hh
      have hjJ : (j : ℝ) ≤ (J : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hj).2
      exact (hentry j hj h hh).trans (mul_le_mul_of_nonneg_right hjJ hB)
  have hcard : (Finset.Icc 1 J).card = J := by simp [Nat.card_Icc]
  calc
    _ ≤ ((Finset.Icc 1 J).card : ℝ) * ((H.card : ℝ) * ((J : ℝ) * B)) := by
      refine finite_cover_card_le _ (Finset.Icc 1 J) bad _ ?_ heach
      intro x hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨hxs, j, hj, hex⟩ := hx
      refine ⟨j, hj, ?_⟩
      simp only [bad, Finset.mem_filter]
      exact ⟨hxs, hex⟩
    _ = (H.card : ℝ) * (J : ℝ)^2 * B := by
      rw [hcard]
      ring

/-- Finite weighted form of the split used in §84. Outside the small
disk, the correction must have size at least half the disk radius. -/
theorem goodHeights_union_bound {α : Type*} (s : Finset α)
    (w A err : α → ℝ) (z p E : ℝ) (hz : 0 < z)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (hlarge : ∀ x ∈ s, z < A x → z / 2 ≤ err x)
    (hsmall : (∑ x ∈ s.filter (fun x => A x ≤ z), w x) ≤ p)
    (hsecond : (∑ x ∈ s, w x * (err x)^2) ≤ E) :
    (∑ x ∈ s, w x) ≤ p + 4 * E / z^2 := by
  have hpoint : ∀ x ∈ s, w x * z^2 ≤
      (if A x ≤ z then w x else 0) * z^2 + 4 * (w x * (err x)^2) := by
    intro x hx
    have hwx := hw x hx
    by_cases ha : A x ≤ z
    · rw [if_pos ha]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg ha, zero_mul, zero_add]
      have he := hlarge x hx (lt_of_not_ge ha)
      have hsq : z^2 ≤ 4 * (err x)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr he)
          (show 0 ≤ err x + z / 2 by linarith)]
      calc
        _ ≤ w x * (4 * (err x)^2) := mul_le_mul_of_nonneg_left hsq hwx
        _ = _ := by ring
  have hsum : (∑ x ∈ s, w x) * z^2 ≤
      (∑ x ∈ s.filter (fun x => A x ≤ z), w x) * z^2 +
        4 * (∑ x ∈ s, w x * (err x)^2) := by
    rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpoint
  have htotal : (∑ x ∈ s, w x) * z^2 ≤ p * z^2 + 4 * E :=
    hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hsmall (sq_nonneg z))
      (mul_le_mul_of_nonneg_left hsecond (by norm_num)))
  have hdiv : (∑ x ∈ s, w x) - p ≤ 4 * E / z^2 := by
    apply (le_div_iff₀ (by positivity : 0 < z^2)).mpr
    rw [sub_mul]
    linarith
  linarith

/-- The finite probability calculation in (260), with τ = exp(-2d),
u = 1/k, and amplitudes normalized by the square root of the variance.
The good heights carry at least half the mass P of the characters. -/
theorem goodHeights_half_bound {α : Type*} (s : Finset α)
    (w A err : α → ℝ) (z τ u C P : ℝ) (hz : 0 < z)
    (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hC : 0 ≤ C) (hzsq : z^2 = τ + u)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (hlarge : ∀ x ∈ s, z < A x → z / 2 ≤ err x)
    (hsmall : (∑ x ∈ s.filter (fun x => A x ≤ z), w x) ≤ C * (z^2 + u))
    (hsecond : (∑ x ∈ s, w x * (err x)^2) ≤ 4 * τ^2)
    (hhalf : P / 2 ≤ ∑ x ∈ s, w x) :
    P ≤ (4 * C + 32) * (τ + u) := by
  have hsplit := goodHeights_union_bound s w A err z (C * (z^2 + u))
    (4 * τ^2) hz hw hlarge hsmall hsecond
  have htail : 4 * (4 * τ^2) / z^2 ≤ 16 * (τ + u) := by
    apply (div_le_iff₀ (by positivity : 0 < z^2)).mpr
    rw [hzsq]
    nlinarith [mul_nonneg hτ hu, sq_nonneg u]
  have hdisk : C * (z^2 + u) ≤ C * (2 * (τ + u)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    linarith
  have h := hhalf.trans (hsplit.trans (add_le_add hdisk htail))
  linarith

end R07GL2.Scaled.R12
end
