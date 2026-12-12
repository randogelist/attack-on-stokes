import KTheta6N.Spine.KThetaHighCornerArithmetic
import KTheta6N.Spine.KThetaStage2Middle

/-!
Exact finite collision geometry for the first two high-prime bands (indeed
for the entire range p > 3n). Candidate proofs for external Lean 4.33.0;
this module does not assert a determinant bound or a full high-band result.
-/

open Finset
namespace KTheta.HighCollisionArithmetic
noncomputable section

/-- A positive multiple of p below 3p has multiplier one or two. -/
theorem multiple_lt_three (p m : ℕ) (hp : 0 < p) (hm : 0 < m)
    (hlt : m < 3*p) :
    p ∣ m ↔ m = p ∨ m = 2*p := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have hk0 : 0 < k := by
      by_contra h
      have hkz : k = 0 := by omega
      simp [hkz] at hk
      omega
    have hk3 : k < 3 := by
      by_contra h
      have hh := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
      nlinarith [hk]
    have hkcase : k = 1 ∨ k = 2 := by omega
    rcases hkcase with h | h
    · subst k; left; simpa using hk
    · subst k; right; simpa [Nat.mul_comm] using hk
  · intro h
    rcases h with h | h
    · simpa only [h] using dvd_refl p
    · rw [h]; exact ⟨2, by omega⟩

/-- A positive multiple of p below 6p has one of the five possible
multipliers; this handles the high-band sum collision without a p<pole
assumption. -/
theorem multiple_lt_six (p m : ℕ) (hp : 0 < p) (hm : 0 < m)
    (hlt : m < 6*p) :
    p ∣ m ↔ m = p ∨ m = 2*p ∨ m = 3*p ∨ m = 4*p ∨ m = 5*p := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have hk0 : 0 < k := by
      by_contra h
      have hkz : k = 0 := by omega
      simp [hkz] at hk
      omega
    have hk6 : k < 6 := by
      by_contra h
      have hh := Nat.mul_le_mul_left p (show 6 ≤ k by omega)
      nlinarith [hk]
    have hkcase : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hkcase with h | h | h | h | h
    · subst k; left; simpa using hk
    · subst k; right; left; simpa [Nat.mul_comm] using hk
    · subst k; right; right; left; simpa [Nat.mul_comm] using hk
    · subst k; right; right; right; left; simpa [Nat.mul_comm] using hk
    · subst k; right; right; right; right; simpa [Nat.mul_comm] using hk
  · intro h
    rcases h with h | h | h | h | h
    · simpa only [h] using dvd_refl p
    · rw [h]; exact ⟨2, by omega⟩
    · rw [h]; exact ⟨3, by omega⟩
    · rw [h]; exact ⟨4, by omega⟩
    · rw [h]; exact ⟨5, by omega⟩

/-- The same-sign collisions between two distinct retained high poles are
exactly a difference of p or 2p. -/
theorem difference_collision (n p a b : ℕ) (hp : 3*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n)
    (hab : a < b) :
    p ∣ b-a ↔ b-a = p ∨ b-a = 2*p := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  apply multiple_lt_three p (b-a) (by omega) (by omega)
  omega

/-- The opposite-sign collisions of two retained poles are exactly the
five displayed sum equations. -/
theorem sum_collision (n p a b : ℕ) (hp : 3*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n) :
    p ∣ a+b ↔ a+b=p ∨ a+b=2*p ∨ a+b=3*p ∨ a+b=4*p ∨ a+b=5*p := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  apply multiple_lt_six p (a+b) (by omega) (by omega)
  omega

/-- In the actual high-window node valuation, the two digit tests are
exactly these finite same-sign and opposite-sign collision tests. Both
terms may contribute in the zero residue class. -/
theorem nodeCharge_eq_collision_indicators (n p a b : ℕ)
    (hp : 3*n < p) (ha : a ∈ Family.poles n)
    (hb : b ∈ Family.poles n) (hab : a < b) :
    Middle.nodeCharge p a b =
      (if b-a=p ∨ b-a=2*p then 1 else 0) +
      (if a+b=p ∨ a+b=2*p ∨ a+b=3*p ∨ a+b=4*p ∨ a+b=5*p
        then 1 else 0) := by
  unfold Middle.nodeCharge Middle.digit
  simp only [if_pos hab, difference_collision n p a b hp ha hb hab,
    sum_collision n p a b hp ha hb]

/-- The same exact formula with the two pole indices in arbitrary order. -/
theorem nodeCharge_eq_collision_indicators_unordered (n p a b : ℕ)
    (hp : 3*n < p) (ha : a ∈ Family.poles n)
    (hb : b ∈ Family.poles n) (hne : a ≠ b) :
    Middle.nodeCharge p a b =
      (if (if a < b then b-a else a-b)=p ∨
          (if a < b then b-a else a-b)=2*p then 1 else 0) +
      (if a+b=p ∨ a+b=2*p ∨ a+b=3*p ∨ a+b=4*p ∨ a+b=5*p
        then 1 else 0) := by
  by_cases hab : a < b
  · simpa only [if_pos hab] using
      nodeCharge_eq_collision_indicators n p a b hp ha hb hab
  · have hba : b < a := by omega
    have hd := difference_collision n p b a hp hb ha hba
    have hs := sum_collision n p a b hp ha hb
    unfold Middle.nodeCharge Middle.digit
    simp only [if_neg hab, hd, hs]

/-- Exact denominator valuation for the actual retained-pole residue, in
every high-prime band. Its right-hand side contains only the seven finite
collision equations from the preceding lemmas. -/
theorem residueDen_depth_collision_formula (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ∈ Family.poles n) :
    padicValRat p (Middle.residueDen n a) =
      ∑ b ∈ (Family.poles n).erase a,
        ((if (if a < b then b-a else a-b)=p ∨
            (if a < b then b-a else a-b)=2*p then (1 : ℤ) else 0) +
         (if a+b=p ∨ a+b=2*p ∨ a+b=3*p ∨ a+b=4*p ∨ a+b=5*p
            then (1 : ℤ) else 0)) := by
  classical
  rw [Middle.residueDen_depth n p a ha
    (Normalization.Profile.frozen_high_square_separation n p hn hp)]
  unfold Middle.residueCharge
  apply Finset.sum_congr rfl
  intro b hb
  exact nodeCharge_eq_collision_indicators_unordered n p a b hp ha
    (Finset.mem_erase.mp hb).2 (Ne.symm (Finset.mem_erase.mp hb).1)

/-- Once p > 4n, same-sign retained-pole collisions can only be p apart. -/
theorem difference_collision_above_four (n p a b : ℕ) (hp : 4*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n)
    (hab : a < b) : p ∣ b-a ↔ b-a = p := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have h := difference_collision n p a b (by omega) ha hb hab
  constructor
  · intro hd
    rcases h.mp hd with h1 | h2
    · exact h1
    · omega
  · intro he
    exact h.mpr (Or.inl he)

/-- Once p > 4n, opposite-sign retained-pole collisions can only have
sum p, 2p, or 3p. -/
theorem sum_collision_above_four (n p a b : ℕ) (hp : 4*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n) :
    p ∣ a+b ↔ a+b=p ∨ a+b=2*p ∨ a+b=3*p := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have h := sum_collision n p a b (by omega) ha hb
  constructor
  · intro hd
    rcases h.mp hd with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · omega
    · omega
  · intro he
    rcases he with he | he | he
    · exact h.mpr (Or.inl he)
    · exact h.mpr (Or.inr (Or.inl he))
    · exact h.mpr (Or.inr (Or.inr (Or.inl he)))

/-- Thus the exact node collision has only four possible integer
equations in the second and third high bands. -/
theorem nodeCharge_above_four (n p a b : ℕ) (hp : 4*n < p)
    (ha : a ∈ Family.poles n) (hb : b ∈ Family.poles n) (hne : a ≠ b) :
    Middle.nodeCharge p a b =
      (if (if a < b then b-a else a-b)=p then 1 else 0) +
      (if a+b=p ∨ a+b=2*p ∨ a+b=3*p then 1 else 0) := by
  by_cases hab : a < b
  · have hd := difference_collision_above_four n p a b hp ha hb hab
    have hs := sum_collision_above_four n p a b hp ha hb
    unfold Middle.nodeCharge Middle.digit
    simp only [if_pos hab, hd, hs]
  · have hba : b < a := by omega
    have hd := difference_collision_above_four n p b a hp hb ha hba
    have hs := sum_collision_above_four n p a b hp ha hb
    unfold Middle.nodeCharge Middle.digit
    simp only [if_neg hab, hd, hs]

/-- Exact four-equation denominator formula for the second and third
bands, retaining both contributions in the zero residue class. -/
theorem residueDen_depth_above_four (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 4*n < p) (ha : a ∈ Family.poles n) :
    padicValRat p (Middle.residueDen n a) =
      ∑ b ∈ (Family.poles n).erase a,
        ((if (if a < b then b-a else a-b)=p then (1 : ℤ) else 0) +
         (if a+b=p ∨ a+b=2*p ∨ a+b=3*p then (1 : ℤ) else 0)) := by
  classical
  rw [Middle.residueDen_depth n p a ha
    (Normalization.Profile.frozen_high_square_separation n p hn (by omega))]
  unfold Middle.residueCharge
  apply Finset.sum_congr rfl
  intro b hb
  exact nodeCharge_above_four n p a b hp ha
    (Finset.mem_erase.mp hb).2 (Ne.symm (Finset.mem_erase.mp hb).1)

end
end KTheta.HighCollisionArithmetic
