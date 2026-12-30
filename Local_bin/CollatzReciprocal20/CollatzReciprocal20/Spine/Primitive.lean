import CollatzReciprocal20.Spine.Law

/-!
A finite version of (29). The transform uses numerator coordinates.
An ambient factor 3^i in the modulus is matched by the same factor on
the numerator. This is the form used by the suffix convolution.
-/

set_option maxHeartbeats 8000000
namespace CollatzRS20
open Finset

/-- At fixed rank r, the indices are length, prefix count and frequency.
Only the modes nontrivial on the last ternary digit contribute. -/
noncomputable def primitiveRatio (r : ℕ) (u : ℕ × ℕ × ℕ) : ℝ :=
  let n := u.1
  let i := u.2.1
  let k : ZMod (3 * 3^(i+r)) := u.2.2
  if 3 ∣ k.val then 0 else ‖ZMod.dft (wordLaw n r (3^i)) k‖ / 2^n

theorem primitiveRatio_nonneg (r : ℕ) (u : ℕ × ℕ × ℕ) : 0 ≤ primitiveRatio r u := by
  dsimp only [primitiveRatio]
  split <;> positivity

theorem wordLaw_dft_le {D : ℕ} [NeZero D] (n r a : ℕ) (k : ZMod D) :
    ‖ZMod.dft (wordLaw n r a) k‖ ≤ (2 : ℝ)^n := by
  rw [wordLaw_dft]
  calc
    _ ≤ ∑ w ∈ prefixLevel n r, ‖ZMod.stdAddChar (-((↑(a * wordNum w) : ZMod D) * k))‖ :=
      norm_sum_le _ _
    _ = ((prefixLevel n r).card : ℝ) := by
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      have hh : (prefixLevel n r).card ≤ 2^n := by
        rw [← prefixCard n, ← card_univ]
        exact card_le_card (subset_univ _)
      exact_mod_cast hh

theorem primitiveRatio_le_one (r : ℕ) (u : ℕ × ℕ × ℕ) : primitiveRatio r u ≤ 1 := by
  dsimp only [primitiveRatio]
  split
  · exact zero_le_one
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact wordLaw_dft_le _ _ _ _

/-- A one-step estimate on the actual finite Fourier sums. -/
def PrimitiveStep (N : ℕ) : Prop :=
  ∃ (R : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ r > R, ∀ u, ∃ s < r, r ≤ 20 * s ∧ ∃ v,
    primitiveRatio r u ≤ primitiveRatio s v / (2 * (20 : ℝ)^N) + B / (r : ℝ)^N

/-- Denominator-cleared primitive estimate, with a single constant. -/
def PrimitiveBound (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n i h : ℕ, i ≤ h → ∀ k : ZMod (3 * 3^h), ¬3 ∣ k.val →
    ((h-i : ℕ) : ℝ)^N * ‖ZMod.dft (wordLaw n (h-i) (3^i)) k‖ ≤ C * 2^n

theorem primitive_of_step {N : ℕ} (hyp : PrimitiveStep N) : PrimitiveBound N := by
  obtain ⟨R,B,hB,hstep⟩ := hyp
  refine ⟨(R : ℝ)^N + 2 * B, by positivity, ?_⟩
  intro n i h hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  intro k hk
  have hh := bxm_polynomial_decay primitiveRatio N R B hB primitiveRatio_nonneg
    (fun s _ => primitiveRatio_le_one s) hstep r (n,i,k.val)
  dsimp only [primitiveRatio] at hh
  rw [ZMod.natCast_zmod_val, if_neg hk, ← mul_div_assoc,
      div_le_iff₀ (by positivity)] at hh
  simpa only [Nat.add_sub_cancel_left] using hh

end CollatzRS20
