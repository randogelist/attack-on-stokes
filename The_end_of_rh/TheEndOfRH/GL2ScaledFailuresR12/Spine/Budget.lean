import TheEndOfRH.GL2ScaledFailuresR12.Spine.Powers

/-! A sufficient finite moment input for (267). Its fields are inequalities
on the initial finite cap. None counts the successful progressions. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter Moments
open scoped Classical

variable {M X : Type*} [Monoid X]

structure Budget {α : Type*} (s : Finset α) (I : Finset ℕ) (P : α → ℕ → ℝ)
    (t : ℝ) (keep : α → Prop) (target : ℝ) where
  w : α → ℝ
  A : ℝ
  F : ℝ
  W : ℝ
  B : ℕ → ℝ
  wnonneg : ∀ x ∈ s, 0 ≤ w x
  wmax : ∀ x ∈ s, w x ≤ W
  nonneg : ∀ x ∈ s, ∀ j ∈ I, 0 ≤ P x j
  second : A ≤ ∑ x ∈ s, w x * prodVal I P x ^ 2
  fourth : (∑ x ∈ s, w x * prodVal I P x ^ 4) ≤ F
  omitted : ∀ j ∈ I, (∑ x ∈ s, w x * prodVal (I.erase j) P x ^ 2) ≤ B j
  remainder : 0 ≤ A - t ^ 2 * (∑ j ∈ I, B j)
  pos : 0 < W * F
  loss : (target + ((s.filter fun x => ¬keep x).card : ℝ)) * (W * F)
    ≤ (A - t ^ 2 * (∑ j ∈ I, B j)) ^ 2

def JointMoments (D : Twists M X) (T : ℝ → ℝ) (J : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (fixedR J U) l →
      Nonempty (Budget (narrow D l C₀ (fixedR J U)) (powers J) (powerValue D l U)
        (signal U) (keepsOrder D l C (fixedR J U)) (lowerSize C (fixedR J U)))

theorem product_of_moments {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (h : JointMoments D T J) : Product267 D T J := by
  intro c hc
  obtain ⟨C, C₀, hp, hp₀, hB⟩ := h c hc
  refine ⟨C, C₀, hp, hp₀, ?_⟩
  filter_upwards [hB] with U hU
  intro hth l hl
  obtain ⟨b⟩ := hU hth l hl
  unfold peaks
  exact lower_count (narrow D l C₀ (fixedR J U)) (powers J) b.w (powerValue D l U)
    (signal U) (keepsOrder D l C (fixedR J U)) b.A b.F b.W b.B
    (lowerSize C (fixedR J U)) b.wnonneg b.wmax b.nonneg b.second b.fourth
    b.omitted b.remainder b.pos b.loss

end R07GL2.Scaled.R12
end
