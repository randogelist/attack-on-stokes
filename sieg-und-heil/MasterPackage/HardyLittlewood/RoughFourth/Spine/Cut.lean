import MasterPackage.HardyLittlewood.RoughFourth.Spine.ThinBands
import MasterPackage.HardyLittlewood.RoughFourth.Spine.RepeatedMass

/-!
# Reduction of the single deletion estimate

On squarefree pairs it suffices to cover the small-cofactor region and
the two explicit prime bands. The remaining mass is bounded using only
the roughness cutoff and the pointwise envelope.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical
namespace MasterPackage.HardyLittlewood.RoughFourth

def ExceptionalEntry (X m : ℕ) : Prop :=
  (m / largest m) ^ 4 ≤ X ∨ Thin X m

def exceptionalMass (h j X : ℕ) : ℝ :=
  mean2 X (fun n =>
    if Squarefree n ∧ Squarefree (n+h) ∧
        (ExceptionalEntry X n ∨ ExceptionalEntry X (n+h))
    then total h j X n else 0)

private theorem keep_of_regular {j X m : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X)
    (hl : X < m) (hu : m ≤ 3 * X) (hK : K j X m ≠ 0)
    (hs : Squarefree m) (hr : ¬ ExceptionalEntry X m) : Keep j X m := by
  have hrough : Rough j X m := by
    by_contra hn
    exact hK (by simp [K, RU, RV, hn])
  have hp : ¬ m.Prime := fun hp => hK (prime_weights hj hX hl hp).2.2
  exact keep_of_no_band hX hl hu hrough hp hs
    (lt_of_not_ge (fun h => hr (Or.inl h))) (fun h => hr (Or.inr h))

theorem lost_le_exceptional {j X h : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X) :
    lost h j X ≤ sqLoss h j X + exceptionalMass h j X := by
  rw [lost_eq_total, sqLoss, exceptionalMass, ← mean2_add]
  unfold mean2
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have ht : 0 ≤ total h j X n := mul_nonneg
    (weights_nonneg hj hX hl (by omega)).2.2
    (weights_nonneg (m := n+h) hj hX (by omega) (by omega)).2.2
  by_cases hz : total h j X n = 0
  · simp [hz]
  have hk : K j X n ≠ 0 := fun he => hz (by simp [total, he])
  have hk' : K j X (n+h) ≠ 0 := fun he => hz (by simp [total, he])
  by_cases hs : Squarefree n ∧ Squarefree (n+h)
  · by_cases he : ExceptionalEntry X n ∨ ExceptionalEntry X (n+h)
    · rw [if_pos hs, if_pos (And.intro hs.1 (And.intro hs.2 he)), zero_add]
      split <;> first | exact ht | exact le_rfl
    · have h₁ := keep_of_regular hj hX hl (by omega) hk hs.1 (fun t => he (Or.inl t))
      have h₂ := keep_of_regular hj hX (by omega) (by omega) hk' hs.2
        (fun t => he (Or.inr t))
      simp [h₁, h₂, hs.1, hs.2, he]
  · have hno : ¬ (Squarefree n ∧ Squarefree (n+h) ∧
        (ExceptionalEntry X n ∨ ExceptionalEntry X (n+h))) :=
      fun h₀ => hs ⟨h₀.1, h₀.2.1⟩
    rw [if_neg hs, if_neg hno, add_zero]
    split <;> first | exact ht | exact le_rfl

theorem eventual_cut (h j : ℕ) (hj : 1 ≤ j) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ᶠ X : ℕ in atTop, exceptionalMass h j X ≤ δ) :
    ∀ᶠ X : ℕ in atTop, lost h j X ≤ 2 * δ := by
  filter_upwards [he, sqLoss_small h j hj hd, eventually_ge_atTop (4 : ℕ),
    eventually_ge_atTop h] with X heX hsX hX hh
  exact (lost_le_exceptional hj hX hh).trans (by linarith only [heX, hsX])

end MasterPackage.HardyLittlewood.RoughFourth
