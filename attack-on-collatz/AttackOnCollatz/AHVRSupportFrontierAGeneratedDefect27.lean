import AttackOnCollatz.AHVRSupportFrontierAGeneratedCofinal27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Monotone generated prime-check defect

At cutoff `X` the defect is zero exactly when some finite fuel makes the fixed-2
generated batch pass.  Downward closure of successful batches makes this defect
monotone nondecreasing: once a cutoff fails, every larger cutoff fails.
-/

/-- Scalar obstruction attached to one finite prime cutoff. -/
def generatedPrimeBatchDefect27 (X : ℕ) : ℕ :=
  if ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true
    then 0 else 1

@[simp] theorem generatedPrimeBatchDefect27_eq_zero_iff (X : ℕ) :
    generatedPrimeBatchDefect27 X = 0 ↔
      ∃ fuel : ℕ,
        (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true := by
  classical
  unfold generatedPrimeBatchDefect27
  by_cases h : ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true
  · simp [h]
  · simp [h]

@[simp] theorem generatedPrimeBatchDefect27_eq_one_iff (X : ℕ) :
    generatedPrimeBatchDefect27 X = 1 ↔
      ¬ ∃ fuel : ℕ,
        (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true := by
  classical
  unfold generatedPrimeBatchDefect27
  by_cases h : ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true
  · simp [h]
  · simp [h]

/-- The cutoff defect is always Boolean-valued. -/
theorem generatedPrimeBatchDefect27_eq_zero_or_one (X : ℕ) :
    generatedPrimeBatchDefect27 X = 0 ∨ generatedPrimeBatchDefect27 X = 1 := by
  classical
  unfold generatedPrimeBatchDefect27
  split_ifs <;> simp

/-- Success at a larger cutoff implies success at every smaller cutoff. -/
theorem generatedPrimeBatchSuccess27_mono_down
    {X Y : ℕ} (hXY : X ≤ Y)
    (hY : ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 Y fuel).check = true) :
    ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true := by
  obtain ⟨fuel, hcheck⟩ := hY
  exact ⟨fuel,
    frontierAGeneratedPrimeCoalescenceBatch27_check_mono hXY hcheck⟩

/-- Failure at one cutoff persists at every larger cutoff. -/
theorem generatedPrimeBatchFailure27_mono_up
    {X Y : ℕ} (hXY : X ≤ Y)
    (hX : ¬ ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true) :
    ¬ ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 Y fuel).check = true := by
  intro hY
  exact hX (generatedPrimeBatchSuccess27_mono_down hXY hY)

/-- Monotonicity of the scalar cutoff defect. -/
theorem generatedPrimeBatchDefect27_mono
    {X Y : ℕ} (hXY : X ≤ Y) :
    generatedPrimeBatchDefect27 X ≤ generatedPrimeBatchDefect27 Y := by
  classical
  by_cases hX : ∃ fuel : ℕ,
      (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true
  · rw [(generatedPrimeBatchDefect27_eq_zero_iff X).2 hX]
    exact Nat.zero_le _
  · have hY := generatedPrimeBatchFailure27_mono_up hXY hX
    rw [(generatedPrimeBatchDefect27_eq_one_iff X).2 hX,
      (generatedPrimeBatchDefect27_eq_one_iff Y).2 hY]

/-- Cofinal zero defect. -/
def CofinalZeroGeneratedPrimeBatchDefect27 : Prop :=
  ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ generatedPrimeBatchDefect27 X = 0

/-- Cofinal zero defect is definitionally the cofinal generated-check
criterion after exposing the zero-defect equivalence. -/
theorem COFINAL_ZERO_GENERATED_PRIME_BATCH_DEFECT_IFF_CHECKS_27 :
    CofinalZeroGeneratedPrimeBatchDefect27 ↔
      CofinalGeneratedPrimeBatchChecks27 := by
  constructor
  · intro hZero X₀
    obtain ⟨X, hX, hDefect⟩ := hZero X₀
    exact ⟨X, hX,
      (generatedPrimeBatchDefect27_eq_zero_iff X).1 hDefect⟩
  · intro hChecks X₀
    obtain ⟨X, hX, fuel, hcheck⟩ := hChecks X₀
    exact ⟨X, hX,
      (generatedPrimeBatchDefect27_eq_zero_iff X).2 ⟨fuel, hcheck⟩⟩

/-- Cofinal zeros force zero at every cutoff because the defect is monotone. -/
theorem all_zero_generatedPrimeBatchDefect27_of_cofinalZero
    (hZero : CofinalZeroGeneratedPrimeBatchDefect27) :
    ∀ X : ℕ, generatedPrimeBatchDefect27 X = 0 := by
  intro X
  obtain ⟨Y, hXY, hY⟩ := hZero X
  have hle := generatedPrimeBatchDefect27_mono hXY
  have hnonneg : 0 ≤ generatedPrimeBatchDefect27 X := Nat.zero_le _
  rw [hY] at hle
  omega

/-- Zero at every cutoff trivially gives cofinal zero defect. -/
theorem cofinalZeroGeneratedPrimeBatchDefect27_of_allZero
    (hAll : ∀ X : ℕ, generatedPrimeBatchDefect27 X = 0) :
    CofinalZeroGeneratedPrimeBatchDefect27 := by
  intro X₀
  exact ⟨X₀, le_rfl, hAll X₀⟩

/-- Exact sharp zero/persistent-one dichotomy. -/
theorem generatedPrimeBatchDefect27_dichotomy :
    (∀ X : ℕ, generatedPrimeBatchDefect27 X = 0) ∨
    (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      generatedPrimeBatchDefect27 X = 1) := by
  classical
  by_cases hAll : ∀ X : ℕ, generatedPrimeBatchDefect27 X = 0
  · exact Or.inl hAll
  · push_neg at hAll
    obtain ⟨X₀, hX₀⟩ := hAll
    have hOne : generatedPrimeBatchDefect27 X₀ = 1 := by
      rcases generatedPrimeBatchDefect27_eq_zero_or_one X₀ with hZero | hOne
      · exact False.elim (hX₀ hZero)
      · exact hOne
    refine Or.inr ⟨X₀, ?_⟩
    intro X hX
    have hle := generatedPrimeBatchDefect27_mono hX
    have hupper : generatedPrimeBatchDefect27 X ≤ 1 := by
      rcases generatedPrimeBatchDefect27_eq_zero_or_one X with hZero | hOneX
      · omega
      · omega
    omega

/-- Prime support is exactly cofinal zero generated-check defect. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_COFINAL_ZERO_GENERATED_DEFECT_27 :
    FrontierAPrimeSupportCollatz27 ↔
      CofinalZeroGeneratedPrimeBatchDefect27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_COFINAL_GENERATED_BATCH_CHECKS_27.trans
    COFINAL_ZERO_GENERATED_PRIME_BATCH_DEFECT_IFF_CHECKS_27.symm

/-- Under the explicit AHVRPNT/Mazur inputs, full published Collatz is exactly
cofinal zero generated-check defect. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_ZERO_GENERATED_DEFECT_27
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      CofinalZeroGeneratedPrimeBatchDefect27 :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_GENERATED_BATCH_CHECKS_27
    hMazur hVariance).trans
      COFINAL_ZERO_GENERATED_PRIME_BATCH_DEFECT_IFF_CHECKS_27.symm

end AttackOnCollatz
