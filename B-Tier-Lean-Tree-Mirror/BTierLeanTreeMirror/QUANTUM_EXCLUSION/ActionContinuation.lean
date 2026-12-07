import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Core

/-!
# QE-PDE action continuation and FRONTKNOB extinction

Generic B-Tier receiving theorems, not a native NSE proof or a computed
transfer tree. See docs/QE_PDE_ACTION_CONTINUATION.txt. The actual Sobolev
energy estimate, restart, compact-sector recovery, and quantitative
transfer calibration are explicit hypotheses. Ambient Sobolev sectors
need not be subsets of the smooth testing class.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.ActionContinuation

universe u

/-- Finite-action continuation through the actual amplification profile. -/
structure ContinuationInputs {D : Type u} (A M : ActionProfile D)
    (survives : Nat → D → Prop) : Prop where
  action_of_survival : ∀ n a, survives n a → A n a ≠ ∞
  amplification_of_action : ∀ n a, A n a ≠ ∞ → M n a ≠ ∞
  survival_of_amplification : ∀ n a, M n a ≠ ∞ → survives n a

/-- The two finite-horizon criteria follow from the three local providers.
    The inputs are not proofs of the universal global regularity assertion. -/
theorem QE_PDE_ACTION_CONTINUATION {D : Type u}
    (A M : ActionProfile D) (survives : Nat → D → Prop)
    (P : ContinuationInputs A M survives) (n : Nat) (a : D) :
    (A n a ≠ ∞ ↔ survives n a) ∧ (M n a ≠ ∞ ↔ survives n a) := by
  constructor
  · constructor
    · intro h
      exact P.survival_of_amplification n a (P.amplification_of_action n a h)
    · exact P.action_of_survival n a
  · constructor
    · exact P.survival_of_amplification n a
    · intro h
      exact P.amplification_of_action n a (P.action_of_survival n a h)

/-- The compact-sector bridge separates smooth initial data from the
    ambient Sobolev compactification. Recovery is a same-horizon failure
    implication (e.g. positive-time smoothing), not a global regularity axiom. -/
structure SectorInputs {D : Type u} (A M : ActionProfile D)
    (X : Set D) (K : Nat → Set D) (S : Nat → Nat → ℝ≥0∞) : Prop where
  cover : ∀ a : D, a ∈ X → ∃ m, a ∈ K m
  recover_failure : ∀ n m a, a ∈ K m → A n a = ∞ →
    ∃ b : D, b ∈ X ∧ A n b = ∞
  sector_finite : ∀ n m, S n m ≠ ∞ ↔
    (∀ a : D, a ∈ K m → M n a ≠ ∞)

/-- A finite transfer system with cofinal lower thresholds and finite
    upper thresholds. Its numerical realization, e.g. by the dyadic
    transfer recurrence and actual amplification margin, is external. -/
structure TransferCalibration (S : Nat → Nat → ℝ≥0∞)
    (W : Nat → Nat → Nat → Nat) (lo hi : Nat → ℝ≥0∞) : Prop where
  cofinal_lower : ∀ x : ℝ≥0∞, x ≠ ∞ → ∃ j, x < lo j
  finite_upper : ∀ j, hi j ≠ ∞
  lower_of_nonzero : ∀ n m j, W n m j ≠ 0 → lo j ≤ S n m
  upper_of_zero : ∀ n m j, W n m j = 0 → S n m ≤ hi j

/-- The ordered sandwich forces exact finite-depth extinction. -/
theorem sector_finite_iff_extinction
    (S : Nat → Nat → ℝ≥0∞) (W : Nat → Nat → Nat → Nat)
    (lo hi : Nat → ℝ≥0∞) (T : TransferCalibration S W lo hi)
    (n m : Nat) : S n m ≠ ∞ ↔ ∃ j, W n m j = 0 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := T.cofinal_lower (S n m) h
    by_cases hz : W n m j = 0
    · exact ⟨j, hz⟩
    · exact False.elim ((not_le_of_gt hj) (T.lower_of_nonzero n m j hz))
  · intro h htop
    obtain ⟨j, hj⟩ := h
    have hle := T.upper_of_zero n m j hj
    rw [htop] at hle
    exact T.finite_upper j (top_unique hle)

/-- Smooth pointwise finite action is equivalent to finite sector
    amplification, using coverage and recovery in opposite directions. -/
theorem full_iff_sector_finite {D : Type u}
    (A M : ActionProfile D) (survives : Nat → D → Prop)
    (P : ContinuationInputs A M survives)
    (X : Set D) (K : Nat → Set D) (S : Nat → Nat → ℝ≥0∞)
    (Q : SectorInputs A M X K S) :
    (∀ a : D, a ∈ X → a ∈ regularityDomain A) ↔
      (∀ n m, S n m ≠ ∞) := by
  constructor
  · intro h n m
    apply (Q.sector_finite n m).mpr
    intro a ha
    apply P.amplification_of_action n a
    intro hbad
    obtain ⟨b, hb, hfail⟩ := Q.recover_failure n m a ha hbad
    exact (h b hb) n hfail
  · intro h a ha
    change ∀ n, A n a ≠ ∞
    intro n
    obtain ⟨m, hm⟩ := Q.cover a ha
    have hf := (Q.sector_finite n m).mp (h n m) a hm
    exact P.action_of_survival n a (P.survival_of_amplification n a hf)

/-- Conditional capstone. The recursive realization of W, the native
    continuation and sector inputs, and the physical readout are separate
    obligations. This proposition itself claims no regularity or totality. -/
theorem NSE_FRONTKNOB_PHYSICAL_EXTINCTION {D : Type u}
    (A M : ActionProfile D) (survives : Nat → D → Prop)
    (P : ContinuationInputs A M survives)
    (X : Set D) (K : Nat → Set D) (S : Nat → Nat → ℝ≥0∞)
    (Q : SectorInputs A M X K S)
    (W : Nat → Nat → Nat → Nat) (lo hi : Nat → ℝ≥0∞)
    (T : TransferCalibration S W lo hi) (R : D → Prop)
    (hPDE : ∀ a : D, a ∈ X → ((∀ n, survives n a) ↔ R a)) :
    (∀ a : D, a ∈ X → R a) ↔
      (∀ n m, ∃ j, W n m j = 0) := by
  constructor
  · intro h
    have hQ : ∀ a : D, a ∈ X → a ∈ regularityDomain A := by
      intro a ha
      change ∀ n, A n a ≠ ∞
      intro n
      exact P.action_of_survival n a ((hPDE a ha).mpr (h a ha) n)
    have hfin := (full_iff_sector_finite A M survives P X K S Q).mp hQ
    intro n m
    exact (sector_finite_iff_extinction S W lo hi T n m).mp (hfin n m)
  · intro h
    have hfin : ∀ n m, S n m ≠ ∞ := by
      intro n m
      exact (sector_finite_iff_extinction S W lo hi T n m).mpr (h n m)
    have hQ := (full_iff_sector_finite A M survives P X K S Q).mpr hfin
    intro a ha
    apply (hPDE a ha).mp
    intro n
    exact P.survival_of_amplification n a
      (P.amplification_of_action n a (hQ a ha n))

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.ActionContinuation
