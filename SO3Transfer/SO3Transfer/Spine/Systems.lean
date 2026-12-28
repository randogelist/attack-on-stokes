import SO3Transfer.Spine.Adeles

/-! A class of functions and parameter systems defined before imposing
transfer. It includes the constant function. Membership of the parameter
system of a genuine representation uses the separate automorphic inputs. -/
namespace SO3Transfer
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

abbrev Parameters := ℕ → SL(2, ℂ)

/-- Coefficients of an unnormalized degree p+1 eigenrelation.
No transfer condition and no restriction on central primes appear here. -/
structure CompactSystem where
  param : Parameters
  F : Family
  invariant : Invariant F
  locallyConstant : IsLocallyConstant F
  compactValues : CompactValues F
  nonzero : ∃ x R, F x R ≠ 0
  exc : Set ℕ
  finite_exc : exc.Finite
  eigen : ∀ p : ℕ, p.Prime → p ∉ exc → RightSum F p (satakeValue p (param p))

/-- The diagonal map applied to the trivial torus character, up to conjugacy. -/
def Matches (s : SL(2, ℂ)) : Prop :=
  ∃ g : SL(2, ℂ), s = g * dualMap 1 * g⁻¹

theorem matches_iff (s : SL(2, ℂ)) : Matches s ↔ s = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    simpa only [dualMap_one, mul_one, mul_inv_cancel] using hg
  · intro h
    exact ⟨1, by simp [h]⟩

def WeakTransfer (s : Parameters) : Prop :=
  ∃ S : Set ℕ, S.Finite ∧ ∀ p : ℕ, p.Prime → p ∉ S → Matches (s p)

theorem CompactSystem.finite_central (P : CompactSystem) :
    {p : ℕ | p.Prime ∧ (P.param p = 1 ∨ P.param p = -1)}.Finite := by
  have hf := finite_central_translates P.F P.invariant P.locallyConstant P.compactValues P.nonzero
  apply (P.finite_exc.union hf).subset
  rintro p ⟨hp, h⟩
  by_cases e : p ∈ P.exc
  · exact Or.inl e
  · exact Or.inr ⟨hp, P.param p, h, P.eigen p hp e⟩

theorem CompactSystem.finite_matches (P : CompactSystem) :
    {p : ℕ | p.Prime ∧ Matches (P.param p)}.Finite := by
  apply P.finite_central.subset
  rintro p ⟨hp, h⟩
  exact ⟨hp, Or.inl ((matches_iff _).mp h)⟩

theorem CompactSystem.no_transfer (P : CompactSystem) : ¬ WeakTransfer P.param := by
  rintro ⟨S, hS, h⟩
  apply Nat.infinite_setOfPred_prime
  apply (hS.union P.finite_matches).subset
  intro p hp
  by_cases e : p ∈ S
  · exact Or.inl e
  · exact Or.inr ⟨hp, h p hp e⟩

/-- A nonempty example with eigenvalue p+1, the constant eigenfunction.
The zero index is irrelevant to the prime quantifier. -/
def degreeParameter (p : ℕ) : SL(2, ℂ) :=
  if hp : 0 < p then
    dualMap (Units.mk0 (Real.sqrt (p : ℝ) : ℂ) (sqrt_cast_ne_zero p hp))
  else 1

theorem degreeParameter_value (p : ℕ) (hp : 0 < p) :
    satakeValue p (degreeParameter p) = (p : ℂ) + 1 := by
  rw [degreeParameter, dif_pos hp]
  exact trivial_target_value p hp

def constantSystem : CompactSystem where
  param := degreeParameter
  F := fun _ => 1
  invariant := by intro γ x R; rfl
  locallyConstant := IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  compactValues := by
    refine ⟨{1}, isCompact_singleton, ?_⟩
    intro x
    exact ⟨diagonalOne, 1, rfl, rfl⟩
  nonzero := ⟨1, 1, one_ne_zero⟩
  exc := ∅
  finite_exc := Set.finite_empty
  eigen := by
    intro p hp _
    refine ⟨fun _ => 1, ?_⟩
    intro x
    apply ContinuousMap.ext
    intro R
    rw [degreeParameter_value p hp.pos]
    simp [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- At every prime the trivial target differs from the requested transfer. -/
theorem constant_misses (p : ℕ) (hp : p.Prime) :
    ¬ Matches (constantSystem.param p) := by
  intro h
  have e : degreeParameter p = 1 := (matches_iff _).mp h
  exact central_ne_degree p hp.one_lt (degreeParameter p) (Or.inl e)
    (degreeParameter_value p hp.pos)

end
end SO3Transfer
