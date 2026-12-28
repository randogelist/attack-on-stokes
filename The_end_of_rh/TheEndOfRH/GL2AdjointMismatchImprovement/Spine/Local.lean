import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Core

/-!
BX01 on all positive powers of a pair of local parameters.
The two alternatives in unitary encode equality of the conjugate and
inverse multisets, with either ordering of the two Satake roots.
-/

set_option autoImplicit false
noncomputable section
namespace GL2Improvement

structure SatakePair where
  α : ℂ
  β : ℂ
  left_ne : α ≠ 0
  right_ne : β ≠ 0
  unitary : (star α = α⁻¹ ∧ star β = β⁻¹) ∨ (star α = β⁻¹ ∧ star β = α⁻¹)

namespace SatakePair

variable (P : SatakePair)

/-- Squared absolute value of the trace of the r-th matrix power. -/
def squared (r : ℕ) : ℝ := ‖P.α ^ r + P.β ^ r‖ ^ 2

def ratioAB (r : ℕ) : ℂ := P.α ^ r / P.β ^ r
def ratioBA (r : ℕ) : ℂ := P.β ^ r / P.α ^ r

/-- The normalized fourth-power lift at exponent r. -/
def fourthAt (r : ℕ) : ℂ :=
  P.ratioAB r ^ 2 + P.ratioAB r + 1 + P.ratioBA r + P.ratioBA r ^ 2

theorem unitary_power (r : ℕ) :
    star (P.α ^ r + P.β ^ r) = (P.α ^ r)⁻¹ + (P.β ^ r)⁻¹ := by
  rw [star_add, star_pow, star_pow]
  rcases P.unitary with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb, inv_pow, inv_pow]
  · rw [ha, hb, inv_pow, inv_pow, add_comm]

theorem ratios (r : ℕ) :
    (P.squared r : ℂ) = 2 + P.ratioAB r + P.ratioBA r :=
  satake_ratio (P.α ^ r) (P.β ^ r) (pow_ne_zero r P.left_ne)
    (pow_ne_zero r P.right_ne) (P.unitary_power r)

theorem power_identities (r : ℕ) :
    (adj (P.squared r) : ℂ) = P.ratioAB r + 1 + P.ratioBA r ∧
    (fourth (P.squared r) : ℂ) = P.fourthAt r ∧
    P.squared (r * 2) = (P.squared r - 2)^2 := by
  have hw : P.ratioAB r * P.ratioBA r = 1 := by
    unfold ratioAB ratioBA
    rw [div_mul_div_cancel₀ (pow_ne_zero r P.right_ne), div_self (pow_ne_zero r P.left_ne)]
  have hd : (P.squared (r * 2) : ℂ) = 2 + P.ratioAB r ^ 2 + P.ratioBA r ^ 2 := by
    rw [P.ratios]
    simp only [ratioAB, ratioBA, pow_mul, div_pow]
  exact BX01 (P.ratioAB r) (P.ratioBA r) (P.squared r) (P.squared (r * 2))
    hw (P.ratios r) hd

end SatakePair

variable {ι : Type*} {s : Prop}

/-- An arbitrary indexing of common unramified places and powers, closed
under doubling. The two sides of the comparison have the same index j. -/
theorem traceLawsOfSatake (P Q : ι → SatakePair) (r : ι → ℕ)
    (doublingIndex : ∀ i, ∃ j, P j = P i ∧ Q j = Q i ∧ r j = r i * 2)
    (matchFourth : s → ∀ i, (P i).fourthAt (r i) = (Q i).fourthAt (r i)) :
    TraceLaws (fun i => (P i).squared (r i)) (fun i => (Q i).squared (r i)) s := by
  constructor
  · intro i
    exact sq_nonneg ‖(P i).α ^ r i + (P i).β ^ r i‖
  · intro i
    exact sq_nonneg ‖(Q i).α ^ r i + (Q i).β ^ r i‖
  · intro hs i
    apply Complex.ofReal_injective
    exact ((P i).power_identities (r i)).2.1.trans
      ((matchFourth hs i).trans ((Q i).power_identities (r i)).2.1.symm)
  · intro _ i
    obtain ⟨j, hP, hQ, hr⟩ := doublingIndex i
    refine ⟨j, ?_, ?_⟩
    · change (P j).squared (r j) = ((P i).squared (r i) - 2)^2
      rw [hP, hr]
      exact ((P i).power_identities (r i)).2.2
    · change (Q j).squared (r j) = ((Q i).squared (r i) - 2)^2
      rw [hQ, hr]
      exact ((Q i).power_identities (r i)).2.2

/-- In the usual prime-power index, (v,n) denotes exponent n+1. -/
def satakeRows (P : ι → SatakePair) (i : ι × ℕ) : ℝ :=
  (P i.1).squared (i.2 + 1)

theorem satakeTraceLaws (P Q : ι → SatakePair)
    (matchFourth : s → ∀ v (n : ℕ), 0 < n → (P v).fourthAt n = (Q v).fourthAt n) :
    TraceLaws (satakeRows P) (satakeRows Q) s := by
  refine traceLawsOfSatake (ι := ι × ℕ) (fun i => P i.1) (fun i => Q i.1)
    (fun i => i.2 + 1) ?_ ?_
  · rintro ⟨v,n⟩
    refine ⟨(v,n*2+1), rfl, rfl, ?_⟩
    change n * 2 + 1 + 1 = (n + 1) * 2
    omega
  · exact fun hs i => matchFourth hs i.1 (i.2 + 1) (Nat.succ_pos _)

/-- The equality input used for the diagonal cases of BX02. -/
theorem TraceLaws.agree {x y : ι → ℝ} (h : TraceLaws x y s) (i j : Label)
    (e : coincide s i j) : row x y i = row x y j := by
  rcases e with rfl | ⟨hs, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · rfl
  · funext a
    exact h.equal hs a
  · funext a
    exact (h.equal hs a).symm

end GL2Improvement
end
