import FRONTIER_PRIME.Spine.Diagonal
import FRONTIER_PRIME.Spine.ThreeForms
import FRONTIER_PRIME.Spine.Kummer

/-!
Alternative, constructive input format for the two finite sieve constructions.
Supply the divisor transform, its normalization and a lower bound on the
truncated mass. The main quadratic bounds are then automatic.
-/
noncomputable section
namespace FrontierPrime

theorem Diagonal.main_le {X : ℕ} {p : Plan X} {G : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : Diagonal p G w) {Y B : ℝ} (hY : Y ≤ B * (∑ j ∈ p.D, w j)) :
    Y * sieveForm p.D p.w G ≤ B := by
  rw [h.form_eq, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ h.mass_pos).mpr hY

def TripleDiagonalData : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ a b : ℕ, (a,b) ∈ multiplierPairs (cap X) → ∃ p : Plan X, ∃ w : ℕ → ℝ,
      Nonempty (Diagonal p (residueDensity a b) w) ∧
      ((trialRange X a b).card : ℝ) ≤ A * tripleCost X a b * (∑ j ∈ p.D, w j) ∧
      ∀ d ∈ p.D, ∀ e ∈ p.D, (p.level : ℝ)^4 *
        |residual (trialRange X a b) (forms a b) ((trialRange X a b).card : ℝ)
          (residueDensity a b) d e| ≤ A * tripleCost X a b

def SplitDiagonalData : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m → ∃ p : Plan X, ∃ w : ℕ → ℝ,
      Nonempty (Diagonal p splitDensity w) ∧
      (∀ d ∈ p.D, goodIndex m p.level d) ∧
      splitScale X m ≤ A * splitCost X m * (∑ j ∈ p.D, w j)

theorem triple_weights_of_diagonal (h : TripleDiagonalData) : TripleWeights := by
  obtain ⟨A,hA,N,hN⟩ := h
  refine ⟨A,hA,N,?_⟩
  intro X hx a b hab
  obtain ⟨p,w,⟨hc⟩,hy,he⟩ := hN X hx a b hab
  exact ⟨p,hc.main_le hy,he⟩

theorem split_weights_of_diagonal (h : SplitDiagonalData) : SplitWeights := by
  obtain ⟨A,hA,N,hN⟩ := h
  refine ⟨A,hA,N,?_⟩
  intro X hx m hm
  obtain ⟨p,w,⟨hc⟩,hg,hy⟩ := hN X hx m hm
  exact ⟨p,hg,hc.main_le hy⟩

end FrontierPrime
end
