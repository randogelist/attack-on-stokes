import FRONTIER_PRIME.Spine.Aggregate

/-!
The outstanding unconditional construction is finite. At each multiplier pair
it concerns the density of roots of the three forms modulo lcm(d,e), the
quadratic form of the weights, and the error of replacing a finite interval
by complete residue classes. It makes no reference to an infinite series.
-/
noncomputable section
namespace FrontierPrime
open scoped Classical

def residueDensity (a b d e : ℕ) : ℝ :=
  let l := Nat.lcm d e
  (((Finset.range l).filter (fun t => l ∣ forms a b t)).card : ℝ) / (l : ℝ)

/-- Open construction in the finite Selberg sieve. There is one constant
for all windows and all admissible pairs. No conjecture is used here. -/
def TripleWeights : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ a b : ℕ, (a,b) ∈ multiplierPairs (cap X) → ∃ p : Plan X,
      ((trialRange X a b).card : ℝ) * sieveForm p.D p.w (residueDensity a b)
        ≤ A * tripleCost X a b ∧
      ∀ d ∈ p.D, ∀ e ∈ p.D, (p.level : ℝ)^4 *
        |residual (trialRange X a b) (forms a b) ((trialRange X a b).card : ℝ)
          (residueDensity a b) d e| ≤ A * tripleCost X a b

theorem triple_rows_of_weights (hs : TripleWeights) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 4 ≤ Real.log (X : ℝ) →
      ∀ a b : ℕ, (a,b) ∈ multiplierPairs (cap X) →
        (tripleRow X a b : ℝ) ≤ C * tripleCost X a b := by
  obtain ⟨A,hA,N,h⟩ := hs
  refine ⟨2*A,by positivity,N,?_⟩
  intro X hx hl a b hab
  obtain ⟨p,hm,he⟩ := h X hx a b hab
  obtain ⟨⟨ha,_⟩,⟨hb,_⟩,_⟩ := mem_multiplierPairs.mp hab
  have hc : 0 ≤ A * tripleCost X a b :=
    mul_nonneg hA.le (mul_nonneg (unitCost_nonneg hl _)
      (mul_nonneg (price_nonneg _) (price_nonneg _)))
  rw [mul_assoc]
  exact p.upper (triple_subset X a b) (fun _ ht => triple_survives ha hb p ht)
    (Nat.cast_nonneg _) hm (p.error hc he)

theorem triple_block_rows (hs : TripleWeights) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 1 ≤ X → 4 ≤ Real.log (X : ℝ) →
      (((Finset.Ioc X (2*X)).filter deep).card : ℝ) ≤
        C * unitCost 3 X * Real.log (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨A,hA,N,h⟩ := triple_rows_of_weights hs
  obtain ⟨K,hK,hk⟩ := price_at_cap
  refine ⟨2 + A * K ^ 2, by positivity, N, ?_⟩
  intro X hn hx hl
  have hu := unitCost_nonneg hl 3
  have hu' := mul_nonneg hA.le hu
  have hsml : (smallAncestors X (cap X) : ℝ) ≤
      2 * unitCost 3 X * Real.log (Real.log (X : ℝ)) ^ 2 := by
    refine (small_cost hx hl).trans ?_
    rw [show 2 * (X : ℝ) / Real.log (X : ℝ)^3 = 2 * unitCost 3 X by
      unfold unitCost; ring]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) hu)
      (one_le_pow₀ (loglog_one hx hl))
  have hsieve : (tripleCount X (cap X) : ℝ) ≤
      A * unitCost 3 X * (K * Real.log (Real.log (X : ℝ)))^2 := by
    unfold tripleCount
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ z ∈ multiplierPairs (cap X),
          A * unitCost 3 X * (price z.1 * price z.2) := by
        refine Finset.sum_le_sum ?_
        rintro ⟨a,b⟩ hab
        simpa only [tripleCost, mul_assoc] using h X hn hl a b hab
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hu'
        refine (sum_pairs _).trans ?_
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => price_nonneg i) (hk X hx hl) 2
  have hd : (((Finset.Ioc X (2*X)).filter deep).card : ℝ) ≤
      (smallAncestors X (cap X) : ℝ) + (tripleCount X (cap X) : ℝ) := by
    exact_mod_cast deep_card_le X (cap X) (cap_pos hx hl)
  exact (hd.trans (add_le_add hsml hsieve)).trans_eq (by ring)

end FrontierPrime
end
