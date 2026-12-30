import CollatzDeltaOne.ShortCut.Transfer

/-!
Interface to the finite residue count and the three instances of NC113.
This file separates proofs about the sums from their pending estimates.
-/
namespace CollatzDeltaOne.ShortCut
open Filter Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def GoodCell (i : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y % modulus = i % modulus → 131/1000 ≤ score rank y

def Seed : Prop :=
  ∃ i : ℕ, GoodCell i ∧ reachableViaAffine cutDepth modulus i

def LateControl : Prop :=
  ∀ y ∈ Inverse.layer cutDepth, 131/1000 ≤ score rank y → ComparisonAt y

private theorem realize_cell {d m i : ℕ} (p : reachableViaAffine d m i) :
    ∃ y ∈ Inverse.layer d, y % m = i % m := by
  obtain ⟨_, _, hp, hc⟩ := p
  obtain ⟨y,hy,_,he,_⟩ := lift_offset hp hc
  exact ⟨y,hy,he⟩

theorem node_of_seed (seed : Seed) :
    ∃ y ∈ Inverse.layer cutDepth, 131/1000 ≤ score rank y := by
  obtain ⟨i,hi,hoff⟩ := seed
  obtain ⟨y,hy,he⟩ := realize_cell hoff
  exact ⟨y,hy,hi y (Inverse.layer_positive hy) he⟩

/-- Only one finite cell must survive. No tie-breaking rule is needed. -/
theorem seed_of_average {ι : Type} (s : Finset ι) (res : ι → ℕ) (g : ι → ℝ)
    (hmean : (131/1000:ℝ) * s.card < ∑ i ∈ s, g i)
    (hvalid : ∀ i ∈ s, ∀ y : ℕ, 0 < y → y % modulus = res i % modulus →
      g i ≤ score rank y)
    (haff : ∀ i ∈ s, reachableViaAffine cutDepth modulus (res i)) :
    Seed := by
  obtain ⟨i,hi,hg⟩ : ∃ i ∈ s, 131/1000 ≤ g i := by
    by_contra! h
    apply (not_le_of_gt hmean)
    calc
      _ ≤ ∑ _i ∈ s, (131/1000:ℝ) := sum_le_sum (fun i hi => (h i hi).le)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  exact ⟨res i, fun y hy hm => hg.trans (hvalid i hi y hy hm), haff i hi⟩

/-- NC113 only needs to be used in the indicated directions.
The three real variables stand for the limiting barrier mass and
the two upper envelopes. They need no extra boundedness assumption. -/
theorem comparison_of_estimates {y : ℕ} {a b c : ℝ}
    (h₀ : score rank y - 1/1000 - a ≤ Reserve.fine x * Real.sqrt b + 1/10^30)
    (h₁ : b - a ≤ Reserve.fine (x - 11/50) * Real.sqrt c + 1/10^30)
    (h₂ : c - a ≤ Reserve.coarse (x - 22/50) + 1/10^30)
    (hlim : ∀ᶠ j : ℕ in atTop, a ≤ score j y + 1/1000) :
    ComparisonAt y := by
  unfold ComparisonAt
  filter_upwards [hlim] with j hj
  let v : ℝ := score j y + 1/1000
  change a ≤ v at hj
  have hz (u : ℝ) : 0 ≤ Reserve.fine u := by unfold Reserve.fine; positivity
  have hc : c ≤ high v := by
    unfold high
    linarith only [h₂,hj]
  have hb : b ≤ middle v := by
    have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (hz (x - 11/50))
    unfold middle
    linarith only [h₁,hj,hu]
  have ht := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (hz x)
  change score rank y - 1/1000 ≤ envelope v
  unfold envelope
  linarith only [h₀,hj,ht]

end
end CollatzDeltaOne.ShortCut
