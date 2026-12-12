import KTheta6N.Spine.P6Profile

/-!
Candidate finite counting bridge for the high-prime factorial model.
No Lean compiler or axiom audit has checked these proofs. The separate
identification of `integerScaffold` with the seven-strip profile remains.
-/

namespace KTheta.Phase7.Profile

open scoped BigOperators
open KTheta.Normalization.Profile
open KTheta.Phase5.Profile

noncomputable section

/-- The relevant threshold set is an explicit half-open integer interval. -/
theorem threshold_filter (m K : ℕ) (hK : 0 < K) :
    (Finset.Ico 1 m).filter (fun j => K ≤ 2*j) =
      Finset.Ico ((K+1)/2) m := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

/-- Counting a threshold gives a clipped half difference, including when
the threshold is above the interval. -/
theorem threshold_count (m K : ℕ) (hK : 0 < K) :
    (∑ j ∈ Finset.Ico 1 m, (if K ≤ 2*j then (1 : ℤ) else 0)) =
      max 0 ((2*(m : ℤ) - (K : ℤ))/2) := by
  rw [← Finset.sum_filter, threshold_filter m K hK]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  omega

/-- The one-digit valuation sum is the exact clipped finite-count model. -/
theorem sigma_eq_floor_model (n p : ℕ) (hn : 2 ≤ n)
    (hp : p.Prime) (hhigh : 3*n < p) :
    sigma n p = sigmaFloorModel n p := by
  have hp0 : 0 < p := hp.pos
  have hs : (∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ)) =
      max 0 ((12*(n : ℤ) - (p : ℤ))/2) +
      max 0 ((12*(n : ℤ) - 2*(p : ℤ))/2) +
      max 0 ((12*(n : ℤ) - 3*(p : ℤ))/2) := by
    have he : ∀ j ∈ Finset.Ico 1 (6*n),
        (((2*j)/p : ℕ) : ℤ) =
          (if p ≤ 2*j then (1 : ℤ) else 0) +
          (if 2*p ≤ 2*j then (1 : ℤ) else 0) +
          (if 3*p ≤ 2*j then (1 : ℤ) else 0) := by
      intro j hj
      have hj' := (Finset.mem_Ico.mp hj).2
      have hd := KTheta.Phase6.Profile.quotient_below_four p (2*j) hp0 (by omega)
      rw [hd]
      split_ifs <;> norm_num
    calc
      _ = ∑ j ∈ Finset.Ico 1 (6*n),
          ((if p ≤ 2*j then (1 : ℤ) else 0) +
           (if 2*p ≤ 2*j then (1 : ℤ) else 0) +
           (if 3*p ≤ 2*j then (1 : ℤ) else 0)) := by
             exact Finset.sum_congr rfl he
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          threshold_count (6*n) p hp0,
          threshold_count (6*n) (2*p) (by omega),
          threshold_count (6*n) (3*p) (by omega)]
        push_cast
        ring
  rw [KTheta.Phase6.Profile.sigma_high_quotient_sum n p hn hp hhigh, hs]
  rfl

/-- The frozen lower bound now needs no separate sigma-model premise.
The relation between the scaffold and the seven strips remains to prove. -/
theorem profile_lower (n p : ℕ) (hn : localThreshold ≤ n)
    (hp : p.Prime) (hhigh : 3*n < p) (hp12 : p < 12*n)
    (hodd : (p : ℤ) % 2 = 1) :
    integerScaffold n p - 1 ≤ L n p := by
  apply profile_lower_of_sigma_model n p hn hhigh hp12 hodd
  apply sigma_eq_floor_model n p (by
    have h : 466561 ≤ n := by simpa [localThreshold] using hn
    omega) hp hhigh

end
end KTheta.Phase7.Profile
