import RHRedPrimeRoot.RRProfile.Joint.Spine.Spectrum
import RHRedPrimeRoot.RRProfile.Joint.Spine.Decay
import RHRedPrimeRoot.RRProfile.BX25.main

/-! A second inverse column isolates the multiplicity at the chosen height.
This limit uses absolute summability and does not require uniform separation. -/
set_option autoImplicit false
noncomputable section

namespace RHRedPrimeRoot.RRProfile.Joint.Spectrum

open RHRedPrimeRoot.RRProfile.BX22
open RHRedPrimeRoot.RRProfile.BX25
open Filter
open scoped Topology Classical

variable {ι : Type*} (s : Spectrum ι)

/-- The limit retains exactly those zeros at the height under study. -/
theorem center_limit {p : ℕ} (hp : 1 < p) (hon : s.OnLine) :
    Tendsto (fun n => lastMoment p n s.a s.w) atTop
      (𝓝 (∑' i, if s.z i = 0 then (s.m i : ℂ) else 0)) := by
  simp_rw [lastMoment_eq hp]
  have ha : Summable fun i => ‖s.a i‖ := s.finiteMass
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n : ℕ => fun i => s.a i * (s.w i)^n)
    (g := fun i => if s.z i = 0 then (s.m i : ℂ) else 0) ha ?_ ?_
  · intro i
    by_cases hz : s.z i = 0
    · simp [w, a, zeroWeight, hz, tendsto_const_nhds]
    · have hdecay : ‖s.w i‖ < 1 := peak_strict (hon i) hz
      have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hdecay).const_mul (s.a i)
      simpa only [if_neg hz, mul_zero] using h
  · refine Eventually.of_forall fun n i => ?_
    have hw : ‖s.w i‖ ≤ 1 := by
      by_cases hz : s.z i = 0
      · simp [w, hz]
      · exact (peak_strict (hon i) hz).le
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

/-- At a zero represented by a single index, the rounded value stabilizes. -/
theorem center_multiplicity {p : ℕ} (hp : 1 < p) (hon : s.OnLine)
    (j : ι) (hj : s.z j = 0) (hu : ∀ i, s.z i = 0 → i = j) :
    ∀ᶠ n in atTop, nearest ‖lastMoment p n s.a s.w‖ = (s.m j : ℤ) := by
  have he : (∑' i, if s.z i = 0 then (s.m i : ℂ) else 0) = (s.m j : ℂ) := by
    rw [tsum_eq_single j]
    · simp [hj]
    · intro i hi
      exact if_neg (fun h => hi (hu i h))
  have hl := s.center_limit hp hon
  rw [he] at hl
  apply nearest_eventually
  simpa using hl.norm

/-- At a height containing no zero the same test eventually gives zero. -/
theorem center_empty {p : ℕ} (hp : 1 < p) (hon : s.OnLine) (h : ∀ i, s.z i ≠ 0) :
    ∀ᶠ n in atTop, nearest ‖lastMoment p n s.a s.w‖ = 0 := by
  apply nearest_eventually
  simpa [h] using (s.center_limit hp hon).norm

#print axioms center_limit
#print axioms center_multiplicity
#print axioms center_empty

end RHRedPrimeRoot.RRProfile.Joint.Spectrum
end
