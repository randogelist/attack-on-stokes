import KTheta6N.Spine.N3RateCell
import KTheta6N.Spine.P5Rates

/-!
Uniform bounds for the actual continuum middle-prime class deficit. These
lemmas control the values occurring in the mesh comparison, but do not yet
prove the mesh-integral comparison or the middle-prime rate. The candidate
has not been compiled or theorem-level audited.
-/

namespace KTheta.RateDeficitMesh
noncomputable section

/-- A signed-residue class count is nonnegative for all nonnegative x.
The argument works for every real u, including floor breakpoints. -/
theorem ordinary_count_nonneg (x u : ℝ) (hx : 0 ≤ x) :
    0 ≤ NextProof.Rate.ordinaryCount x u := by
  have h1 : x-u < ((⌊x-u⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h2 : x+u < ((⌊x+u⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hcast : (-1 : ℝ) < (NextProof.Rate.ordinaryCount x u : ℝ) := by
    unfold NextProof.Rate.ordinaryCount
    push_cast
    linarith
  have hint : (-1 : ℤ) < NextProof.Rate.ordinaryCount x u := by
    exact_mod_cast hcast
  omega

/-- In the frozen middle-prime x-range, the scaled ordinary class count
is uniformly bounded. No mesh or continuity assumption is used. -/
theorem ordinary_count_eight_le (x u : ℝ) (hx : x < 108) :
    NextProof.Rate.ordinaryCount (8*x) u ≤ 1728 := by
  have h1 : ((⌊8*x-u⌋ : ℤ) : ℝ) ≤ 8*x-u := Int.floor_le _
  have h2 : ((⌊8*x+u⌋ : ℤ) : ℝ) ≤ 8*x+u := Int.floor_le _
  have hcast : (NextProof.Rate.ordinaryCount (8*x) u : ℝ) < 1729 := by
    unfold NextProof.Rate.ordinaryCount
    push_cast
    linarith
  have hint : NextProof.Rate.ordinaryCount (8*x) u < 1729 := by
    exact_mod_cast hcast
  omega

/-- The frozen continuum middle level is uniformly bounded on x < 108. -/
theorem level_le (x : ℝ) (hx : x < 108) :
    NextProof.Rate.level x ≤ 1942 := by
  have h : ((⌊18*x⌋ : ℤ) : ℝ) ≤ 18*x := Int.floor_le _
  have hcast : (NextProof.Rate.level x : ℝ) < 1943 := by
    unfold NextProof.Rate.level
    push_cast
    linarith
  have hint : NextProof.Rate.level x < 1943 := by exact_mod_cast hcast
  omega

/-- The progression deficit is nonnegative even for negative starting
levels; the maximum in its definition drops all negative slots. -/
theorem progression_nonneg (d : ℤ) :
    0 ≤ NextProof.Rate.progressionDeficit d := by
  unfold NextProof.Rate.progressionDeficit
  let q : ℤ := max 0 ((d+1)/2)
  change 0 ≤ q*d - q*(q-1)
  have hq : 0 ≤ q := le_max_left _ _
  by_cases hz : q = 0
  · simp [hz]
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hdiv : 0 < (d+1)/2 := by
      by_contra h
      have hmax : max (0:ℤ) ((d+1)/2) = 0 := max_eq_left (le_of_not_gt h)
      dsimp [q] at hqpos
      omega
    have hqeq : q = (d+1)/2 := max_eq_right (le_of_lt hdiv)
    have hremain : 0 ≤ d-q+1 := by rw [hqeq]; omega
    have hp := mul_nonneg hq hremain
    nlinarith

/-- Uniform continuum bound on the exact deficit appearing in the frozen
profile. This is a pointwise theorem and includes all jump points. -/
theorem ordinary_deficit_bounds (x u : ℝ) (hx0 : 0 ≤ x) (hx : x < 108) :
    0 ≤ NextProof.Rate.ordinaryDeficit x u ∧
      NextProof.Rate.ordinaryDeficit x u ≤ 4000000 := by
  let d : ℤ := NextProof.Rate.level x - 5*NextProof.Rate.ordinaryCount x u +
    NextProof.Rate.ordinaryCount (8*x) u
  have hc := ordinary_count_nonneg x u hx0
  have hc8 := ordinary_count_eight_le x u hx
  have hl := level_le x hx
  have hd : d ≤ 3671 := by dsimp [d]; omega
  constructor
  · exact progression_nonneg d
  · have hh := Phase5.Rates.ordinary_deficit_uniform d hd
    exact hh

/-- The pointwise bound applies directly at the actual middle-prime scale
`x = n/p`; this is uniform in the mesh location `u`. -/
theorem sampled_deficit_bounds (n p : ℕ) (hp : 0 < p) (hband : n < 108*p)
    (u : ℝ) :
    0 ≤ NextProof.Rate.ordinaryDeficit ((n:ℝ)/(p:ℝ)) u ∧
      NextProof.Rate.ordinaryDeficit ((n:ℝ)/(p:ℝ)) u ≤ 4000000 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hbandR : (n:ℝ) < 108*(p:ℝ) := by exact_mod_cast hband
  apply ordinary_deficit_bounds
  · exact div_nonneg (Nat.cast_nonneg n) hpR.le
  · exact (div_lt_iff₀ hpR).2 hbandR

end
end KTheta.RateDeficitMesh
