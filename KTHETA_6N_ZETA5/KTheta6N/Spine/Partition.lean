import KTheta6N.Spine.MoRateAmend
import KTheta6N.Spine.RateSemanticClose
import KTheta6N.Spine.MiddleRate

/-!
# Middle prime sums for the fixed 6n determinant

The half-open cells [a,b) correspond exactly to n/b < p ≤ n/a. Their
prime sums concatenate at the natural floors even when two adjacent
floors coincide. Cell shapes suffice for integrability, so the limit
does not require a separate endpoint estimate or any certificate data.
The arithmetic lower bound also uses the exact sum of the cell values.
-/

open Filter Topology MeasureTheory KTheta
open scoped BigOperators

namespace KTheta6N
noncomputable section

/-- Only geometric data and pointwise identities for the actual profile. -/
structure ProfilePartition where
  N : ℕ
  cut : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  first : cut 0 = 1/3
  last : cut N = 108
  incr : ∀ i < N, cut i < cut (i+1)
  shape : ∀ i < N, ∀ x ∈ Set.Ico (cut i) (cut (i+1)),
    NextProof.Rate.profile x = A i + B i / x

namespace ProfilePartition

variable (P : ProfilePartition)

theorem cut_mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ P.N) :
    P.cut i ≤ P.cut j := by
  revert hij hj
  induction j with
  | zero =>
      intro hi _
      have h : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      intro hi hj
      by_cases h : i = j + 1
      · subst i
        exact le_rfl
      · exact (ih (by omega) (by omega)).trans (P.incr j (by omega)).le

theorem positive (i : ℕ) (hi : i ≤ P.N) : 0 < P.cut i := by
  have h : 0 < P.cut 0 := by rw [P.first]; norm_num
  exact h.trans_le (P.cut_mono 0 i (Nat.zero_le i) hi)

theorem openShape (i : ℕ) (hi : i < P.N) :
    ∀ x ∈ Set.Ioo (P.cut i) (P.cut (i+1)),
      NextProof.Rate.profile x = P.A i + P.B i / x :=
  fun x hx => P.shape i hi x ⟨hx.1.le, hx.2⟩

/-- The integrable comparison function need only agree on the interior. -/
theorem integrableCell (i : ℕ) (hi : i < P.N) :
    IntervalIntegrable (fun x : ℝ => NextProof.Rate.profile x / x^2)
      volume (P.cut i) (P.cut (i+1)) := by
  have ha := P.positive i hi.le
  have hab := P.incr i hi
  have hx : ∀ x ∈ Set.uIcc (P.cut i) (P.cut (i+1)), 0 < x := by
    intro x h
    rw [Set.uIcc_of_le hab.le] at h
    exact ha.trans_le h.1
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℤ))
      volume (P.cut i) (P.cut (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.zpow₀ (-2) (fun x h => Or.inl (hx x h).ne')
  have h3 : IntervalIntegrable (fun x : ℝ => x ^ (-3 : ℤ))
      volume (P.cut i) (P.cut (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.zpow₀ (-3) (fun x h => Or.inl (hx x h).ne')
  apply ((h2.const_mul (P.A i)).add (h3.const_mul (P.B i))).congr_uIoo
  rw [Set.uIoo_of_le hab.le]
  intro x h
  have hx0 : x ≠ 0 := (ha.trans h.1).ne'
  change P.A i * x ^ (-2 : ℤ) + P.B i * x ^ (-3 : ℤ) =
    NextProof.Rate.profile x / x^2
  rw [P.openShape i hi x h]
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hx0] <;> ring

theorem integrablePrefix (i : ℕ) (hi : i ≤ P.N) :
    IntervalIntegrable (fun x : ℝ => NextProof.Rate.profile x / x^2)
      volume (P.cut 0) (P.cut i) :=
  IntervalIntegrable.trans_iterate (a := P.cut) (n := i)
    (fun j hj => P.integrableCell j (hj.trans_le hi))

/-- The same cuts split the prime sum at every n, including n = 0. -/
theorem scaled_eq_sum (n : ℕ) :
    Advance.Rate.scaledWeightedProfile n =
      ∑ i ∈ Finset.range P.N,
        RatePrimeClose.profileCellSum n (P.cut i) (P.cut (i+1)) / (n : ℝ)^2 := by
  have hw : P3MidRate.weightedProfile Advance.Rate.sampledProfile n =
      RatePrimeClose.profileCellSum n (1/3) 108 :=
    MoRateAmend.weightedProfile_eq_window Advance.Rate.sampledProfile n
  rw [Advance.Rate.scaledWeightedProfile, hw, ← P.first, ← P.last,
    MoRateAmend.profileCellSum_partition n P.N P.cut P.positive P.cut_mono,
    Finset.sum_div]

theorem rate_eq_sum :
    NextProof.Rate.profileRate =
      ∑ i ∈ Finset.range P.N,
        (∫ x in P.cut i..P.cut (i+1), NextProof.Rate.profile x / x^2) := by
  unfold NextProof.Rate.profileRate
  rw [← P.first, ← P.last]
  exact RateSemanticClose.integral_finite_partition _ P.cut P.N
    P.integrablePrefix P.integrableCell

include P in
/-- The project PNT is applied separately on each inverse window. -/
theorem tendsto :
    Tendsto Advance.Rate.scaledWeightedProfile atTop
      (𝓝 NextProof.Rate.profileRate) := by
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range P.N,
      RatePrimeClose.profileCellSum n (P.cut i) (P.cut (i+1)) / (n : ℝ)^2)
      atTop (𝓝 (∑ i ∈ Finset.range P.N,
        (∫ x in P.cut i..P.cut (i+1), NextProof.Rate.profile x / x^2))) := by
    apply tendsto_finsetSum
    intro i hi
    have hi' : i < P.N := Finset.mem_range.mp hi
    exact RatePrimeClose.profileCellSum_tendsto_integral
      (P.cut i) (P.cut (i+1)) (P.A i) (P.B i)
      (P.positive i hi'.le) (P.incr i hi') (P.shape i hi')
  rw [P.rate_eq_sum]
  exact hsum.congr' (Eventually.of_forall fun n => (P.scaled_eq_sum n).symm)

/-- The remaining finite certificate identity contains no integral or limit. -/
def Matches : Prop :=
  (NextThree.Rate.pieceTotal : ℝ) = ∑ i ∈ Finset.range P.N,
    RateSemanticClose.cellValue (P.cut i) (P.cut (i+1)) (P.A i) (P.B i)

theorem pieceTotal_eq_profileRate (hdata : P.Matches) :
    (NextThree.Rate.pieceTotal : ℝ) = NextProof.Rate.profileRate :=
  RateSemanticClose.pieceTotal_eq_profileRate_of_cells P.N P.cut P.A P.B
    P.first P.last (fun i hi => P.positive i hi.le) P.incr P.openShape
    P.integrablePrefix P.integrableCell hdata

theorem inputs (hdata : P.Matches) :
    Tendsto Advance.Rate.scaledWeightedProfile atTop (𝓝 NextProof.Rate.profileRate) ∧
      (NextThree.Rate.pieceTotal : ℝ) ≤ NextProof.Rate.profileRate :=
  ⟨P.tendsto, (P.pieceTotal_eq_profileRate hdata).le⟩

/-- The actual local comparison is supplied by the existing mesh proof. -/
theorem middleRate (hdata : P.Matches) :
    RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)) :=
  KTheta6N.middleRate P.tendsto (P.pieceTotal_eq_profileRate hdata).le

end ProfilePartition
end
end KTheta6N
