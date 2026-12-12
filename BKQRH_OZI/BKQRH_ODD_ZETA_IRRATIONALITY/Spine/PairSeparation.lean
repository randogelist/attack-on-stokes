import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.TailExpansion

/-!
One separated pair suffices at each factorial level. In the direction
from such pairs to irrationality there is no assumption about prime
distribution, limit existence, the continuation, or zeros.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

/-- Distance of the difference of two finite harmonic phases to ℤ. -/
def phaseGap (k p q : ℕ) : ℝ :=
  let x := primePhase k p - primePhase k q
  |x - (round x : ℝ)|

/-- One pair of primes at every level. The cutoff may depend on the level. -/
def SeparatedPairs (k : ℕ) (δ : ℝ) : Prop :=
  ∀ j : ℕ, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    (j+1).factorial ∣ p-1 ∧ (j+1).factorial ∣ q-1 ∧ δ < phaseGap k p q

private theorem residue_as_int {d p : ℕ} (hp : 1 < p) (h : d ∣ p-1) :
    (d : ℤ) ∣ (p : ℤ) - 1 := by
  have he : (d : ℤ) ∣ ((p-1 : ℕ) : ℤ) := by exact_mod_cast h
  rwa [Nat.cast_sub hp.le, Nat.cast_one] at he

/-- An integer polynomial divided by d has the same fractional part on
both arguments. Thus the gap is bounded by the two individual errors. -/
theorem phaseGap_le_errors (k p q d : ℕ) (T : Polynomial ℤ)
    (hd : 0 < d) (hp : 1 < p) (hq : 1 < q)
    (hp' : d ∣ p-1) (hq' : d ∣ q-1) :
    phaseGap k p q ≤
      |primePhase k p - polyValue T p / (d : ℝ)| +
      |primePhase k q - polyValue T q / (d : ℝ)| := by
  have hdiv : (d : ℤ) ∣ (p : ℤ) - (q : ℤ) := by
    have hs := dvd_sub (residue_as_int hp hp') (residue_as_int hq hq')
    rwa [show (p : ℤ) - 1 - ((q : ℤ) - 1) = (p : ℤ) - (q : ℤ) by ring] at hs
  obtain ⟨z, hz⟩ := hdiv.trans (Polynomial.sub_dvd_eval_sub (p : ℤ) (q : ℤ) T)
  have he : polyValue T p - polyValue T q = (d : ℝ) * (z : ℝ) := by
    simpa only [polyValue, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℝ)) hz
  have he' : polyValue T p / (d : ℝ) - polyValue T q / (d : ℝ) = (z : ℝ) := by
    rw [← sub_div, he, mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
  refine (round_le (primePhase k p - primePhase k q) z).trans ?_
  rw [← he', sub_sub_sub_comm]
  simpa only [sub_eq_add_neg, abs_neg] using
    abs_add_le (primePhase k p - polyValue T p / (d : ℝ))
      (-(primePhase k q - polyValue T q / (d : ℝ)))

private theorem level_large (j n p : ℕ) (hn : n ≤ j)
    (hp : p.Prime) (hd : (j+1).factorial ∣ p-1) : n ≤ p := by
  have hpos := hp.one_lt
  have hle := Nat.le_of_dvd (show 0 < p-1 by omega) hd
  have hfac := Nat.self_le_factorial (j+1)
  omega

/-- For a rational row, all pairs in every sufficiently late progression
are close, uniformly in the choice of the two primes. -/
theorem rational_gap_small (k : ℕ) (hk : ¬ Irrational (oddValue k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in (atTop : Filter ℕ), ∀ p q : ℕ, p.Prime → q.Prime →
      (j+1).factorial ∣ p-1 → (j+1).factorial ∣ q-1 → phaseGap k p q < δ := by
  obtain ⟨P, D, hd, _, he⟩ := phase_expansion tailExpansion k
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hk
  obtain ⟨T, d, hpos, hm⟩ := rational_model k r P D hd
  rw [hr, hm] at he
  obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp he (δ/2) (half_pos hδ))
  have hnear (p : ℕ) (hp : n ≤ p) :
      |primePhase k p - polyValue T p / (d : ℝ)| < δ/2 := by
    simpa only [Real.dist_eq, sub_zero, polyValue] using hn p hp
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop d] with j hj hj'
  intro p q hp hq hp' hq'
  have hf : d ∣ (j+1).factorial := Nat.dvd_factorial hpos (by omega)
  refine (phaseGap_le_errors k p q d T hpos hp.one_lt hq.one_lt
    (hf.trans hp') (hf.trans hq')).trans_lt ?_
  exact (add_lt_add (hnear p (level_large j n p hj hp hp'))
    (hnear q (level_large j n q hj hq hq'))).trans_eq (add_halves δ)

/-- This implication has only a positive separation and the pair witnesses
as inputs. It does not assert that the infinite family of witnesses exists. -/
theorem irrational_of_separated_pairs {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : SeparatedPairs k δ) : Irrational (riemannZeta (oddOrder k : ℂ)).re := by
  rw [← oddValue_eq_zeta]
  by_contra hk
  obtain ⟨j, hj⟩ := (rational_gap_small k hk hδ).exists
  obtain ⟨p, q, hp, hq, hp', hq', hgap⟩ := h j
  exact (not_lt.mpr (hj p q hp hq hp' hq').le) hgap

/-- A small average yields at least one pair with a large gap. -/
theorem pair_from_average (k j X : ℕ) {δ : ℝ} (hm : 0 < pairMass k j X)
    (ha : pairAverage k 1 j X < 1 - 2*δ) :
    ∃ p ∈ primeWindow j X, ∃ q ∈ primeWindow j X, δ < phaseGap k p q := by
  by_contra! h
  apply (not_le.mpr ha)
  unfold pairAverage
  apply (le_div_iff₀ (pow_pos hm 2)).mpr
  rw [← pairMass_square, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (primeWeight_nonneg k p) (primeWeight_nonneg k q))
  rw [pairKernel, pow_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h p hp q hq) (by norm_num)) 1

/-- Cancellation is used only to construct the pairs in the reverse direction. -/
theorem separated_pairs_of_irrational (hw : ProgressionWeyl) (k : ℕ)
    (hk : Irrational (riemannZeta (oddOrder k : ℂ)).re) {δ : ℝ} (hδ : δ < 1/4) :
    SeparatedPairs k δ := by
  rw [← oddValue_eq_zeta] at hk
  intro j
  have hl : Tendsto (pairAverage k 1 j) atTop (𝓝 (1/2 : ℝ)) := by
    simpa [evaluatedRows, hk, one_add_one_eq_two] using
      pair_irrational (moments_of_polynomial_inputs tailExpansion hw) hk 1 j
  have ha : ∀ᶠ X in atTop, pairAverage k 1 j X < 1 - 2*δ :=
    hl.eventually (gt_mem_nhds (by linarith : (1/2 : ℝ) < 1 - 2*δ))
  obtain ⟨X, hm, hx⟩ := ((pairMass_eventually_pos k j).and ha).exists
  obtain ⟨p, hp, q, hq, hgap⟩ := pair_from_average k j X hm hx
  obtain ⟨_, hp0, hp1⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hq0, hq1⟩ := Finset.mem_filter.mp hq
  exact ⟨p, q, hp0, hq0, hp1, hq1, hgap⟩

theorem separated_pairs_iff (hw : ProgressionWeyl) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hu : δ < 1/4) :
    SeparatedPairs k δ ↔ Irrational (riemannZeta (oddOrder k : ℂ)).re :=
  ⟨irrational_of_separated_pairs hδ, fun hi => separated_pairs_of_irrational hw k hi hu⟩

end BKQ
end
