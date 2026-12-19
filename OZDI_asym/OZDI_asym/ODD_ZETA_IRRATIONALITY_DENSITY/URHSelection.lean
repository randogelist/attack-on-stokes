import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHAnchors

/-!
# Sparse tests for ordinary RH and the fixed universal predicate
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def SampleTest (c : ℕ → ℂ) (M : ℕ) (y : ℝ) : Prop :=
  ∃ a : ℕ → ℕ, Selects M a ∧ (∑ j ∈ Finset.range M, (ratio c (a j))^2) ≤ y

theorem sample_error {c : ℕ → ℂ} (h : SmoothMoments c)
    {M : ℕ} {a : ℕ → ℕ} (ha : Selects M a) :
    |(∑ j ∈ Finset.range M, blockEnergy c j) - 2 * ∑ j ∈ Finset.range M, (ratio c (a j))^2|
      ≤ ∑ j ∈ Finset.range M, blockError j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  exact (h.block (ha j (Finset.mem_range.mp hj))).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem frequent_samples_iff {c : ℕ → ℂ} (h : SmoothMoments c) :
    FrequentTest (SampleTest c) ↔ Cancellation c := by
  rw [← block_iff_cancellation]
  constructor
  · intro ht
    refine prefix_of_frequent (blockEnergy_nonneg _) blockError_nonneg blockError_small ?_ ht
    rintro M y ⟨a,ha,hy⟩
    linarith only [(abs_le.mp (sample_error h ha)).2, hy]
  · intro hb
    apply frequent_of_logLower univ_log_pos
    intro t ht
    obtain ⟨C,hC,hc⟩ := hb.all (blockEnergy_nonneg _) t ht
    obtain ⟨D,hD,hd⟩ := blockError_small.all blockError_nonneg t ht
    refine ⟨(C+D)/2, by positivity, Filter.Eventually.of_forall ?_⟩
    intro M _
    refine ⟨_, selects_square M, ?_⟩
    linarith only [(abs_le.mp (sample_error h (selects_square M))).1, hc M, hd M]

open scoped LSeries.notation ArithmeticFunction.Moebius

theorem smooth_zeta : SmoothMoments (delta (samples riemannZeta)) := by
  refine ⟨zeta_major, moment_step (g := ↗μ) ?_ ?_⟩
  · intro j
    have hs : 1 < (3 + 2 * (j:ℂ)).re := by
      simp
      linarith [Nat.cast_nonneg (α := ℝ) j]
    refine LSeriesHasSum_iff.mpr ⟨ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs, ?_⟩
    rw [samples, ← LSeries_one_eq_riemannZeta hs]
    exact (inv_eq_of_mul_eq_one_right (LSeries_one_mul_Lseries_moebius hs)).symm
  · intro n
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one

theorem rh_of_frequent_samples
    (h : FrequentTest (SampleTest (delta (samples riemannZeta)))) : RiemannHypothesis :=
  zeta_of_quarter (subpower_quarter ((cancellation_iff _).mp
    ((frequent_samples_iff smooth_zeta).mp h)))

def EnergyTest (c : ℕ → ℂ) (M : ℕ) (y : ℝ) : Prop :=
  (∑ k ∈ Finset.range M, energyTerm c k) ≤ y

theorem frequent_energy_iff (c : ℕ → ℂ) :
    FrequentTest (EnergyTest c) ↔ Subpower c := by
  have hn : ∀ i, 0 ≤ energyTerm c i := fun i => by unfold energyTerm; positivity
  refine ⟨prefix_of_frequent_direct hn, ?_⟩
  intro h
  apply frequent_of_logLower univ_log_pos
  intro t ht
  obtain ⟨C,hC,hc⟩ := PrefixSmall.all (u := energyTerm c) h hn t ht
  exact ⟨C,hC,Filter.Eventually.of_forall fun M _ => hc M⟩

theorem rh_of_frequent_rational (h : FrequentTest (EnergyTest diag)) : RiemannHypothesis :=
  rh_of_diagonal_energy ((frequent_energy_iff _).mp h)

/-- Each object may choose its own tests. The full prefix option does
not need an estimate on single coefficients of the inverse. -/
theorem universal_of_frequent {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ)
    (hi : ∀ a, HasInverseSeries (F a))
    (hn : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hd : ∀ a (s : ℂ), 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ (F a) s)
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (h : ∀ a, FrequentTest (EnergyTest (delta (samples (F a)))) ∨
      (SmoothMoments (delta (samples (F a))) ∧
        FrequentTest (SampleTest (delta (samples (F a)))))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 := by
  apply universal_of_energy marked F hi hn hd cover
  intro a
  rcases h a with ha | ⟨hs,ha⟩
  · exact (frequent_energy_iff _).mp ha
  · exact (cancellation_iff _).mp ((frequent_samples_iff hs).mp ha)

#print axioms frequent_samples_iff
#print axioms smooth_zeta
#print axioms rh_of_frequent_samples
#print axioms rh_of_frequent_rational
#print axioms universal_of_frequent

end Secondgen.Admission.OddURH

end
