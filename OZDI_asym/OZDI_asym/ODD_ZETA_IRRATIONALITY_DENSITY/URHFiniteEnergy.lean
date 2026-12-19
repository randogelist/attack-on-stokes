import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFinitePanel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHObstruction
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailSamples

/-!
# Certifying a strict energy bound from a finite panel

For a fixed cutoff, the energy depends continuously on the coordinates
at the true centered row. A strict bound there persists on an open
neighborhood, which a sufficiently large panel forces.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.OddDensity
open scoped Topology

def guaranteed (K M : ℕ) (w : ℝ) : Prop :=
  ∃ N : ℕ, ∀ y, Panel K N y →
    (∑ k ∈ Finset.range M, energyTerm (delta (reciprocalRow y)) k) < w

/-- A certificate can quantify over just N real coordinates, with N at least M. -/
theorem guaranteed_fin_iff (K M : ℕ) (w : ℝ) :
    guaranteed K M w ↔ ∃ N : ℕ, M ≤ N ∧ ∀ x : Fin N → ℝ,
      Panel K N (zeroExtend x) →
      (∑ k ∈ Finset.range M, energyTerm (delta (reciprocalRow (zeroExtend x))) k) < w := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + M, by omega, ?_⟩
    intro x hx
    exact hN _ (hx.weaken (by omega))
  · rintro ⟨N, hMN, hN⟩
    refine ⟨N, ?_⟩
    intro y hy
    let z := zeroExtend (fun i : Fin N => y i.val)
    have he (j : ℕ) (hj : j < N) : z j = y j := by simp [z, zeroExtend, hj]
    have hsum : (∑ k ∈ Finset.range M, energyTerm (delta (reciprocalRow z)) k) =
        ∑ k ∈ Finset.range M, energyTerm (delta (reciprocalRow y)) k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN := (Finset.mem_range.mp hk).trans_le hMN
      have hd : delta (reciprocalRow z) k = delta (reciprocalRow y) k := by
        unfold delta
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hkN
        rw [reciprocalRow, reciprocalRow, he j hjN]
      unfold energyTerm
      rw [hd]
    rw [← hsum]
    exact hN (fun i => y i.val) hy.truncate

theorem panel_sum_continuous {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → (ℕ → ℝ) → E) (hf : ∀ j, ContinuousAt (f j) centered) (N : ℕ) :
    ContinuousAt (fun y => ∑ j ∈ Finset.range N, f j y) centered := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact continuousAt_const
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf N)

private theorem reciprocal_continuous (j : ℕ) :
    ContinuousAt (fun y => reciprocalRow y j) centered := by
  have hp : 0 < 1 + centered j := add_pos_of_pos_of_nonneg zero_lt_one (centered_tail.1 j)
  have hc : ContinuousAt (fun y : ℕ → ℝ => 1 + y j) centered :=
    continuousAt_const.add (continuous_apply j).continuousAt
  exact Complex.continuous_ofReal.continuousAt.comp (hc.inv₀ hp.ne')

private theorem delta_reciprocal_continuous (k : ℕ) :
    ContinuousAt (fun y => delta (reciprocalRow y) k) centered := by
  refine panel_sum_continuous
    (fun j y => (k.choose j : ℂ) * (-1 : ℂ) ^ j * reciprocalRow y j) ?_ (k + 1)
  intro j
  exact continuousAt_const.mul (reciprocal_continuous j)

theorem finite_energy_continuous (M : ℕ) :
    ContinuousAt (fun y => ∑ k ∈ Finset.range M, energyTerm (delta (reciprocalRow y)) k)
      centered := by
  refine panel_sum_continuous (fun k y => energyTerm (delta (reciprocalRow y)) k) ?_ M
  intro k
  have hc := (delta_reciprocal_continuous k).norm
  simp only [energyTerm, pow_two]
  exact continuousAt_const.mul (hc.mul hc)

theorem guaranteed_iff (K M : ℕ) (w : ℝ) :
    guaranteed K M w ↔
      (∑ k ∈ Finset.range M, energyTerm (delta (samples riemannZeta)) k) < w := by
  constructor
  · rintro ⟨N, h⟩
    simpa only [true_row] using h centered (centered_panel K N)
  · intro hw
    let E (y : ℕ → ℝ) := ∑ k ∈ Finset.range M, energyTerm (delta (reciprocalRow y)) k
    have he : E centered < w := by simpa only [E, true_row] using hw
    have hc : Tendsto E (𝓝 centered) (𝓝 (E centered)) := finite_energy_continuous M
    have hn : E ⁻¹' Set.Iio w ∈ 𝓝 centered := hc (Iio_mem_nhds he)
    obtain ⟨U, hU, ho, hcU⟩ := mem_nhds_iff.mp hn
    obtain ⟨N, hN⟩ := panel_open K ho hcU
    exact ⟨N, fun y hy => hU (hN y hy)⟩

/-- The strict finite-panel test is equivalent to the original subpower bound. -/
theorem frequent_guaranteed_iff (K : ℕ) :
    FrequentTest (guaranteed K) ↔ Subpower (delta (samples riemannZeta)) := by
  let u := energyTerm (delta (samples riemannZeta))
  have hu : ∀ i, 0 ≤ u i := fun i => by unfold u energyTerm; positivity
  constructor
  · intro h
    have hz : PrefixSmall (fun _ => 0) := fun _ _ => ⟨0, le_rfl, fun _ => by simp⟩
    refine prefix_of_frequent (R := guaranteed K) hu (fun _ => le_rfl) hz ?_ h
    intro M w hw
    have hs : (∑ i ∈ Finset.range M, u i) < w := (guaranteed_iff K M w).mp hw
    have h₀ : 0 ≤ ∑ i ∈ Finset.range M, u i := Finset.sum_nonneg fun i _ => hu i
    simp only [Finset.sum_const_zero, add_zero]
    linarith only [hs, h₀]
  · intro h
    apply frequent_of_logLower univ_log_pos
    intro t ht
    obtain ⟨C, hC, hc⟩ := PrefixSmall.all (u := u) h hu t ht
    refine ⟨C + 1, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    intro _
    apply (guaranteed_iff K M _).mpr
    have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    exact (hc M).trans_lt (mul_lt_mul_of_pos_right (lt_add_one C)
      (Real.rpow_pos_of_pos hp t))

theorem rh_of_guaranteed (K : ℕ) (h : FrequentTest (guaranteed K)) : RiemannHypothesis :=
  zeta_of_quarter (subpower_quarter ((frequent_guaranteed_iff K).mp h))

#print axioms finite_energy_continuous
#print axioms guaranteed_fin_iff
#print axioms guaranteed_iff
#print axioms frequent_guaranteed_iff
#print axioms rh_of_guaranteed

end Secondgen.Admission.OddURH

end
