import CollatzDeltaOne.PrimeTransfer.ReserveGain
import CollatzMonks.R5.Certificate.Density
import CollatzMonks.R5.Certificate.FirstCRT
import CollatzMonks.R5.Certificate.PhaseWindow

/-!
Prime-root Bernoulli test for the R5 liminf, using the original BX-38 weight.
For each finite window, all sums use the same phase. Compactness only
requires fixed-phase PRT. CRT uses one separated cutoff per precision.
The existence of a cofinal family of passing shells remains open.
-/
noncomputable section
namespace CollatzMonks.R5.Certificate
open AnnihilatorPNT Filter Topology
open CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem same_roots (r : ℕ) : IsPrimeRoot r ↔ Agreement.Root r := by
  rfl

theorem same_check (r : ℕ) : Agreement.rootCheck r = true ↔ IsPrimeRoot r :=
  (Agreement.rootCheck_iff r).trans (same_roots r).symm

private theorem fixed_phase (u : ℝ) : Phase (fun _ => u) u := by
  simpa [Phase] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

private theorem restrict_nat {u c : ℝ} (h : Slope .roots (fun _ => u) c) :
    Tendsto (fun X : ℕ => rootMean X u) atTop (𝓝 c) := by
  unfold Slope at h
  exact h.comp tendsto_natCast_atTop_atTop

variable (hv : LinearEquidistribution) (hap : AP primeWeight) (hu : UnitMoment)
  (hs : Thin .roots)
include hv hap hu hs

theorem zero_phase : Tendsto (fun X : ℕ => rootMean X 0) atTop (𝓝 (1/6)) := by
  have law := PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT hv hap hu hs (fixed_phase 0)
  have he : rationalSlope 0 = 1/6 := by norm_num [rationalSlope]
  rw [← he]
  exact restrict_nat (law.2.1 0 (by norm_num)).1

theorem positive_phase (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) :
    ∃ c : ℝ, c ≤ 1/36 ∧ Tendsto (fun X : ℕ => rootMean X a) atTop (𝓝 c) := by
  have law := PRIME_ROOT_BERNOULLI_ANNIHILATOR_PNT hv hap hu hs (fixed_phase a)
  by_cases hir : Irrational a
  · exact ⟨0, by norm_num, restrict_nat (law.1 hir).1⟩
  · have hr : ∃ q : ℚ, (q : ℝ) = a := not_not.mp hir
    obtain ⟨q,hq⟩ := hr
    refine ⟨rationalSlope q, rational_gap_sharp q ?_ ?_, restrict_nat (law.2.1 q hq.symm).1⟩
    · rwa [hq]
    · rwa [hq]

theorem prt_iff_liminf : Windows rootMean ↔ liminf misses atTop = 0 := by
  refine windows_iff rootMean continuous_rootMean ?_ ?_
  · exact (tendsto_order.mp (zero_phase hv hap hu hs)).1 _ (by norm_num)
  · intro a ha hb
    obtain ⟨c,hc,ht⟩ := positive_phase hv hap hu hs a ha hb
    exact (tendsto_order.mp ht).2 _ (by linarith only [hc])

/-- Fixed-phase PRT supplies the zero-phase input for constructing witnesses.
It does not supply uniform separation for moving phases. -/
theorem crt_zeroMass : CRT.ZeroMass := by
  intro L
  have hz : ∀ᶠ X in atTop, (1 : ℝ) / 25 < rootMean X 0 :=
    (tendsto_order.mp (zero_phase hv hap hu hs)).1 _ (by norm_num)
  exact ((eventually_ge_atTop L).and hz).exists

theorem crt_iff_windows (gap : CRT.UniformGap) : CRT ↔ Windows rootMean :=
  (CRT.iff_liminf gap (crt_zeroMass hv hap hu hs)).trans (prt_iff_liminf hv hap hu hs).symm

/-- All analytic inputs and the unbounded family of windows are explicit. -/
theorem main (hw : Windows rootMean) :
    CollatzDensity.OrdinaryCollatz ∧ CofinalCertificates := by
  have hz := (prt_iff_liminf hv hap hu hs).mp hw
  exact ⟨ordinary_of_liminf hz, certificates_of_liminf hz⟩

#print Windows
#print CRT
#print CRTWitness
#print CRTSeparates
#print CRT.LowerBound
#print CRT.UniformGap
#print CRT.Recurs
#print CRT.TenOften
#check CRT.density_of_recurs
#check CRT.ten_gap
#check CRT.ten_separates
#check CRT.ten_small
#check CRT.ten_density
#check ReserveGain.density
#print axioms CRT.density_of_recurs
#print axioms CRT.mean_ten
#print axioms CRT.ten_at_zero
#print axioms CRT.ten_gap
#print axioms CRT.ten_separates
#print axioms CRT.ten_small
#print axioms CRT.ten_density
#print axioms ReserveGain.gain
#print axioms ReserveGain.density
#check first_crt_witness
#print axioms first_crt_witness
#check CRTWitness.integer
#check CRT.to_liminf
#check CRT.close
#check CRT.certificates
#check CRT.iff_lowerBound
#check CRT.iff_liminf
#check CRT.of_CX_0
#check crt_iff_windows
#print axioms CRTWitness.integer
#print axioms CRT.to_liminf
#print axioms CRT.close
#print axioms CRT.certificates
#print axioms CRT.iff_lowerBound
#print axioms CRT.iff_liminf
#print axioms CRT.of_CX_0
#print axioms crt_iff_windows
#print rootMean
#print CofinalCertificates
#check prt_iff_liminf
#check main
#print axioms same_check
#print axioms rational_gap_sharp
#print axioms windows_iff
#print axioms zero_phase
#print axioms positive_phase
#print axioms prt_iff_liminf
#print axioms main
end CollatzMonks.R5.Certificate
end
