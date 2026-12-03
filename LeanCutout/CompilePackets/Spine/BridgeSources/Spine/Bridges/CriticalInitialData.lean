import Spine.Bridges.CriticalInitialSmooth
import Spine.Bridges.EuclideanSmoothPath
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

namespace AttackOnStokes.Bridges.CriticalInitialData
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalSmoothingTrace
open scoped ENNReal Interval Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- All integer physical Bessel norms of the original datum suffice for membership of the
one-sided critical smooth core, for arbitrary real order of the native Hilbert chart. -/
theorem of_bessel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}
    (W : Radius M) (s : ℝ) (a : H M)
    (all : ∀ k : ℕ, MemLp (fun ξ => M.m ξ ^ ((k:ℝ)/2) • coefficients M s a ξ) 2 M.μ) :
    CriticalInitialSmooth.SmoothData W a := by
  intro j
  obtain ⟨k,hk⟩ := exists_nat_ge ((j:ℝ)+1+s)
  apply (all k).norm.mono' (((W.meas.pow_const j).aestronglyMeasurable).smul
    (M.meas.sqrt.aestronglyMeasurable.smul (Lp.memLp a.val).1))
  apply Filter.Eventually.of_forall
  intro ξ
  have hm := M.one_le ξ
  have hp := zero_lt_one.trans_le hm
  have hpow : W.ρ ξ^j * Real.sqrt (M.m ξ) ≤ M.m ξ ^ (((k:ℝ)-s)/2) := calc
    _ ≤ (Real.sqrt (M.m ξ))^j * Real.sqrt (M.m ξ) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (W.nonneg _) (W.bound _) j) (Real.sqrt_nonneg _)
    _ = M.m ξ^(((j:ℝ)+1)/2) := by
      rw [←pow_succ,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hp.le]
      congr 1; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  change ‖W.ρ ξ^j • (Real.sqrt (M.m ξ) • a.val ξ)‖ ≤
    ‖M.m ξ^((k:ℝ)/2) • (M.m ξ^(-s/2) • a.val ξ)‖
  simp only [norm_smul,Real.norm_of_nonneg (pow_nonneg (W.nonneg _) _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  rw [←mul_assoc,←mul_assoc,←Real.rpow_add hp]
  rw [show (k:ℝ)/2 + -s/2 = ((k:ℝ)-s)/2 by ring]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- The repository's physical Euclidean smooth data, given by a solenoidal Fourier
spectrum in every integer Bessel space, satisfy the critical smooth-data condition. -/
theorem euclidean {d : ℕ} (s : ℝ) {a : H (FourierTrace.euclidean d)}
    (ha : a ∈ EuclideanHeat.smoothData s) :
    CriticalInitialSmooth.SmoothData (physical _ true) a := by
  obtain ⟨b,hb⟩ := ha
  apply of_bessel _ s a
  intro k
  apply memLp_piLp_iff.mpr
  intro i
  apply (memLp_congr_ae ?_).mp (b.orders k i)
  filter_upwards [hb i] with ξ h
  change ((EuclideanSobolev.weight ξ)^((k:ℝ)/2) : ℝ) • b.val i ξ =
    (FourierTrace.euclidean d).m ξ^((k:ℝ)/2) • coefficients _ s a ξ i
  rw [h]
  rfl

#print axioms of_bessel
#print axioms euclidean

end
end AttackOnStokes.Bridges.CriticalInitialData
