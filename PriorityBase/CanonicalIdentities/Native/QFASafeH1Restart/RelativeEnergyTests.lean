import QFASafeH1Restart.WeakMomentumWindow

namespace MethbokeAddon.QuasiFeffermanA

open Set MeasureTheory QFA.Representation
open scoped Interval Topology

noncomputable section

/-- A compact solenoidal momentum test as a physical L² velocity. -/
def SpatialMomentumTest.toSpatialL2 (f : SpatialMomentumTest) : SpatialL2 :=
  (f.smooth.continuous.memLp_of_hasCompactSupport (p := 2) f.compact_support).toLp f.value

theorem SpatialMomentumTest.pairing_eq_inner (f : SpatialMomentumTest) (u : Velocity) (t : ℝ) :
    f.pairing u t = inner ℝ (u t) f.toSpatialL2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : MemLp f.value 2 volume := f.smooth.continuous.memLp_of_hasCompactSupport f.compact_support
  filter_upwards [hf.coeFn_toLp] with x hx
  change inner ℝ (u t x) (f.value x) = inner ℝ (u t x) ((hf.toLp f.value) x)
  rw [hx]

/-- Comparison with an arbitrary finite sum of compact solenoidal fields and
absolutely continuous time coefficients. All flux terms come from the original
weak equation, including the initial-time boundary term. -/
theorem LerayHopf.finite_test_relative_energy {ν T : ℝ} {a : SpatialL2} {u : Velocity}
    {G : WeakGradient} (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (hT : 0 < T)
    {n : ℕ} (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    let v := fun t => ∑ i, η i t • (f i).toSpatialL2
    ‖u T - v T‖^2 + 2 * ν * (∫ t in (0 : ℝ)..T, gradientEnergy (G t)) ≤
      ‖a - v 0‖^2 + (‖v T‖^2 - ‖v 0‖^2) -
      2 * (∫ t in (0 : ℝ)..T, ∑ i, (deriv (η i) t * (f i).pairing u t +
        η i t * ((f i).convection u t - ν * (f i).dissipation G t))) := by
  let v := fun t => ∑ i, η i t • (f i).toSpatialL2
  have pairing (t : ℝ) : inner ℝ (u t) (v t) = ∑ i, η i t * (f i).pairing u t := by
    simp only [v,inner_sum,real_inner_smul_right,SpatialMomentumTest.pairing_eq_inner]
  have work := h.finite_sum_test_work hν hT f η hη
  rw [← pairing T, ← pairing 0, h.initial] at work
  have energy := h.energy_initial T hT.le
  change ‖u T - v T‖^2 + _ ≤ ‖a - v 0‖^2 + (‖v T‖^2 - ‖v 0‖^2) - _
  rw [norm_sub_sq_real, norm_sub_sq_real]
  dsimp only [velocityEnergy] at energy
  linarith only [energy, work]

/-- The comparison field carried by a finite collection of momentum tests. -/
def finiteTestVelocity {n : ℕ} (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (t : ℝ) : SpatialL2 := ∑ i, η i t • (f i).toSpatialL2

/-- Integrated moving-test, convective and viscous work on the original
whole-space path, up to its physical initial trace. -/
def finiteTestWork {n : ℕ} (ν T : ℝ) (u : Velocity) (G : WeakGradient)
    (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∑ i, (deriv (η i) t * (f i).pairing u t +
    η i t * ((f i).convection u t - ν * (f i).dissipation G t))

private theorem LerayHopf.finiteTestWork_eq {ν T : ℝ} {a : SpatialL2} {u : Velocity}
    {G : WeakGradient} (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (hT : 0 < T)
    {n : ℕ} (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    finiteTestWork ν T u G f η = inner ℝ (u T) (finiteTestVelocity f η T) -
      inner ℝ a (finiteTestVelocity f η 0) := by
  have work := (h.finite_sum_test_work hν hT f η hη).symm
  simpa only [finiteTestVelocity,finiteTestWork,inner_sum,real_inner_smul_right,
    SpatialMomentumTest.pairing_eq_inner, h.initial] using work

/-- A finite-test comparison of two physical Leray–Hopf paths. The endpoint
errors are measured solely on the second path. Both actual gradient energies
remain on the left. No cross-energy or relative-balance assumption is used. -/
theorem LerayHopf.two_path_test_bound {ν T : ℝ} {a b : SpatialL2} {u w : Velocity}
    {G H : WeakGradient} (hu : LerayHopf ν a u G) (hw : LerayHopf ν b w H)
    (hν : 0 ≤ ν) (hT : 0 < T)
    {n : ℕ} (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    ‖u T - w T‖^2 + 2*ν*((∫ t in (0 : ℝ)..T, gradientEnergy (G t)) +
      (∫ t in (0 : ℝ)..T, gradientEnergy (H t))) ≤
      ‖a - b‖^2 - 2*finiteTestWork ν T u G f η +
        2*‖a‖*(‖w T - finiteTestVelocity f η T‖ + ‖b - finiteTestVelocity f η 0‖) := by
  let v := finiteTestVelocity f η
  have ucap : ‖u T‖ ≤ ‖a‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hu.velocity_energy_le_initial hν hT.le)
  have et : inner ℝ (u T) (v T - w T) ≤ ‖a‖ * ‖w T-v T‖ := by
    calc
      _ ≤ ‖u T‖ * ‖v T-w T‖ := real_inner_le_norm _ _
      _ ≤ ‖a‖ * ‖w T-v T‖ := by rw [norm_sub_rev (v T)]; gcongr
  have e0 := real_inner_le_norm a (b-v 0)
  rw [inner_sub_right] at e0 et
  have wr := hu.finiteTestWork_eq hν hT f η hη
  change finiteTestWork ν T u G f η = inner ℝ (u T) (v T) - inner ℝ a (v 0) at wr
  have eu := hu.energy_initial T hT.le
  have ew := hw.energy_initial T hT.le
  dsimp only [velocityEnergy] at eu ew
  change _ ≤ ‖a-b‖^2 - 2*finiteTestWork ν T u G f η + 2*‖a‖*(‖w T-v T‖ + ‖b-v 0‖)
  rw [norm_sub_sq_real, norm_sub_sq_real]
  nlinarith only [eu, ew, et, e0, wr]

/-- The total physical work of finite tests converges to the cross-energy
increment whenever their two endpoint velocities converge in spatial L².
No convergence of the three flux integrals is postulated. -/
theorem LerayHopf.tendsto_finiteTestWork {ν T : ℝ} {a b c : SpatialL2}
    {u : Velocity} {G : WeakGradient} (h : LerayHopf ν a u G)
    (hν : 0 ≤ ν) (hT : 0 < T) {n : ℕ → ℕ}
    (f : (k : ℕ) → Fin (n k) → SpatialMomentumTest) (η : (k : ℕ) → Fin (n k) → ℝ → ℝ)
    (hη : ∀ k i, AbsolutelyContinuousOnInterval (η k i) 0 T)
    (h0 : Filter.Tendsto (fun k => finiteTestVelocity (f k) (η k) 0) Filter.atTop (𝓝 b))
    (h1 : Filter.Tendsto (fun k => finiteTestVelocity (f k) (η k) T) Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun k => finiteTestWork ν T u G (f k) (η k)) Filter.atTop
      (𝓝 (inner ℝ (u T) c - inner ℝ a b)) := by
  simp_rw [h.finiteTestWork_eq hν hT _ _ (hη _)]
  exact (tendsto_const_nhds.inner h1).sub (tendsto_const_nhds.inner h0)

#print axioms LerayHopf.finite_test_relative_energy
#print axioms LerayHopf.two_path_test_bound
#print axioms LerayHopf.tendsto_finiteTestWork

end
end MethbokeAddon.QuasiFeffermanA
