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

/-- Comparison with an arbitrary finite sum of compact solenoidal fields and
absolutely continuous time coefficients. All flux terms come from the original
weak equation, including the initial-time boundary term. -/
theorem LerayHopf.finite_test_relative_energy {ν T : ℝ} {a : SpatialL2} {u : Velocity}
    {G : WeakGradient} (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (hT : 0 < T)
    {n : ℕ} (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    let v := finiteTestVelocity f η
    ‖u T - v T‖^2 + 2 * ν * (∫ t in (0 : ℝ)..T, gradientEnergy (G t)) ≤
      ‖a - v 0‖^2 + (‖v T‖^2 - ‖v 0‖^2) - 2*finiteTestWork ν T u G f η := by
  dsimp only
  rw [h.finiteTestWork_eq hν hT f η hη, norm_sub_sq_real, norm_sub_sq_real]
  have energy := h.energy_initial T hT.le
  dsimp only [velocityEnergy] at energy
  linarith only [energy]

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

/-- Against any smooth compact solenoidal reference, the squared L² distance
and the actual viscous dissipation grow by at most K times elapsed time. The
constant is uniform over all physical weak paths from the specified datum. -/
theorem SpatialMomentumTest.uniform_comparison_energy_rate (f : SpatialMomentumTest)
    (a : SpatialL2) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : Velocity} {G : WeakGradient},
      LerayHopf ν a u G → ∀ T : ℝ, 0 ≤ T →
      ‖u T - f.toSpatialL2‖^2 + ν * (∫ t in (0 : ℝ)..T, gradientEnergy (G t)) ≤
        ‖a - f.toSpatialL2‖^2 + K*T := by
  obtain ⟨C, hC, hconv⟩ := f.exists_convection_bound
  obtain ⟨d, hd⟩ := f.dissipation_eq_sum
  let K := 2*C*‖a‖^2 + ν*gradientEnergy d
  refine ⟨K, add_nonneg (by positivity) (mul_nonneg hν (gradientEnergy_nonneg d)), ?_⟩
  intro u G h T hT
  rcases hT.eq_or_lt with rfl | hT
  · simp [h.initial]
  let F := fun t => f.convection u t - ν*f.dissipation G t
  obtain ⟨hc, hg⟩ := h.integrableOn_test_flux hν f hT
  have intF : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (hc.sub (hg.const_mul ν))
  have intZ : IntervalIntegrable (fun t => gradientEnergy (G t)) volume 0 T :=
    h.energyProfile.gradientEnergy_intervalIntegrable hT
  have cross (t : ℝ) : 2*f.dissipation G t ≤ gradientEnergy (G t) + gradientEnergy d := by
    rw [hd]
    simp only [gradientEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have nonneg := sq_nonneg ‖d j - G t j‖
    rw [norm_sub_sq_real] at nonneg
    linarith only [nonneg]
  have pointwise (t : ℝ) (ht : t ∈ Icc 0 T) : (-2)*F t - ν*gradientEnergy (G t) ≤ K := by
    have e : -(f.convection u t) ≤ C*‖a‖^2 :=
      (neg_le_abs _).trans ((hconv u t).trans
        (mul_le_mul_of_nonneg_left (h.velocity_energy_le_initial hν ht.1) hC))
    dsimp only [F,K]
    linarith only [e,mul_le_mul_of_nonneg_left (cross t) hν]
  have bound : (∫ t in (0 : ℝ)..T, (-2)*F t - ν*gradientEnergy (G t)) ≤ K*T := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..T, K := intervalIntegral.integral_mono_on hT.le
        ((intF.const_mul _).sub (intZ.const_mul _)) intervalIntegrable_const pointwise
      _ = K*T := by simp [smul_eq_mul,mul_comm]
  rw [intervalIntegral.integral_sub (intF.const_mul _) (intZ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at bound
  have work := h.test_pairing_from_initial hν f hT.le
  have e0 : (∫ x : Space, inner ℝ (a x) (f.value x)) = inner ℝ a f.toSpatialL2 := by
    calc
      _ = f.pairing u 0 := by simp only [SpatialMomentumTest.pairing,h.initial]
      _ = inner ℝ a f.toSpatialL2 := by rw [f.pairing_eq_inner,h.initial]
  change f.pairing u T - (∫ x : Space, inner ℝ (a x) (f.value x)) = ∫ t in (0 : ℝ)..T, F t at work
  rw [f.pairing_eq_inner,e0] at work
  have energy := h.energy_initial T hT.le
  dsimp only [velocityEnergy] at energy
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith only [work,energy,bound]

/-- At every datum in the L² closure of the compact solenoidal tests, a
single positive time window works simultaneously for every weak path. -/
theorem uniform_initial_trace_of_test_approximation {a : SpatialL2} {ν : ℝ} (hν : 0 ≤ ν)
    (approx : ∀ e : ℝ, 0 < e → ∃ f : SpatialMomentumTest, ‖a-f.toSpatialL2‖ < e) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {u : Velocity} {G : WeakGradient},
      LerayHopf ν a u G → ∀ t ∈ Ico 0 δ, ‖u t - a‖ < ε := by
  intro ε hε
  obtain ⟨f,small⟩ := approx (ε/4) (by positivity)
  obtain ⟨K,hK,rate⟩ := f.uniform_comparison_energy_rate a hν
  let δ := (ε/4)^2/(K+1)
  have kp : 0 < K + 1 := by linarith
  refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  intro u G h t ht
  have short := (lt_div_iff₀ kp).mp ht.2
  have ref : ‖a-f.toSpatialL2‖^2 < (ε/4)^2 :=
    pow_lt_pow_left₀ small (norm_nonneg _) (by decide)
  have nonneg := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun t _ => gradientEnergy_nonneg (G t))
  have small' : ‖u t - f.toSpatialL2‖ < ε/2 := by
    nlinarith only [rate h t ht.1, mul_nonneg hν nonneg, ref, short, ht.1, hε,
      norm_nonneg (u t-f.toSpatialL2)]
  have tri : ‖u t - a‖ ≤ ‖u t-f.toSpatialL2‖ + ‖a-f.toSpatialL2‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (f.toSpatialL2) a] using dist_triangle (u t) f.toSpatialL2 a
  linarith only [tri,small',small,hε]

/-- At the smooth compact solenoidal datum itself the initial comparison
cost vanishes, giving a square-root modulus and linear dissipation budget. -/
theorem SpatialMomentumTest.uniform_initial_energy_rate (f : SpatialMomentumTest)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : Velocity} {G : WeakGradient},
      LerayHopf ν f.toSpatialL2 u G → ∀ T : ℝ, 0 ≤ T →
      ‖u T - f.toSpatialL2‖^2 + ν * (∫ t in (0 : ℝ)..T, gradientEnergy (G t)) ≤ K*T := by
  simpa using f.uniform_comparison_energy_rate f.toSpatialL2 hν

/-- All physical weak paths from the same compact smooth solenoidal datum
stay within a common square-root-in-time distance of each other. -/
theorem SpatialMomentumTest.two_path_initial_rate (f : SpatialMomentumTest) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u w : Velocity} {G H : WeakGradient},
      LerayHopf ν f.toSpatialL2 u G → LerayHopf ν f.toSpatialL2 w H →
      ∀ T : ℝ, 0 ≤ T → ‖u T - w T‖^2 ≤ K*T := by
  obtain ⟨K,hK,rate⟩ := f.uniform_initial_energy_rate hν
  refine ⟨4*K,by positivity,?_⟩
  intro u w G H hu hw T hT
  have cap {v : Velocity} {D : WeakGradient} (h : LerayHopf ν f.toSpatialL2 v D) :
      ‖v T - f.toSpatialL2‖^2 ≤ K*T := by
    have nonneg := intervalIntegral.integral_nonneg (μ := volume) hT (fun t _ => gradientEnergy_nonneg (D t))
    linarith only [rate h T hT, mul_nonneg hν nonneg]
  have tri : ‖u T - w T‖ ≤ ‖u T - f.toSpatialL2‖ + ‖w T - f.toSpatialL2‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (f.toSpatialL2) (w T)] using
      dist_triangle (u T) f.toSpatialL2 (w T)
  nlinarith only [cap hu, cap hw, pow_le_pow_left₀ (norm_nonneg _) tri 2,
    sq_nonneg (‖u T-f.toSpatialL2‖ - ‖w T-f.toSpatialL2‖)]

#print axioms uniform_initial_trace_of_test_approximation
#print axioms SpatialMomentumTest.two_path_initial_rate
#print axioms SpatialMomentumTest.uniform_initial_energy_rate
#print axioms LerayHopf.finite_test_relative_energy
#print axioms LerayHopf.two_path_test_bound
#print axioms LerayHopf.tendsto_finiteTestWork

end
end MethbokeAddon.QuasiFeffermanA
