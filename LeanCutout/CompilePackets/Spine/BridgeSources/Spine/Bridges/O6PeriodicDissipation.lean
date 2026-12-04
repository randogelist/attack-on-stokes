import Spine.Bridges.O6PeriodicEnergyReadout
import Spine.Bridges.CriticalSmoothingTrace

/-!
# O6: literal periodic kinetic and first-derivative readouts

The homogeneous nonzero-lattice chart is used throughout. Parseval
identifies the kinetic multiplier with the original physical L² norm.
One additional power of the angular radius exactly cancels the higher
graph order. Each directional derivative has a physical L² class, with
the actual Fourier derivative symbol, and their sum of squared norms
is the spectral dissipation of the same trace.

The native signed graph balance then yields the physical kinetic balance
with the literal Fourier H¹ charge, finite almost everywhere on every
reached slab. The distributional integration-by-parts identity for
arbitrary physical spatial tests, jointly measurable representatives,
and full spacetime momentum tests remain separate witness obligations.

Source candidate only. No compiler pass, fixed-law tightness or
unconditional O6 closure is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicDissipation
open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators ComplexConjugate
open WeakQFDimensional DimensionalGGHMMSM
open O6PeriodicGraphLift O6PeriodicEnergyReadout O6PeriodicActionClosure
noncomputable section

variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q true
local notation "K" => CriticalMetric.Q (CriticalMetric.kinetic G) q
local notation "ρ" => O2PeriodicSignedWork.waveRadius (q+2)

theorem radius_sq (k : FourierTrace.Lattice (q+2)) :
    ρ k.val ^ 2 = G.m k := by
  rw [← physical_radius q true k]
  change (Real.sqrt (StokesSpectrum.wave G false k))^2 = _
  rw [Real.sq_sqrt (StokesSpectrum.wave_nonneg G false k)]
  simp [StokesSpectrum.wave,StokesSpectrum.shift]

/-- Every physical charge of a matching field is the literal nonzero
lattice moment of its weighted coordinates. -/
theorem matched_charge (r : ℝ) (m : ℕ) {x : H G} {v : E}
    (h : Matches q r x v) :
    torusSq (q+2) m v =
      ∫⁻ k : FourierTrace.Lattice (q+2),
        ENNReal.ofReal (ρ k.val^m * ‖coefficients G r x k‖^2) ∂Measure.count := by
  let f (k : ModifiedNSE.Mode (q+2)) :=
    ENNReal.ofReal (ρ k^m * ‖torusFourier (q+2) v k‖^2)
  have f0 : f 0=0 := by simp [f,h.1]
  calc
    _ = ∫⁻ k, f k ∂Measure.count := by
      rw [lintegral_count,O2PeriodicSignedWork.torusSq_modes]
      apply tsum_congr
      intro k
      by_cases hk : k=0
      · subst k
        simpa [O2PeriodicSignedWork.modeSq] using f0.symm
      · simp [O2PeriodicSignedWork.modeSq,hk,f]
    _ = ∫⁻ k : FourierTrace.Lattice (q+2), f k.val ∂Measure.count :=
      SpatialFlux.Periodic.omit_zero f f0
    _ = _ := by
      apply lintegral_congr
      intro k
      dsimp only [f]
      rw [h.2 k,modeRead_apply]

theorem zero_charge_eq_norm (v : E) (hz : torusFourier (q+2) v 0=0) :
    torusSq (q+2) 0 v = ENNReal.ofReal (‖v‖^2) := by
  have hp := O2PeriodicKineticDecay.vector_parseval (q+2) v
  rw [O2PeriodicSignedWork.torusSq_modes,← hp.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable]
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · subst k
    simp [O2PeriodicSignedWork.modeSq,hz]
  · simp [O2PeriodicSignedWork.modeSq,hk]

theorem kinetic_integral (x : H G) :
    (∫⁻ k : FourierTrace.Lattice (q+2),
        ENNReal.ofReal (‖coefficients G s x k‖^2) ∂Measure.count) =
      ENNReal.ofReal (‖K x‖^2) := by
  have h := O6PhysicalMidpoint.moment_eq_energy G.μ
    (fun _ => (1:ℝ)) (fun k => ‖coefficients G s x k‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _) q
  calc
    _ = SobolevProduct.energy G.μ (CriticalMetric.kinetic G).ρ q
        (fun k => ‖coefficients G s x k‖ₑ) := by
      simpa only [CriticalMetric.kinetic,one_pow,one_mul,ofReal_norm] using h
    _ = ‖K x‖ₑ^2 := CriticalMetric.energy (CriticalMetric.kinetic G) q x
    _ = _ := by rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

/-- Ordinary kinetic energy, not the higher weighted trace energy. -/
theorem kinetic_eq {x : H G} {v : E} (h : Matches q s x v) :
    ‖v‖^2 = ‖K x‖^2 := by
  have he : ENNReal.ofReal (‖v‖^2) = ENNReal.ofReal (‖K x‖^2) := by
    rw [← zero_charge_eq_norm q v h.1,matched_charge q s 0 h]
    simpa only [pow_zero,one_mul] using kinetic_integral q x
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp he.le)
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp he.ge)

theorem coefficient_norm_sq (r : ℝ) (x : H G)
    (k : FourierTrace.Lattice (q+2)) :
    ‖coefficients G r x k‖^2 = G.m k^(-r) * ‖x.val k‖^2 := by
  have hp := zero_lt_one.trans_le (G.one_le k)
  rw [coefficients,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    mul_pow,← Real.rpow_mul_natCast hp.le,
    show (-r/2)*(2:ℕ) = -r by ring]

/-- One spatial derivative cancels exactly one higher graph order. -/
theorem derivative_weight (x : H G) (k : FourierTrace.Lattice (q+2)) :
    ρ k.val^2 * ‖coefficients G (s+1) x k‖^2 =
      ‖coefficients G s x k‖^2 := by
  have hp := zero_lt_one.trans_le (G.one_le k)
  rw [radius_sq q k,coefficient_norm_sq q (s+1) x k,
    coefficient_norm_sq q s x k,← mul_assoc]
  have hs : G.m k * G.m k^(-(s+1)) = G.m k^(-s) := by
    calc
      _ = G.m k^(1:ℝ) * G.m k^(-(s+1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring
  rw [hs]

theorem gradient_charge_eq {x : H G} {v : E}
    (h : Matches q s (J G x) v) :
    torusSq (q+2) 2 v = ENNReal.ofReal (‖K x‖^2) := by
  rw [matched_charge q s 2 h,← kinetic_integral q x]
  apply lintegral_congr
  intro k
  have e := lower_read q true s k x
  simp only [modeRead_apply] at e
  rw [e,derivative_weight q x k]

section Directional

def derivativeSymbol (i : Fin (q+2)) (k : ModifiedNSE.Mode (q+2)) : ℂ :=
  ((2*Real.pi*(k i:ℝ):ℝ):ℂ)*Complex.I

theorem derivativeSymbol_sq (i : Fin (q+2)) (k : ModifiedNSE.Mode (q+2)) :
    ‖derivativeSymbol q i k‖^2 = (2*Real.pi*(k i:ℝ))^2 := by
  rw [derivativeSymbol,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

def derivativeModes (x : H G) (i : Fin (q+2))
    (k : FourierTrace.Lattice (q+2)) : Velocity (q+2) :=
  derivativeSymbol q i k.val • coefficients G (s+1) x k

theorem derivativeModes_mem (x : H G) (i : Fin (q+2)) :
    MemLp (derivativeModes q x i) 2 G.μ := by
  apply (FluxNorm.raw_mem G (r:=s) (by positivity) x).norm.mono'
    (measurable_of_countable (derivativeModes q x i)).aestronglyMeasurable
  apply ae_of_all
  intro k
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [derivativeModes,norm_smul,mul_pow,derivativeSymbol_sq,
    ← derivative_weight q x k]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [O2PeriodicKineticCalibration.waveRadius_sq]
  exact Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => sq_nonneg (2*Real.pi*(k.val j:ℝ))) (Finset.mem_univ i)

/-- The directional derivative has a literal physical L² class. Its
reality and transversality are preserved by the odd imaginary symbol.
This is the Fourier readout, not yet the distributional test identity. -/
theorem derivative_field_exists (x : H G) (v : E)
    (h : Matches q s (J G x) v) (i : Fin (q+2)) :
    ∃ w : E, ∀ k : ModifiedNSE.Mode (q+2),
      torusFourier (q+2) w k =
        derivativeSymbol q i k • torusFourier (q+2) v k := by
  let f := derivativeModes q x i
  have hmem : MemLp (fun k => G.m k^((0:ℝ)/2) • f k) 2 G.μ := by
    simpa only [zero_div,Real.rpow_zero,one_smul,f] using derivativeModes_mem q x i
  have hr : ∀ᵐ k ∂G.μ, (∀ j, f (G.reflect k) j = conj (f k j)) ∧
      ∑ j, (G.coord k j:ℂ)*f k j = 0 := by
    apply ae_of_all
    intro k
    have hre := Measure.ae_count_iff.mp (FluxNorm.raw_reality G (s+1) x) k
    have ht := Measure.ae_count_iff.mp (CriticalEuclidean.transverse G (s+1) x) k
    have ht' := SpatialFlux.wave_dot (G.coord k) (coefficients G (s+1) x k) ht
    constructor
    · intro j
      have hj := congrArg (fun z : Velocity (q+2) => z j) hre
      change coefficients G (s+1) x (G.reflect k) j =
        conj (coefficients G (s+1) x k j) at hj
      simp only [f,derivativeModes,PiLp.smul_apply,smul_eq_mul,hj,map_mul]
      simp [derivativeSymbol,FourierTrace.periodic,Complex.conj_I] <;> ring
    · change ∑ j, (G.coord k j:ℂ) *
        (derivativeSymbol q i k.val • coefficients G (s+1) x k) j = 0
      simp only [PiLp.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(G.coord k _) : ℂ) (derivativeSymbol q i k.val)]
      rw [← Finset.mul_sum,ht',mul_zero]
  obtain ⟨y,hy⟩ := FourierTrace.of_coefficients G 0 f hmem hr
  let w := decodeL2 q 0 le_rfl y
  have hw := decodeL2_matches q 0 le_rfl y
  refine ⟨w,?_⟩
  intro k
  by_cases hk : k=0
  · subst k
    rw [hw.1,h.1,smul_zero]
  · let z : FourierTrace.Lattice (q+2) := ⟨k,hk⟩
    change torusFourier (q+2) w z.val =
      derivativeSymbol q i z.val • torusFourier (q+2) v z.val
    rw [hw.2 z,modeRead_apply,Measure.ae_count_iff.mp hy z,
      h.2 z,lower_read,modeRead_apply]
    rfl

/-- Parseval for each derivative class gives the exact physical total
dissipation. No estimate that drops a zero frequency or converts an
infinite H¹ charge to zero is used. -/
theorem derivative_sum_eq (v : E) (w : Fin (q+2) → E)
    (hw : ∀ i k, torusFourier (q+2) (w i) k =
      derivativeSymbol q i k • torusFourier (q+2) v k) :
    torusSq (q+2) 2 v = ENNReal.ofReal (∑ i, ‖w i‖^2) := by
  classical
  have H (F : Finset (Fin (q+2))) :
      HasSum (fun k : ModifiedNSE.Mode (q+2) =>
        ∑ i ∈ F, ‖torusFourier (q+2) (w i) k‖^2)
        (∑ i ∈ F, ‖w i‖^2) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      exact (O2PeriodicKineticDecay.vector_parseval (q+2) (w i)).add ih
  have he (k : ModifiedNSE.Mode (q+2)) :
      (∑ i, ‖torusFourier (q+2) (w i) k‖^2) =
        O2PeriodicSignedWork.modeSq (q+2) 2 v k := by
    simp_rw [hw,norm_smul,mul_pow,derivativeSymbol_sq]
    rw [← Finset.sum_mul,← O2PeriodicKineticCalibration.waveRadius_sq]
    by_cases hk : k=0
    · subst k
      simp [O2PeriodicSignedWork.modeSq,O2PeriodicSignedWork.waveRadius,latticeVector]
    · simp [O2PeriodicSignedWork.modeSq,hk]
  have hs : HasSum (O2PeriodicSignedWork.modeSq (q+2) 2 v)
      (∑ i, ‖w i‖^2) := (H Finset.univ).congr_fun (fun k => (he k).symm)
  rw [O2PeriodicSignedWork.torusSq_modes,← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (O2PeriodicSignedWork.modeSq_nonneg (q+2) 2 v) hs.summable]

theorem gradient_classes (x : H G) (v : E) (h : Matches q s (J G x) v) :
    ∃ w : Fin (q+2) → E,
      (∀ i k, torusFourier (q+2) (w i) k =
        derivativeSymbol q i k • torusFourier (q+2) v k) ∧
      ∑ i, ‖w i‖^2 = ‖K x‖^2 := by
  classical
  choose w hw using fun i => derivative_field_exists q x v h i
  refine ⟨w,hw,?_⟩
  have e := (derivative_sum_eq q v w hw).symm.trans (gradient_charge_eq q h)
  exact le_antisymm
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp e.le)
    ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp e.ge)

end Directional

/-- The homogeneous chart's high coordinate absorbs the entire
viscous multiplier, including the low nonzero modes. -/
theorem homogeneous_gradient (x : H G) : CriticalMetric.G G false x = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [multiplier_ae G (CriticalMetric.gradient G false) x] with k hk
  rw [hk]
  have hp := zero_lt_one.trans_le (G.one_le k)
  simp [CriticalMetric.gradient,StokesSpectrum.viscous,StokesSpectrum.wave,
    StokesSpectrum.shift,hp.ne']

/-- The original physical kinetic balance, with the full extended
Fourier H¹ charge known finite almost everywhere before taking toReal.
The distributional identification of the derivative fields is still
needed to fill the physical Witness.grad field. -/
theorem reached_kinetic_balance {ν T : ℝ} (hν : 0 < ν)
    (x : H G) (a : E) (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G false B hν x T) :
    let u := physicalTrace q hν x
    let D := fun t => (torusSq (q+2) 2 (u t)).toReal
    (∀ᵐ t ∂volume.restrict (Icc 0 T), torusSq (q+2) 2 (u t) < ⊤) ∧
      IntegrableOn D (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖u t‖^2+2*ν*(∫ r in Icc 0 t,D r) = ‖a‖^2 := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  let u := physicalTrace q hν x
  let D := fun t => (torusSq (q+2) 2 (u t)).toReal
  let g := fun t => CriticalGraphBudget.magnitude G (CriticalMetric.kinetic G) q false
    (z.val.2.1 t)
  have traceMatches (t : ℝ) (ht : t ∈ Icc 0 T) :
      Matches q s (CriticalEndpoint.trace G hT z t) (u t) := by
    dsimp only [u]
    rw [physicalTrace_on_slab q hν x hT z hi sol ht]
    exact decodeL2_matches q s (by positivity) _
  have hg : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      torusSq (q+2) 2 (u t) = ENNReal.ofReal (g t) := by
    filter_upwards [StokesEvaluation.trace_ae (FourierTrace.scale G) hT z,
      ae_restrict_mem measurableSet_Icc] with t he ht
    have h := traceMatches t ht
    change CriticalEndpoint.trace G hT z t = J G (z.val.2.1 t) at he
    rw [he] at h
    rw [gradient_charge_eq q h]
    simp only [g,CriticalGraphBudget.magnitude,homogeneous_gradient q]
  have hgi : IntegrableOn g (Icc 0 T) := by
    dsimp only [g,CriticalGraphBudget.magnitude]
    exact ((CriticalMetric.G G false).comp_memLp'
      (K.comp_memLp' (Lp.memLp z.val.2.1))).integrable_norm_pow (p:=2) (by decide)
  have hD : D =ᵐ[volume.restrict (Icc 0 T)] g := by
    filter_upwards [hg] with t ht
    dsimp only [D]
    rw [ht,ENNReal.toReal_ofReal]
    exact sq_nonneg _
  refine ⟨?_,hgi.congr hD.symm,?_⟩
  · filter_upwards [hg] with t ht
    rw [ht]
    exact ENNReal.ofReal_lt_top
  · intro t ht
    have eq := CriticalGraphBudget.kinetic G (CriticalMetric.kinetic G) q false hT z B
      ((CriticalEndpoint.solves_iff G false (-B) hT hν z).mp sol)
      (periodic_cancel q true) t ht
    change ‖K (CriticalEndpoint.trace G hT z t)‖^2 +
      2*ν*(∫ r in Icc 0 t,g r) = ‖K z.val.1‖^2 at eq
    rw [hi,← kinetic_eq q ha,← kinetic_eq q (traceMatches t ht)] at eq
    have same := integral_congr_ae (hD.filter_mono
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)))
    change ‖u t‖^2+2*ν*(∫ r in Icc 0 t,D r) = ‖a‖^2
    rw [same]
    exact eq

#check @kinetic_eq
#check @gradient_charge_eq
#check @gradient_classes
#check @reached_kinetic_balance

end
end AttackOnStokes.Bridges.O6PeriodicDissipation
