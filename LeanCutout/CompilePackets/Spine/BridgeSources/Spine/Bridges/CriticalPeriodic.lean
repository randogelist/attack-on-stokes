import Spine.Bridges.CriticalEuclidean
namespace AttackOnStokes.Bridges.CriticalPeriodic
open MeasureTheory Set FourierTrace FourierProjection StokesSpectrum SpectralInterpolation CriticalMetric
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
private theorem count_sub {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [Zero E]
    (f : E → ℝ) (hf : f 0=0) :
    (∫ x, f x ∂Measure.count) = ∫ x : {x : E // x≠0}, f x.1 ∂Measure.count := by
  let s : Set E := {x | x≠0}
  have hs : MeasurableSet s := (Set.to_countable _).measurableSet
  have C : Measure.comap ((↑) : s → E) Measure.count = Measure.count := by
    apply Measure.ext_of_singleton; intro x
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective (fun t _ => (Set.to_countable _).measurableSet) _ (measurableSet_singleton x)]
    simp
  have H := integral_subtype_comap (μ:=(Measure.count : Measure E)) hs f
  rw [C,← integral_indicator hs] at H
  exact (integral_congr_ae (.of_forall fun x => by by_cases h : x=0 <;> simp [s,h,hf])).trans H.symm

private theorem lin_count_sub {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Zero E]
    (f : E → ℝ≥0∞) (hf : f 0=0) :
    (∫⁻ x, f x ∂Measure.count) = ∫⁻ x : {x : E // x≠0}, f x.1 ∂Measure.count := by
  classical
  rw [lintegral_count,lintegral_count]
  apply Eq.trans _ (tsum_subtype ({x : E | x≠0}) f).symm
  congr 1; funext x; by_cases h : x=0 <;> simp [h,hf]

variable (q : ℕ) (hom : Bool)
abbrev M := FourierTrace.periodic (q+2) hom
abbrev Freq := SpatialFlux.Periodic.G q
abbrev raw (u : H (M q hom)) := SpatialFlux.Periodic.raw q hom (middle (M q hom) u)
abbrev adv (u : H (M q hom)) := SpatialFlux.Periodic.B q hom (middle (M q hom) u) (middle (M q hom) u)
abbrev read (u : H (M q hom)) := ProjectedTensor.integral Measure.count (SpatialFlux.Periodic.k q) (raw q hom u) (raw q hom u)

theorem raw_sub (u : H (M q hom)) (z : FourierTrace.Lattice (q+2)) :
    raw q hom u z.1 = coefficients (M q hom) ((q:ℝ)/2+1) u z := by
  unfold raw; rw [SpatialFlux.Periodic.raw_sub]
  change coefficients _ (((q:ℝ)+1)/2) _ _ = _
  rw [show ((q:ℝ)+1)/2 = (q:ℝ)/2 + 1/2 by ring]
  exact Measure.ae_count_iff.mp (read_middle (M q hom) ((q:ℝ)/2) u) z

theorem raw_zero (u : H (M q hom)) : raw q hom u 0=0 := SpatialFlux.Periodic.raw_zero _ _ _

theorem energy_full (u : H (M q hom)) (ρ : Freq q → ℝ) (j : ℕ) :
    SobolevProduct.energy Measure.count ρ j (fun z => ‖raw q hom u z‖ₑ) =
    SobolevProduct.energy (M q hom).μ (fun z => ρ z.1) j (fun z => ‖coefficients (M q hom) ((q:ℝ)/2+1) u z‖ₑ) := by
  change (∫⁻ z, (SobolevProduct.factor j (ρ z)*‖raw q hom u z‖ₑ)^2 ∂Measure.count) = _
  rw [lin_count_sub _ (by simp [raw_zero])]
  apply lintegral_congr; intro z; rw [raw_sub]

theorem pairing (W : Radius (M q hom)) (ρ : Freq q → ℝ) (agree : ∀ z : FourierTrace.Lattice (q+2), W.ρ z=ρ z.1) (u : H (M q hom)) :
    ⟪Q W q (adv q hom u),Q W q u⟫_ℝ = ∫ z, ρ z^q * ⟪read q hom u z,raw q hom u z⟫_ℝ ∂Measure.count := by
  apply (duality W q _ _).trans
  rw [count_sub _ (by simp [raw_zero])]
  apply integral_congr_ae
  filter_upwards [SpatialFlux.Periodic.coefficients_B q hom (middle (M q hom) u) (middle (M q hom) u)] with z hz
  change W.ρ z^q * ⟪coefficients (M q hom) (SpatialFlux.target q) (adv q hom u) z,coefficients (M q hom) ((q:ℝ)/2+1) u z⟫_ℝ = _
  rw [hz,raw_sub,agree]; rfl

theorem native_radius (z : FourierTrace.Lattice (q+2)) : SobolevProduct.latticeRadius hom z.1 = (nativeRadius (M q hom)).ρ z := by
  cases hom <;> simp [nativeRadius,FourierTrace.periodic,SobolevProduct.latticeRadius,z.2,M,latticeEigen]

theorem physical_length (z : FourierTrace.Lattice (q+2)) :
    (physical (M q hom) (!hom)).ρ z = CriticalKernel.length (LatticeCriticalKernel.point z.1) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by unfold CriticalKernel.length; positivity)).mp
  rw [← HomogeneousDiagonal.wave_length,FluxEnergy.square_wave]
  change (Real.sqrt (((if hom then 0 else 1)+latticeEigen z)-(if !hom then 1 else 0)))^2 = _
  cases hom <;> simp [latticeEigen,Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi^2*∑ i, (z.1 i : ℝ)^2),LatticeCriticalKernel.point]

theorem cancellation (u : H (M q hom)) :
    ⟪Q (kinetic (M q hom)) q (adv q hom u),Q (kinetic (M q hom)) q u⟫_ℝ=0 := by
  rw [pairing q hom _ (fun _ => 1) (fun _ => rfl)]; simp only [one_pow,one_mul]
  apply KineticFourier.periodic q hom (raw q hom u)
  · apply Measure.ae_count_iff.mpr; intro z; by_cases hz : z=0
    · subst z; simp [raw_zero]
    · have h := Measure.ae_count_iff.mp (FluxNorm.raw_reality (M q hom) ((q:ℝ)/2+1) u) ⟨z,hz⟩
      change coefficients (M q hom) _ u ⟨-z,neg_ne_zero.mpr hz⟩ = conjugate _ (coefficients (M q hom) _ u ⟨z,hz⟩) at h
      rw [← raw_sub,← raw_sub] at h; exact h
  · apply Measure.ae_count_iff.mpr; intro z; by_cases hz : z=0
    · subst z; simp [raw_zero]
    · have h := Measure.ae_count_iff.mp (CriticalEuclidean.transverse (M q hom) ((q:ℝ)/2+1) u) ⟨z,hz⟩
      rw [← raw_sub] at h; exact h
  all_goals
    rw [energy_full]
    have eq : (fun z : FourierTrace.Lattice (q+2) => SobolevProduct.latticeRadius hom z.1) = (nativeRadius (M q hom)).ρ := funext (native_radius q hom)
    rw [eq]; apply ne_top_of_le_ne_top (by finiteness : ‖u‖ₑ^2 ≠ ⊤)
    exact energy_le (nativeRadius (M q hom)) _ _ (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) q]) u

set_option maxHeartbeats 800000 in
/-- On the registered unit torus the graph diagonal uses the actual lattice
kernel constant and physical 2π-wave radius in either Sobolev convention. -/
theorem critical (d : ℕ) (u : H (M (d+1) hom)) :
    let m := M (d+1) hom
    let W := physical m (!hom)
    (-⟪Q W (d+1) (adv (d+1) hom u),Q W (d+1) u⟫_ℝ) ≤ Real.sqrt (LatticeCriticalKernel.constantSq d) *
      ‖Q W (d+1) (J m u)‖ * ‖G m (!hom) (Q W (d+1) u)‖^2 := by
  intro m W
  let f := raw (d+1) hom u
  let ρ (z : Freq (d+1)) := CriticalKernel.length (LatticeCriticalKernel.point z)
  have eql : (fun z : FourierTrace.Lattice (d+3) => ρ z.1) = W.ρ := funext (fun z => (physical_length (d+1) hom z).symm)
  have low : SobolevProduct.energy Measure.count ρ (d+1) (fun z => ‖f z‖ₑ) = ‖Q W (d+1) (J m u)‖ₑ^2 := by
    rw [energy_full,eql]; exact raw_low W (d+1) u
  have high : SobolevProduct.energy Measure.count ρ (d+3) (fun z => ‖f z‖ₑ) = ‖G m (!hom) (Q W (d+1) u)‖ₑ^2 := by
    rw [energy_full,eql]; exact raw_high (!hom) (d+1) u
  have H := HomogeneousDiagonal.periodic d f (raw_zero (d+1) hom u)
    (by dsimp only; rw [low]; finiteness) (by dsimp only; rw [high]; finiteness)
  have stab := H.2
  dsimp only at stab
  change ‖HomogeneousDiagonal.pairing Measure.count ρ (d+1) (SpatialFlux.Periodic.k (d+1)) f‖ₑ^2 ≤
    ENNReal.ofReal (LatticeCriticalKernel.constantSq d)*SobolevProduct.energy Measure.count ρ (d+1) (fun z => ‖f z‖ₑ)*(SobolevProduct.energy Measure.count ρ (d+3) (fun z => ‖f z‖ₑ))^2 at stab
  rw [low,high] at stab
  rw [pairing (d+1) hom W ρ (physical_length (d+1) hom) u]
  exact CriticalEuclidean.real_diagonal _ _ _ _ stab

#print axioms cancellation
#print axioms critical
end
end AttackOnStokes.Bridges.CriticalPeriodic