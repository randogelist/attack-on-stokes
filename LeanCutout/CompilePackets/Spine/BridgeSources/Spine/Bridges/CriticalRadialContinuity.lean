import Spine.Bridges.CriticalTraceReadout

namespace AttackOnStokes.Bridges.CriticalRadialContinuity
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalSmoothingTrace CriticalMetric
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

private theorem square (u : Field M) : ‖u‖^2 = ∫ ξ, ‖u ξ‖^2 ∂M.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

/-- The squared radial seminorm is controlled by the sum of the squared coordinate
seminorms, with the finite-dimensional power-sum constant. -/
private theorem inequality {W : Radius M} (D : Fin d → Direction W)
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2)) (j : ℕ)
    (v : Ω → Velocity d) (w : Field M) (g : Fin d → Field M)
    (hw : ⇑w =ᵐ[M.μ] fun ξ => W.ρ ξ^(j+1) • v ξ)
    (hg : ∀ i, ⇑(g i) =ᵐ[M.μ] fun ξ => (((D i).q ξ : ℂ)*Complex.I)^(j+1) • v ξ) :
    ‖w‖^2 ≤ (d : ℝ) ^ (j + 1) * ∑ i, ‖g i‖^2 := by
  let C := (d : ℝ) ^ (j + 1)
  have int (i : Fin d) : Integrable (fun ξ => ‖g i ξ‖^2) M.μ := (Lp.memLp (g i)).integrable_norm_pow (p:=2) (by decide)
  have hc : Integrable (fun ξ => C*(∑ i, ‖g i ξ‖^2)) M.μ := (integrable_finsetSum _ (fun i _ => int i)).const_mul C
  have e : (∫ ξ, C*(∑ i, ‖g i ξ‖^2) ∂M.μ) = C*∑ i, ‖g i‖^2 := by
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => int i)]
    simp_rw [← square]
  rw [square,←e]
  apply integral_mono_ae ((Lp.memLp w).integrable_norm_pow (p:=2) (by decide)) hc
  filter_upwards [hw,ae_all_iff.mpr hg] with ξ h hh
  have base := GraphFourierOrbits.coordinateMomentBound (fun i => (D i).q ξ ^ 2)
    (fun i => sq_nonneg _) j
  have rs : W.ρ ξ ^2 = ∑ i, (D i).q ξ^2 := by
    rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have gNorm (i : Fin d) : ‖g i ξ‖^2 = (((D i).q ξ)^2)^(j+1)*‖v ξ‖^2 := by
    rw [hh i,norm_smul,norm_pow,mul_pow,← pow_mul, Nat.mul_comm, pow_mul]
    simp [Real.norm_eq_abs]
  change ‖w ξ‖^2 ≤ _
  rw [h,norm_smul,norm_pow,Real.norm_of_nonneg (W.nonneg _),mul_pow,← pow_mul,Nat.mul_comm,pow_mul,rs]
  simp_rw [gNorm]
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [C] using base) (sq_nonneg _)

private theorem compactBound {S V : Type*} [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup V] (f : S → V) (hf : Continuous f) : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set S)).exists_bound_of_continuousOn
    (f:=f) hf.continuousOn
  exact ⟨C,fun t => hC t (mem_univ t)⟩

private theorem fromCoordinates {τ : Type*} [TopologicalSpace τ] {W : Radius M}
    (D : Fin d → Direction W) (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (j : ℕ) (u w : τ → Field M) (g : Fin d → τ → Field M) (cg : ∀ i, Continuous (g i))
    (hw : ∀ t, ⇑(w t) =ᵐ[M.μ] fun ξ => W.ρ ξ^(j+1) • u t ξ)
    (hg : ∀ i t, ⇑(g i t) =ᵐ[M.μ] fun ξ => (((D i).q ξ : ℂ)*Complex.I)^(j+1) • u t ξ) :
    Continuous w := by
  have dist (s t : τ) : ‖w s - w t‖^2 ≤ (d : ℝ) ^ (j + 1) * ∑ i, ‖g i s - g i t‖^2 := by
    apply inequality D radius j (fun ξ => u s ξ - u t ξ) _ (fun i => g i s - g i t)
    · filter_upwards [Lp.coeFn_sub (w s) (w t),hw s,hw t] with ξ h₁ hs ht
      rw [h₁]; change w s ξ - w t ξ = _; rw [hs,ht,smul_sub]
    · intro i
      filter_upwards [Lp.coeFn_sub (g i s) (g i t),hg i s,hg i t] with ξ h₁ hs ht
      rw [h₁]; change g i s ξ - g i t ξ = _; rw [hs,ht,smul_sub]
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun s => (d : ℝ) ^ (j + 1) * ∑ i, ‖g i s-g i t‖^2) (𝓝 t) (𝓝 0) := by
    have c : Continuous (fun s => (d : ℝ) ^ (j + 1) * ∑ i, ‖g i s-g i t‖^2) := by fun_prop (disch := assumption)
    simpa using (c.continuousAt (x:=t)).tendsto
  have sq := squeeze_zero' (Eventually.of_forall fun s => sq_nonneg ‖w s - w t‖)
    (Eventually.of_forall fun s => dist s t) lim
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp sq

private theorem assemble {τ : Type*} [TopologicalSpace τ] [CompactSpace τ] {W : Radius M}
    (D : Fin d → Direction W) (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (j : ℕ) (u : τ → Field M) (hu : Continuous u)
    (hm : ∀ t, MemLp (fun ξ => W.ρ ξ^j • u t ξ) 2 M.μ)
    (coords : ∀ i, ∃ g : τ → Field M, Continuous g ∧ ∀ t, ⇑(g t) =ᵐ[M.μ]
      fun ξ => (((D i).q ξ : ℂ)*Complex.I)^j • u t ξ) :
    ∃ (w : τ → Field M) (C : ℝ), Continuous w ∧ ∀ t, ‖w t‖ ≤ C ∧
      ⇑(w t) =ᵐ[M.μ] fun ξ => W.ρ ξ^j • u t ξ := by
  let w := fun t => (hm t).toLp (fun ξ => W.ρ ξ^j • u t ξ)
  have hw (t : τ) : ⇑(w t) =ᵐ[M.μ] fun ξ => W.ρ ξ^j • u t ξ := (hm t).coeFn_toLp
  have cw : Continuous w := by
    cases j with
    | zero =>
      have ew : w = u := funext fun t => Lp.ext (by simpa using hw t)
      exact ew ▸ hu
    | succ j =>
      choose g cg hg using coords
      exact fromCoordinates D radius j u w g cg hw hg
  obtain ⟨C,hC⟩ := compactBound (S:=τ) (V:=Field M) w cw
  exact ⟨w,C,cw,fun t => ⟨hC t,hw t⟩⟩

/-- A graph orbit of order j gives a trace continuous in the actual radially
weighted L² norm, uniformly on the whole closed time interval. -/
theorem weighted_trace {W : Radius M} (D : Fin d → Direction W)
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2)) (b : Bool)
    {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : GraphData.Data M T) (j : ℕ)
    (smooth : ∀ i, ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M (D i).q
      (D i).meas (D i).odd h T x) 0) :
    ∃ (w : Icc (0:ℝ) T → Field M) (C : ℝ), Continuous w ∧ ∀ t,
      ‖w t‖ ≤ C ∧ ⇑(w t) =ᵐ[M.μ] fun ξ => W.ρ ξ ^ j •
        (StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν x) t).val ξ := by
  let u := StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν x)
  have hu : ContinuousOn u (Icc 0 T) := StokesEvaluation.trace_cont _ _ _
  have moments := CriticalTraceMoments.nativeRadial M b hT hν D radius x j smooth
  apply assemble D radius j (fun t : Icc (0:ℝ) T => (u t).val)
    ((solenoidal M).subtypeL.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hu))
    (fun t => moments t t.property)
  intro i
  obtain ⟨f,C,c,rep⟩ := CriticalTraceMoments.continuousCoordinate M b hT hν (D i) x j (smooth i)
  exact ⟨fun t => (f t).val,
    (solenoidal M).subtypeL.continuous.comp (continuousOn_iff_continuous_domRestrict.mp c),
    fun t => (rep t t.property).2⟩

/-- A single raw initial-mode moment gives a uniform, continuous representative of the
next physical trace moment throughout the solved nonlinear slab. -/
def UniformGain (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M) : Prop :=
  ∀ {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (p : CriticalEndpoint.Slab M T),
    CriticalEndpoint.solves M b (-B) hT hν p → ∀ j : ℕ,
    MemLp (fun ξ => W.ρ ξ ^ j • modes p.1.1 ξ) 2 M.μ →
      ∃ (w : Icc (0:ℝ) T → Field M) (C : ℝ), Continuous w ∧ ∀ t,
        ‖w t‖ ≤ C ∧ ⇑(w t) =ᵐ[M.μ] fun ξ => W.ρ ξ^(j+1) •
          (StokesEvaluation.trace (scale M) hT p t).val ξ

private theorem solved (M : Model d Ω) {b : Bool} (B : H M →L[ℝ] H M →L[ℝ] H M)
    {W : Radius M} (D : Fin d → Direction W) (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (emb : ∀ {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν), ∃ c : ℝ, 0 ≤ c ∧ GraphData.Bounded M b hT hν c)
    (adv : ∀ i h u v, CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h (B u v) =
      B (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h u)
        (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h v)) : UniformGain M b B W := by
  intro T ν hT hν p sol j hm
  obtain ⟨c,hc,E⟩ := emb hT hν
  obtain ⟨x,hx,smooth⟩ := CriticalGraphOrbit.regularity M hT hν E hc B D adv p sol
  exact hx ▸ weighted_trace D radius b hT hν x (j+1)
    (fun i => smooth i (j+1) (dataOrder (D i) p.1.1 j hm).contDiffAt)

/-- Euclidean critical restarts have the actual continuous, uniformly bounded
radial trace field of the next order on the whole closed slab. -/
theorem euclidean (n : ℕ) : UniformGain (FourierTrace.euclidean (n+2)) true
    (SpatialFlux.Euclidean.B n) (physical _ true) := by
  apply solved _ _ euclideanDirection CriticalHighMoments.euclidean_radius
  · intro T ν hT hν
    exact ⟨_,by unfold CriticalDuhamel.Euclidean.constant; positivity,CriticalDuhamel.Euclidean.embedding n hT hν⟩
  · exact fun i h u v => CriticalFluxPhase.euclidean n i h u v

/-- Periodic critical restarts enjoy the same uniform, strongly continuous
physical radial control, for both native mean-zero charts. -/
theorem periodic (n : ℕ) (hom : Bool) : UniformGain (FourierTrace.periodic (n+2) hom) (!hom)
    (SpatialFlux.Periodic.B n hom) (physical _ (!hom)) := by
  apply solved _ _ (periodicDirection hom) (CriticalHighMoments.periodic_radius hom)
  · intro T ν hT hν
    exact ⟨_,by unfold CriticalDuhamel.Periodic.constant; positivity,CriticalDuhamel.Periodic.embedding n hom hT hν⟩
  · exact fun i h u v => CriticalFluxPhase.periodic n hom i h u v

#print axioms euclidean
#print axioms periodic
#print axioms weighted_trace
end
end AttackOnStokes.Bridges.CriticalRadialContinuity
