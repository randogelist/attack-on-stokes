import XRegular.QFAMovingTestEdges
import XRegular.QFATransportLimit

/-! C04a/C05a: put both weak velocity factors in the same fixed tensor.
On every finite window the tensor belongs to time L¹, space L². Pair
against the moving L² gradient. This is the lower-norm route, not the
stronger time-L², space-L³ approximation of the moving gradients. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon.QuasiFeffermanA
open QFA.Representation
open scoped ENNReal Interval Topology

noncomputable section

/-- Interpolation between the native L² readout and native L⁶ embedding.
Use one common bound on both norms to avoid losing the zero field. -/
theorem graph_velocity_L3_bound (v : PhysicalH1Sigma) :
    let C := max 1 ‖physicalH1SigmaL6‖
    MemLp (⇑(v.val 0)) 3 volume ∧
      (eLpNorm (v.val 0) 3 volume).toReal ≤ C * ‖v‖ := by
  let C := max 1 ‖physicalH1SigmaL6‖
  let B := ENNReal.ofReal (C * ‖v‖)
  have hc : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := zero_le_one.trans hc
  have h2 : eLpNorm (v.val 0) 2 volume ≤ B := by
    rw [← Lp.enorm_def]
    change ENNReal.ofReal ‖v.val 0‖ ≤ _
    exact ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le v.val 0).trans
      (le_mul_of_one_le_left (norm_nonneg _) hc))
  have h6 : eLpNorm (v.val 0) 6 volume ≤ B := by
    rw [← eLpNorm_congr_ae (physicalH1SigmaL6_ae v), ← Lp.enorm_def]
    change ENNReal.ofReal ‖physicalH1SigmaL6 v‖ ≤ _
    exact ENNReal.ofReal_le_ofReal ((physicalH1SigmaL6.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hb : eLpNorm (v.val 0) 3 volume ≤ B := by
    calc
      _ ≤ eLpNorm (v.val 0) 2 volume ^ (1 / 2 : ℝ) *
          eLpNorm (v.val 0) 6 volume ^ (1 / 2 : ℝ) :=
        eLpNorm_three_le_interpolation _ _ (Lp.aestronglyMeasurable _)
      _ ≤ B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
        gcongr
      _ = B := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  have hfin : B ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨⟨Lp.aestronglyMeasurable _,hb.trans_lt hfin.lt_top⟩,?_⟩
  exact (ENNReal.toReal_mono hfin hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _)))

/-- The actual L³ velocity, with the same representative as the L²
graph. This uses the linear-lift pattern of native ConditionalTail,
but does not alter that shared source or introduce a new carrier. -/
def graphL3 : PhysicalH1Sigma →L[ℝ] Lp Space 3 (volume : Measure Space) := by
  let A := graphCoordinate 0
  let m (v : PhysicalH1Sigma) : MemLp (⇑(A v)) 3 volume :=
    (graph_velocity_L3_bound v).1
  let F (v : PhysicalH1Sigma) := (m v).toLp _
  let L : PhysicalH1Sigma →ₗ[ℝ] Lp Space 3 (volume : Measure Space) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(m (u+v)).coeFn_toLp,(m u).coeFn_toLp,(m v).coeFn_toLp,
          Lp.coeFn_add (F u) (F v),Lp.coeFn_add (A u) (A v)] with x hs hu hv hx hA
        change F (u+v) x = _
        rw [show F (u+v) x = A (u+v) x from hs,map_add,hA,hx,Pi.add_apply]
        exact congrArg₂ (· + ·) hu.symm hv.symm
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(m (c • u)).coeFn_toLp,(m u).coeFn_toLp,
          Lp.coeFn_smul c (F u),Lp.coeFn_smul c (A u)] with x hs hu hx hA
        change F (c • u) x = (c • F u) x
        rw [show F (c • u) x = A (c • u) x from hs,map_smul,hA,hx,Pi.smul_apply]
        exact congrArg (c • ·) hu.symm }
  apply L.mkContinuous (max 1 ‖physicalH1SigmaL6‖)
  intro v
  change ‖F v‖ ≤ _
  rw [Lp.norm_def,eLpNorm_congr_ae (m v).coeFn_toLp]
  exact (graph_velocity_L3_bound v).2

theorem graphL3_ae (v : PhysicalH1Sigma) :
    ⇑(graphL3 v) =ᵐ[volume] v.val 0 :=
  (graph_velocity_L3_bound v).1.coeFn_toLp

/-- Fixed physical stress column (b_j)c, in spatial L², using the
already constructed native 6×3 Hölder map. -/
def stressColumn (j : Fin 3) (b c : PhysicalH1Sigma) : SpatialL2 :=
  convectionCoordinate j (physicalH1SigmaL6 b) (graphL3 c)

theorem stressColumn_ae (j : Fin 3) (b c : PhysicalH1Sigma) :
    ⇑(stressColumn j b c) =ᵐ[volume] fun x =>
      inner ℝ (b.val 0 x) (coordinateVector j) • c.val 0 x := by
  filter_upwards [convectionCoordinate_ae j (physicalH1SigmaL6 b) (graphL3 c),
    physicalH1SigmaL6_ae b,graphL3_ae c] with x h hb hc
  exact h.trans (congrArg₂ (fun a z : Space => inner ℝ a (coordinateVector j) • z) hb hc)

theorem stressColumn_norm (j : Fin 3) (b c : PhysicalH1Sigma) :
    ‖stressColumn j b c‖ ≤
      ‖physicalH1SigmaL6‖ * ‖graphL3‖ * ‖b‖ * ‖c‖ := by
  calc
    _ ≤ ‖convectionCoordinate j‖ * ‖physicalH1SigmaL6 b‖ * ‖graphL3 c‖ :=
      (convectionCoordinate j).le_opNorm₂ _ _
    _ ≤ 1 * (‖physicalH1SigmaL6‖ * ‖b‖) * (‖graphL3‖ * ‖c‖) := by
      gcongr
      · exact norm_convectionCoordinate_le_one j
      · exact physicalH1SigmaL6.le_opNorm b
      · exact graphL3.le_opNorm c
    _ = _ := by ring

/-- The pointwise spatial pairing with the actual moving gradient. -/
theorem transport_eq_stress (b c : PhysicalH1Sigma) (D : Fin 3 → SpatialL2) :
    transport (b.val 0) D (c.val 0) =
      ∑ j : Fin 3, inner ℝ (stressColumn j b c) (D j) := by
  let F := fun j : Fin 3 => stressColumn j b c
  have iF (j : Fin 3) : Integrable (fun x : Space => inner ℝ (F j x) (D j x)) volume := by
    apply ((Lp.memLp (F j)).norm.integrable_mul (Lp.memLp (D j)).norm).mono'
      ((Lp.aestronglyMeasurable (F j)).inner (Lp.aestronglyMeasurable (D j)))
    exact .of_forall fun x => norm_inner_le_norm (F j x) (D j x)
  simp_rw [MeasureTheory.L2.inner_def]
  rw [← integral_finsetSum _ (fun j _ => iF j)]
  unfold transport
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => stressColumn_ae j b c)] with x h
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℝ (inner ℝ (b.val 0 x) (coordinateVector j) • D j x) (c.val 0 x) =
    inner ℝ (F j x) (D j x)
  rw [show F j x = _ from h j,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (D j x) (c.val 0 x)]

/-- The graph trilinear form is continuous in all three actual H¹
states. This will feed compact-test skew extension in C05. -/
def graphTransport (b v c : PhysicalH1Sigma) : ℝ :=
  ∑ j : Fin 3, inner ℝ (stressColumn j b c) (v.val j.succ)

theorem graphTransport_eq (b v c : PhysicalH1Sigma) :
    graphTransport b v c = transport (b.val 0) (fun j => v.val j.succ) (c.val 0) :=
  (transport_eq_stress b c _).symm

theorem continuous_graphTransport :
    Continuous (fun z : PhysicalH1Sigma × PhysicalH1Sigma × PhysicalH1Sigma =>
      graphTransport z.1 z.2.1 z.2.2) := by
  unfold graphTransport
  apply continuous_finset_sum
  intro j _
  have h1 : Continuous (fun z : PhysicalH1Sigma × PhysicalH1Sigma × PhysicalH1Sigma =>
      stressColumn j z.1 z.2.2) := by
    unfold stressColumn
    exact ((convectionCoordinate j).continuous.comp
      (physicalH1SigmaL6.continuous.comp continuous_fst)).clm_apply
      (graphL3.continuous.comp (continuous_snd.comp continuous_snd))
  exact h1.inner ((graphCoordinate j.succ).continuous.comp (continuous_fst.comp continuous_snd))

/-- The same weak graph supplied by weak_window_energy_classes yields an
integrable physical stress on each finite time interval. No arbitrary
time representative of an H¹ graph is identified at exceptional times. -/
theorem stressColumn_time_integrable {μ : Measure ℝ}
    {b c : ℝ → PhysicalH1Sigma} (hb : MemLp b 2 μ) (hc : MemLp c 2 μ)
    (j : Fin 3) :
    Integrable (fun t => stressColumn j (b t) (c t)) μ := by
  have hm : AEStronglyMeasurable (fun t => stressColumn j (b t) (c t)) μ := by
    unfold stressColumn
    apply Continuous.comp_aestronglyMeasurable₂
      (g := fun a z => convectionCoordinate j a z)
    · exact ((convectionCoordinate j).continuous.comp continuous_fst).clm_apply continuous_snd
    · exact physicalH1SigmaL6.continuous.comp_aestronglyMeasurable hb.1
    · exact graphL3.continuous.comp_aestronglyMeasurable hc.1
  let K := ‖physicalH1SigmaL6‖ * ‖graphL3‖
  apply ((hb.norm.integrable_mul hc.norm).const_mul K).mono' hm
  filter_upwards with t
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h := stressColumn_norm j (b t) (c t)
  simpa only [K, mul_assoc] using h

/-- C04a: a fixed family of three integrable L² stress columns, with
the exact physical contraction for every moving L² gradient at a.e.
time. The same null set works for all three columns and all tests. -/
theorem weak_stress_family {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) :
    ∃ F : Fin 3 → ℝ → SpatialL2,
      (∀ j, Integrable (F j) (volume.restrict (Ioc 0 T))) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ D : Fin 3 → SpatialL2,
        transport (u t) D (u t) = ∑ j, inner ℝ (F j t) (D j) := by
  obtain ⟨_,b,hb,hrep⟩ := weak_window_energy_classes hν hT hu
  let F (j : Fin 3) (t : ℝ) := stressColumn j (b t) (b t)
  refine ⟨F,fun j => stressColumn_time_integrable hb hb j,?_⟩
  filter_upwards [hrep] with t ht
  intro D
  simpa only [F,ht.1] using transport_eq_stress (b t) (b t) D

/-- C04b: a single stress pairing is stable against uniform graph
errors. This quantitative estimate is enough for the moving
convection term and the viscosity term after the physical test
calibration. Only the fixed tensor needs time L¹ integrability. -/
theorem fixed_column_work_error {μ : Measure ℝ} {F X Y : ℝ → SpatialL2}
    (hF : Integrable F μ) (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) {B ε : ℝ} (hB : 0 ≤ B)
    (hε : 0 ≤ ε) (bound : ∀ᵐ t ∂μ, ‖Y t‖ ≤ B)
    (err : ∀ᵐ t ∂μ, ‖X t - Y t‖ ≤ ε) :
    Integrable (fun t => inner ℝ (F t) (X t)) μ ∧
    Integrable (fun t => inner ℝ (F t) (Y t)) μ ∧
    |(∫ t, inner ℝ (F t) (X t) ∂μ) -
      ∫ t, inner ℝ (F t) (Y t) ∂μ| ≤ ε * ∫ t, ‖F t‖ ∂μ := by
  have hbX : ∀ᵐ t ∂μ, ‖X t‖ ≤ ε+B := by
    filter_upwards [bound,err] with t ht he
    calc
      ‖X t‖ = ‖(X t-Y t)+Y t‖ := by rw [sub_add_cancel]
      _ ≤ ‖X t-Y t‖+‖Y t‖ := norm_add_le _ _
      _ ≤ ε+B := add_le_add he ht
  have iX : Integrable (fun t => inner ℝ (F t) (X t)) μ := by
    apply (hF.norm.mul_const (ε+B)).mono'
      (hF.aestronglyMeasurable.inner hX)
    filter_upwards [hbX] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  have iY : Integrable (fun t => inner ℝ (F t) (Y t)) μ := by
    apply (hF.norm.mul_const B).mono'
      (hF.aestronglyMeasurable.inner hY)
    filter_upwards [bound] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  refine ⟨iX,iY,?_⟩
  rw [← integral_sub iX iY]
  calc
    _ ≤ ∫ t, ‖inner ℝ (F t) (X t) - inner ℝ (F t) (Y t)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, ε * ‖F t‖ ∂μ := by
      apply integral_mono_ae (iX.sub iY).norm (hF.norm.const_mul ε)
      filter_upwards [err] with t ht
      rw [← inner_sub_right,mul_comm ε]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    _ = _ := integral_const_mul _ _

end
end AttackOnStokes.QFAEquivalence3.BottomUp
