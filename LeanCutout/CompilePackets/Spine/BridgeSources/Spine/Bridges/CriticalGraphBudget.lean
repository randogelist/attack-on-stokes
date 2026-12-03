import Spine.Bridges.CriticalMetric
namespace AttackOnStokes.Bridges.CriticalGraphBudget
open MeasureTheory Set FourierTrace StokesSpectrum SpectralInterpolation CriticalMetric
open scoped ENNReal InnerProductSpace Interval
noncomputable section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable (W : Radius M) (q : ℕ) (b : Bool)
abbrev slab (T : ℝ) := StokesEvaluation.X (scale M) T
abbrev Bilinear := H M →L[ℝ] H M →L[ℝ] H M
def magnitude (u : H M) := ‖G M b (Q W q u)‖^2

private theorem int_pair {T : ℝ} (u v : F M T) :
    IntegrableOn (fun r => ⟪Q W q (v r),Q W q (u r)⟫_ℝ) (Icc 0 T) := by
  have hv := (Q W q).comp_memLp' (Lp.memLp v)
  have hu := (Q W q).comp_memLp' (Lp.memLp u)
  exact (hv.norm.integrable_mul hu.norm).mono' (hv.1.inner (𝕜:=ℝ) hu.1) (.of_forall fun r => norm_inner_le_norm _ _)

private theorem int_diss {T : ℝ} (u : F M T) : IntegrableOn (fun r => magnitude M W q b (u r)) (Icc 0 T) :=
  ((G M b).comp_memLp' ((Q W q).comp_memLp' (Lp.memLp u))).integrable_norm_pow (p:=2) (by decide)

variable {T ν : ℝ} (hT : 0<T) (x : slab M T) (B : Bilinear M)
def size (t : ℝ) := ‖Q W q (StokesEvaluation.trace (scale M) hT x t)‖
abbrev μ := ‖Q W q x.1.1‖
def nonlinear (r : ℝ) := -⟪Q W q (B (middle M (x.1.2.1 r)) (middle M (x.1.2.1 r))), Q W q (x.1.2.1 r)⟫_ℝ
def localEquation := ∀ᵐ r ∂volume.restrict (Icc 0 T), x.1.2.2 r + ν • D M b (x.1.2.1 r) =
    -B (middle M (x.1.2.1 r)) (middle M (x.1.2.1 r))

private theorem scalar_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : E →L[ℝ] E)
    (v w f u : E) (ν m : ℝ) (eq : v + ν • w = -f) (em : ⟪P w,P u⟫_ℝ=m) :
    ⟪P v,P u⟫_ℝ = -ν*m - ⟪P f,P u⟫_ℝ := by
  have h := congrArg P eq
  rw [map_add,map_smul,map_neg] at h
  have e : ⟪P v + ν • P w,P u⟫_ℝ = ⟪-P f,P u⟫_ℝ := congrArg (fun z : E => ⟪z,P u⟫_ℝ) h
  rw [inner_add_left,real_inner_smul_left,inner_neg_left,em] at e; linarith

theorem rate (sol : localEquation M b x B (ν:=ν)) : ∀ᵐ r ∂volume.restrict (Icc 0 T),
    ⟪Q W q (x.1.2.2 r),Q W q (x.1.2.1 r)⟫_ℝ =
      -ν*magnitude M W q b (x.1.2.1 r)+nonlinear M W q x B r := by
  filter_upwards [sol] with r hr
  exact scalar_rate (Q W q) _ _ _ _ _ _ hr (dissipation W q b _)

theorem balance (sol : localEquation M b x B (ν:=ν)) (t : ℝ) (ht : t∈Icc 0 T) :
    (size M W q hT x t)^2-(μ M W q x)^2 =
      ∫ r in Icc 0 t, 2*(-ν*magnitude M W q b (x.1.2.1 r)+nonlinear M W q x B r) := by
  apply (GraphEnergyBalance.weighted (scale M) hT x (Q W q) (commute W q) t ht).trans
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) (rate M W q b x B sol)] with r h
  rw [h]

set_option maxHeartbeats 600000 in
/-- Every solution of the actual weak graph equation obeys the uniform
small-data budget supplied by its physical spatial diagonal estimate. -/
theorem budget (C : ℝ) (hC : 0≤C) (sol : localEquation M b x B (ν:=ν)) (small : C*(μ M W q x)<ν)
    (diag : ∀ u : H M, -⟪Q W q (B (middle M u) (middle M u)),Q W q u⟫_ℝ ≤ C*‖Q W q (J M u)‖*magnitude M W q b u)
    (t : ℝ) (ht : t∈Icc 0 T) : (size M W q hT x t)^2+
      2*(ν-C*(μ M W q x))*(∫ r in Icc 0 t, magnitude M W q b (x.1.2.1 r)) ≤ (μ M W q x)^2 := by
  have hB := int_diss M W q b x.1.2.1
  apply CriticalBarrier.budget hC (norm_nonneg _) small (size M W q hT x) (fun r => magnitude M W q b (x.1.2.1 r))
    (nonlinear M W q x B) (((Q W q).continuous.comp_continuousOn (StokesEvaluation.trace_cont (scale M) hT x)).norm)
    (fun _ _ => norm_nonneg _) hB _ (.of_forall fun _ => sq_nonneg _) _ (balance M W q b hT x B sol) t ht
  · have hi := (int_pair M W q x.1.2.1 x.1.2.2).add (hB.const_mul ν)
    apply hi.congr
    filter_upwards [rate M W q b x B sol] with r h
    change ⟪_,_⟫_ℝ+ν*magnitude M W q b (x.1.2.1 r) = nonlinear M W q x B r; linarith
  · filter_upwards [StokesEvaluation.trace_ae (scale M) hT x] with r h
    have e : size M W q hT x r = ‖Q W q (J M (x.1.2.1 r))‖ := congrArg (fun z : H M => ‖Q W q z‖) h
    rw [e]; exact diag _

/-- Exact ordinary kinetic identity whenever the signed physical transport
pairing is zero on the solenoidal slices. -/
theorem kinetic (sol : localEquation M b x B (ν:=ν))
    (cancel : ∀ u : H M, ⟪Q W q (B (middle M u) (middle M u)),Q W q u⟫_ℝ=0)
    (t : ℝ) (ht : t∈Icc 0 T) :
    (size M W q hT x t)^2+2*ν*(∫ r in Icc 0 t, magnitude M W q b (x.1.2.1 r)) = (μ M W q x)^2 := by
  have eq := balance M W q b hT x B sol t ht
  simp only [nonlinear,cancel,neg_zero,add_zero] at eq
  rw [integral_const_mul,integral_const_mul] at eq; linarith

#print axioms budget
#print axioms kinetic
end
end AttackOnStokes.Bridges.CriticalGraphBudget