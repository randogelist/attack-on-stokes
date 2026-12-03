import Spine.Bridges.CriticalCoefficientTime

namespace AttackOnStokes.Bridges.CriticalWeightedTime
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology ContDiff
noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable (μ : Measure Ω) (w : Ω → ℝ)
local notation "ModeSpace" => Lp V 1 μ

/-- The closed graph of pointwise multiplication by a fixed real Fourier weight. -/
private def graph : Submodule ℝ (ModeSpace × ModeSpace) where
  carrier := {p | ⇑p.2 =ᵐ[μ] fun ξ => w ξ • p.1 ξ}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E:=V) (p:=1) (μ:=μ)] with ξ h
    change (0 : ModeSpace) ξ = w ξ • (0 : ModeSpace) ξ
    rw [h]; exact (smul_zero _).symm
  add_mem' {p q} hp hq := by
    filter_upwards [hp,hq,Lp.coeFn_add p.2 q.2,Lp.coeFn_add p.1 q.1] with ξ h₁ h₂ h₃ h₄
    change (p.2+q.2) ξ = w ξ • (p.1+q.1) ξ
    rw [h₃,h₄]
    change p.2 ξ + q.2 ξ = _ • (p.1 ξ + q.1 ξ)
    rw [smul_add,h₁,h₂]
  smul_mem' c p hp := by
    filter_upwards [hp,Lp.coeFn_smul c p.2,Lp.coeFn_smul c p.1] with ξ h₁ h₂ h₃
    change (c • p.2) ξ = w ξ • (c • p.1) ξ
    rw [h₂,h₃]
    change c • p.2 ξ = _
    rw [h₁]
    exact smul_comm _ _ _

omit [CompleteSpace V] in
private theorem closed : IsClosed ((graph (V:=V) μ w) : Set (ModeSpace × ModeSpace)) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨φ,hφ,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_fst.continuousAt.tendsto.comp hx)).exists_seq_tendsto_ae
  have hL : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 x.2) :=
    (continuous_snd.continuousAt.tendsto.comp hx).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have good : ∀ᵐ ξ ∂μ, ∀ n : ℕ, (u (φ (ψ n))).2 ξ = w ξ • (u (φ (ψ n))).1 ξ :=
    ae_all_iff.mpr fun n => hu (φ (ψ n))
  filter_upwards [good,h₁,h₂] with ξ he hh hl
  exact tendsto_nhds_unique hl (((hh.comp hψ.tendsto_atTop).const_smul (w ξ)).congr fun n => (he n).symm)

omit [CompleteSpace V] in
private theorem single {x y z : ModeSpace} (hy : (x,y) ∈ graph μ w) (hz : (x,z) ∈ graph μ w) : y=z := by
  change ⇑y =ᵐ[μ] fun ξ => w ξ • x ξ at hy
  change ⇑z =ᵐ[μ] fun ξ => w ξ • x ξ at hz
  exact Lp.ext (hy.trans hz.symm)

/-- A continuous weighted rate is the strong L¹ derivative of the weighted velocity.
The weight may be unbounded. Only the time derivative of the unweighted velocity is used. -/
theorem onSlab {a b : ℝ} (hab : a < b) (F R WF WR : ℝ → ModeSpace)
    (cR : ContinuousOn R (Icc a b)) (cWR : ContinuousOn WR (Icc a b))
    (dF : ∀ t ∈ Icc a b, HasDerivWithinAt F (R t) (Icc a b) t)
    (f : ∀ t ∈ Icc a b, ⇑(WF t) =ᵐ[μ] fun ξ => w ξ • F t ξ)
    (r : ∀ t ∈ Icc a b, ⇑(WR t) =ᵐ[μ] fun ξ => w ξ • R t ξ) :
    ∀ t ∈ Icc a b, HasDerivWithinAt WF (WR t) (Icc a b) t :=
  CriticalCoefficientTime.liftDerivative (graph μ w) (closed μ w) (single μ w)
    hab F R WF WR cR cWR dF f r

/-- Interior version accepting ordinary time derivatives of the unweighted velocity. -/
theorem interior {a b : ℝ} (F R WF WR : ℝ → ModeSpace)
    (cR : ContinuousOn R (Ioo a b)) (cWR : ContinuousOn WR (Ioo a b))
    (dF : ∀ t ∈ Ioo a b, HasDerivAt F (R t) t)
    (f : ∀ t ∈ Ioo a b, ⇑(WF t) =ᵐ[μ] fun ξ => w ξ • F t ξ)
    (r : ∀ t ∈ Ioo a b, ⇑(WR t) =ᵐ[μ] fun ξ => w ξ • R t ξ) :
    ∀ t ∈ Ioo a b, HasDerivAt WF (WR t) t := by
  intro t ht
  obtain ⟨l,hal,hlt⟩ := exists_between ht.1
  obtain ⟨s,hts,hsb⟩ := exists_between ht.2
  have sub : Icc l s ⊆ Ioo a b := Icc_subset_Ioo hal hsb
  exact (onSlab μ w (hlt.trans hts) F R WF WR (cR.mono sub) (cWR.mono sub)
    (fun z hz => (dF z (sub hz)).hasDerivWithinAt) (fun z hz => f z (sub hz)) (fun z hz => r z (sub hz))
    t ⟨hlt.le,hts.le⟩).hasDerivAt (Icc_mem_nhds hlt hts)

#print axioms onSlab
#print axioms interior
end
end AttackOnStokes.Bridges.CriticalWeightedTime
