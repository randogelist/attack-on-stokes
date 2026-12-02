import Spine.Bridges.StokesGraph
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
namespace AttackOnStokes.Bridges.StokesTensor
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace ContDiff
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev μ (T : ℝ) := volume.restrict (Icc 0 T)
abbrev F (V : Type*) [NormedAddCommGroup V] (T : ℝ) := StokesGraph.TimeField V T

def timeCore (T : ℝ) : Set (F ℝ T) := {g | ∃ φ : ℝ → ℝ, (fun r => g r) =ᵐ[μ T] φ ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ}

def tensor (T : ℝ) (v : V) : F ℝ T →L[ℝ] F V T :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 2 (μ T)

theorem tensor_ae (T : ℝ) (v : V) (b : F ℝ T) : ∀ᵐ r ∂μ T, tensor T v b r = b r • v :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp b

def span (T : ℝ) (D : Set V) : Submodule ℝ (F V T) :=
  Submodule.span ℝ {x | ∃ b ∈ timeCore T, ∃ v ∈ D, x=tensor T v b}

private theorem tensor_indicator {T : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hm : μ T s ≠ ⊤) (v : V) :
    tensor T v (indicatorConstLp 2 hs hm (1:ℝ)) = indicatorConstLp 2 hs hm v := by
  apply Lp.ext
  filter_upwards [tensor_ae T v (indicatorConstLp 2 hs hm (1:ℝ)),
    (indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hm) (c:=(1:ℝ))),
    (indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hm) (c:=v))] with r ht hb hv
  rw [ht,hb,hv]; by_cases h : r∈s <;> simp [h]

theorem dense (T : ℝ) (D : Set V) (hD : Dense D) : Dense ((span T D : Submodule ℝ (F V T)) : Set (F V T)) := by
  let W := (span T D).topologicalClosure
  have td : Dense (timeCore T) := Lp.dense_hasCompactSupport_contDiff (F:=ℝ) (E:=ℝ) (μ:=μ T) (p:=2) (by decide)
  have spatial {v : V} (hv : v∈D) (b : F ℝ T) : tensor T v b ∈ W := by
    obtain ⟨p,hp,lim⟩ := mem_closure_iff_seq_limit.mp (td b)
    apply (span T D).isClosed_topologicalClosure.mem_of_tendsto ((tensor T v).continuous.continuousAt.tendsto.comp lim)
    exact .of_forall fun n => (span T D).le_topologicalClosure (Submodule.subset_span ⟨p n,hp n,v,hv,rfl⟩)
  intro x; change x ∈ W
  apply Lp.induction (p:=2) (μ:=μ T) (by decide) (fun y => y∈W) ?_ ?_ (span T D).isClosed_topologicalClosure x
  · intro c s hs hμ
    obtain ⟨v,hv,lim⟩ := mem_closure_iff_seq_limit.mp (hD c)
    have hlim : Tendsto (fun n => indicatorConstLp 2 hs hμ.ne (v n)) atTop (𝓝 (indicatorConstLp 2 hs hμ.ne c)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h := (lim.sub (tendsto_const_nhds (x:=c))).norm.mul_const ((μ T).real s ^ (1 / (2:ℝ≥0∞).toReal))
      simpa only [indicatorConstLp_sub,norm_indicatorConstLp (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
        sub_self,norm_zero,zero_mul] using h
    change indicatorConstLp 2 hs hμ.ne c ∈ W
    apply (span T D).isClosed_topologicalClosure.mem_of_tendsto hlim
    exact .of_forall fun n => (tensor_indicator hs hμ.ne (v n)) ▸ spatial (hv n) (indicatorConstLp 2 hs hμ.ne 1)
  · intro f g hf hg disjoint hf' hg'; exact W.add_mem hf' hg'

#print axioms dense
end
end AttackOnStokes.Bridges.StokesTensor
