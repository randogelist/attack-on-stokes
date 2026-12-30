import Spine.Bridges.GraphData
import Spine.Bridges.StokesCausality

/-!
The causal restriction argument only needs the spectral model. Keeping
that model abstract avoids unfolding the periodic coefficients in every
trace and forcing comparison.
-/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

namespace Windows

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

/-- Project from the actual solver pair. The second component is scaled
even though the first component is unchanged. -/
private theorem data_fst {A B : Type*} {p : A × B} {a : A} {b : B}
    (h : p = (a, b)) : p.1 = a := congrArg Prod.fst h

private theorem data_snd {A B : Type*} {p : A × B} {a : A} {b : B}
    (h : p = (a, b)) : p.2 = b := congrArg Prod.snd h

theorem solve_initial {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : GraphData.Data M T) :
    (GraphData.solve M false hT hν x).1.1 = x.fst := by
  let u := GraphData.solve M false hT hν x
  have p : (graphEquiv M false hT hν u).1 = u.1.1 :=
    congrArg Prod.fst (graphEquiv_apply M false hT hν u)
  have e := data_fst (GraphData.data_eq M false hT hν x)
  exact p.symm.trans e

/-- Eliminate equality in L² before comparing representatives on a prefix. -/
private theorem scaled_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ η : Measure ℝ} (h : η ≤ μ) (c : ℝ) (x : Lp E 2 μ)
    {f : Lp E 2 μ} (hf : f = c • x) (g : ℝ → E) (hx : (x : ℝ → E) =ᵐ[η] g) :
    (f : ℝ → E) =ᵐ[η] fun t => c • g t := by
  subst f
  filter_upwards [(Lp.coeFn_smul c x).filter_mono (ae_mono h), hx] with t a b
  exact a.trans (congrArg (fun z : E => c • z) b)

/-- Recover the physical forcing from the normalized input on any
smaller measure where the input has the given representative. -/
theorem solve_force_ae {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : GraphData.Data M T) {η : Measure ℝ} (h : η ≤ volume.restrict (Icc 0 T))
    (g : ℝ → H M) (hx : (x.snd : ℝ → H M) =ᵐ[η] g) :
    ((graphEquiv M false hT hν (GraphData.solve M false hT hν x)).2 : ℝ → H M)
      =ᵐ[η] fun t => Real.sqrt ν • g t := by
  have e := data_snd (GraphData.data_eq M false hT hν x)
  exact scaled_ae (E := H M) h (Real.sqrt ν) x.snd e g hx

/-- The actual native middle field commutes with restriction. Both
Stokes solutions have the same normalized forcing and initial trace.
The proved cross-horizon Stokes heat formula identifies the traces. -/
theorem middle_restrict {S T ν : ℝ} (hS : 0 < S) (ht : S ≤ T) (hν : 0 < ν)
    (x : GraphData.Data M T) (y : GraphData.Data M S)
    (initial : y.fst = x.fst)
    (forcing : (y.snd : ℝ → H M) =ᵐ[volume.restrict (Icc 0 S)] x.snd) :
    GraphData.mid M (b:=false) (hT:=hS) (hν:=hν) y
      =ᵐ[volume.restrict (Icc 0 S)]
    GraphData.mid M (b:=false) (hT:=hS.trans_le ht) (hν:=hν) x := by
  have hμ : volume.restrict (Icc 0 S) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono_set _ (Icc_subset_Icc_right ht)
  let hT := hS.trans_le ht
  let u := GraphData.solve M false hT hν x
  let v := GraphData.solve M false hS hν y
  have au := solve_initial M hT hν x
  have av := solve_initial M hS hν y
  have fx := solve_force_ae M hT hν x hμ x.snd Filter.EventuallyEq.rfl
  have fy := solve_force_ae M hS hν y le_rfl x.snd forcing
  have force := fx.trans fy.symm
  filter_upwards [StokesEvaluation.trace_ae (scale M) hS v,
    (StokesEvaluation.trace_ae (scale M) hT u).filter_mono (ae_mono hμ),
    ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Icc] with r hv hu hr
  have e := StokesCausality.equal_history M false hT hS hν u v
    (au.trans (initial.symm.trans av.symm)) force hr ht le_rfl
  have high := StokesCausality.injective_embedding M (hv.symm.trans (e.symm.trans hu))
  exact congrArg (SpectralInterpolation.middle M) high

end Windows
end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
