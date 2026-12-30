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
  have eu := GraphData.data_eq M false hT hν x
  have ev := GraphData.data_eq M false hS hν y
  have au : u.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hT hν u)).symm.trans (congrArg Prod.fst eu)
  have av : v.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hS hν v)).symm.trans
      ((congrArg Prod.fst ev).trans initial)
  have fu : (graphEquiv M false hT hν u).2 = Real.sqrt ν • x.snd := congrArg Prod.snd eu
  have fv : (graphEquiv M false hS hν v).2 = Real.sqrt ν • y.snd := congrArg Prod.snd ev
  have force : ((graphEquiv M false hT hν u).2 : ℝ → H M)
      =ᵐ[volume.restrict (Icc 0 S)] (graphEquiv M false hS hν v).2 := by
    rw [fu,fv]
    filter_upwards [(Lp.coeFn_smul (Real.sqrt ν) x.snd).filter_mono (ae_mono hμ),
      Lp.coeFn_smul (Real.sqrt ν) y.snd, forcing] with r hu hv e
    exact hu.trans ((congrArg (fun z : H M => Real.sqrt ν • z) e.symm).trans hv.symm)
  filter_upwards [StokesEvaluation.trace_ae (scale M) hS v,
    (StokesEvaluation.trace_ae (scale M) hT u).filter_mono (ae_mono hμ),
    ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Icc] with r hv hu hr
  have e := StokesCausality.equal_history M false hT hS hν u v
    (au.trans av.symm) force hr ht le_rfl
  have high := StokesCausality.injective_embedding M (hv.symm.trans (e.symm.trans hu))
  exact congrArg (SpectralInterpolation.middle M) high

end Windows
end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
