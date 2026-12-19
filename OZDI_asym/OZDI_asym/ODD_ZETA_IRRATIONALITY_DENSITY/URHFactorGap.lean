import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBTier

/-!
# The scaled gap at the completion factor

The normalized Dirichlet series contributes a vanishing scaled error.
Hence the factor gap tends to zero on the line and eventually exceeds
each fixed threshold below two in the presence of a reflected pair.
Both conclusions use only the adapter and the given object's decompositions
and factorization.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

variable {ι : Type} {Z : ι → ℂ → Prop}

def adapterFactorGap (G : GlobalPLSIAdapter Z) (i : ι)
    (L : Factorization (G.data i)) (j : ℕ) : ℝ :=
  oddAnchor j * (factorTerm L.factor j - criticalResolvent (G.data i) (oddAnchor j))

theorem adapterFactorGap_zero (G : GlobalPLSIAdapter Z) (i : ι)
    (L : Factorization (G.data i))
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j))
    (h : ∀ s, Z i s → s.re = (1 : ℝ) / 2) :
    Tendsto (adapterFactorGap G i L) atTop (𝓝 0) := by
  let M := movingReadout G i oddAnchor_grows dec
  have ht := (L.approx dec).neg
  rw [neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have hz : axisKernel (oddAnchor j) =ᵐ[M.divisor] (fun _ => 0) := by
    filter_upwards [M.support] with p hp
    obtain ⟨s, hs, he⟩ := hp
    simp [axisKernel, he, h s hs]
  have he : fullResolvent (G.data i) (oddAnchor j) -
      criticalResolvent (G.data i) (oddAnchor j) = 0 :=
    (M.gap j).trans ((integral_congr_ae hz).trans (by simp))
  change -(oddAnchor j * (fullResolvent (G.data i) (oddAnchor j) - factorTerm L.factor j)) =
    oddAnchor j * (factorTerm L.factor j - criticalResolvent (G.data i) (oddAnchor j))
  rw [sub_eq_zero.mp he, ← mul_neg, neg_sub]

theorem adapterFactorGap_excess (G : GlobalPLSIAdapter Z) (i : ι)
    (L : Factorization (G.data i))
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j))
    {s : ℂ} (hs : Z i s) (hne : s.re ≠ 1 / 2) {c : ℝ} (hc : c < 2) :
    ∀ᶠ j in atTop, c < adapterFactorGap G i L j := by
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hp := (divisorOfPLSI G i).pair_excess
    (R := fun j => fullResolvent (G.data i) (oddAnchor j))
    (A := fun j => criticalResolvent (G.data i) (oddAnchor j))
    oddAnchor_grows (fun j => (dec j).off_axis_integrable)
    (fun j => (dec j).hadamard) hs hne hd
  have ht : ∀ᶠ j in atTop,
      oddAnchor j * (fullResolvent (G.data i) (oddAnchor j) - factorTerm L.factor j) < d - c :=
    (L.approx dec).eventually (Iio_mem_nhds (sub_pos.mpr hcd))
  filter_upwards [hp, ht] with j hj he
  unfold adapterFactorGap
  linarith only [hj, he]

def OddReconstruction.factorGap (W : OddReconstruction Z) (i : ι)
    (L : Factorization (W.adapter.data i)) (j : ℕ) : ℝ :=
  oddAnchor j * (factorTerm L.factor j - criticalResolvent (W.adapter.data i) (oddAnchor j))

theorem OddReconstruction.factorGap_zero (W : OddReconstruction Z) (i : ι)
    (L : Factorization (W.adapter.data i)) (h : ∀ s, Z i s → s.re = (1 : ℝ) / 2) :
    Tendsto (W.factorGap i L) atTop (𝓝 0) :=
  adapterFactorGap_zero W.adapter i L (W.decomposition i) h

theorem OddReconstruction.factorGap_excess (W : OddReconstruction Z) (i : ι)
    (L : Factorization (W.adapter.data i)) {s : ℂ} (hs : Z i s)
    (hne : s.re ≠ 1 / 2) {c : ℝ} (hc : c < 2) :
    ∀ᶠ j in atTop, c < W.factorGap i L j :=
  adapterFactorGap_excess W.adapter i L (W.decomposition i) hs hne hc

#print axioms adapterFactorGap
#print axioms adapterFactorGap_zero
#print axioms adapterFactorGap_excess
#print axioms OddReconstruction.factorGap
#print axioms OddReconstruction.factorGap_zero
#print axioms OddReconstruction.factorGap_excess

end Secondgen.Admission.OddURH

end
