import MMSMPhysical.TotalAction.Realize.Spine.Physical
import Mathlib.Probability.Distributions.Gaussian.Basic

/-! Native readouts for BX30 and the one-dimensional Gaussian test in BX35. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory ProbabilityTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize
open Native CXCore

section Periodic
open ModifiedNSE
variable {d : ℕ}

/-- The native supremum is exhausted by any cofinal increasing family
of finite frequency sets. No alternative norm is introduced. -/
theorem periodic_exhaustion (u : Physical.Field d) (hf : Physical.charge u < ⊤)
    (b : ℕ → Finset (Mode d)) (hb : Monotone b) (hc : ∀ s : Finset (Mode d), ∃ n, s ⊆ b n) :
    Tendsto (fun n => spectralSquare ((b n).erase 0) (Physical.coeff u)) atTop
      (𝓝 (Physical.charge u).toReal) := by
  let f := fun s : Finset (Mode d) => spectralSquare (s.erase 0) (Physical.coeff u)
  have hm {s t : Finset (Mode d)} (h : s ⊆ t) : f s ≤ f t := by
    unfold f spectralSquare
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hne,hk'⟩ := Finset.mem_erase.mp hk
      exact Finset.mem_erase.mpr ⟨hne,h hk'⟩
    · intro k _ _
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg _)
  have hu : Tendsto (fun n => ENNReal.ofReal (f (b n))) atTop (𝓝 (Physical.charge u)) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      unfold Physical.charge at ha
      obtain ⟨s,hs⟩ := lt_iSup_iff.mp ha
      obtain ⟨n,hn⟩ := hc s
      filter_upwards [eventually_ge_atTop n] with m hnm
      exact hs.trans_le (ENNReal.ofReal_le_ofReal (hm (s := s) (t := b m) (fun _ hk => (hb hnm) (hn hk))))
    · intro a ha
      exact Eventually.of_forall fun n => (Physical.partial_charge_le u (b n)).trans_lt ha
  have ht := (ENNReal.tendsto_toReal hf.ne).comp hu
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact ENNReal.toReal_ofReal (spectralSquare_nonneg _ _)

end Periodic

variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

/-- Read the native angular L² transform using the finite slice supplied
by the selected whole-space front. -/
theorem whole_read (a : Data (i.1, .wholeSpace)) (t : ℝ) (ht : 0 ≤ t)
    (hl : ENNReal.ofReal t < duration (i.1, .wholeSpace) ν a) :
    let F := pw.nativeFlows (i.1, .wholeSpace) ν
    ∃ h : ModifiedNSE.Euclidean.FiniteSlice (F.velocity a t),
      chargeAt (i.1, .wholeSpace) ν a t =
        (ModifiedNSE.Euclidean.spectralCharge
          (ModifiedNSE.Euclidean.angularFourier (F.velocity a t) h)).toReal ∧
      mass (i.1, .wholeSpace) (F.velocity a t) < ⊤ := by
  let F := pw.nativeFlows (i.1, .wholeSpace) ν
  have he := (F.front a).1.toEvolution
  have h := he.finite_slices t ⟨ht,hl⟩
  obtain ⟨B,hB⟩ := he.energy_bound
  exact ⟨h,congrArg ENNReal.toReal (ModifiedNSE.Euclidean.fieldCharge_of_finite _ h),
    (hB t ⟨ht,hl⟩).trans_lt ENNReal.coe_lt_top⟩

theorem torus_read (a : Data (i.1, .torus)) (t : ℝ) (ht : 0 ≤ t)
    (hl : ENNReal.ofReal t < duration (i.1, .torus) ν a)
    (b : ℕ → Finset (ModifiedNSE.Mode i.1.val)) (hb : Monotone b) (hc : ∀ s : Finset (ModifiedNSE.Mode i.1.val), ∃ n, s ⊆ b n) :
    let F := pw.nativeFlows (i.1, .torus) ν
    Tendsto (fun n => ModifiedNSE.spectralSquare ((b n).erase 0)
      (ModifiedNSE.Physical.coeff (F.velocity a t))) atTop
      (𝓝 (chargeAt (i.1, .torus) ν a t)) :=
  periodic_exhaustion ((pw.nativeFlows (i.1, .torus) ν).velocity a t)
    (active_charge (i.1, .torus) ν a t ht hl).1 b hb hc

/-- A nonzero continuous linear probe of the selected Gaussian has a
null zero set. The test point must be constructed for the intended probe. -/
theorem probe_null (L : StrongDual ℝ (Data i)) (x : Data i) (hx : L x ≠ 0) :
    selectedLaw i {a | L a = 0} = 0 := by
  let G : FixedLaw (Data i) := WholeThree.coupledLaws i
  letI : G.μ.IsOpenPosMeasure := G.support
  have hm : Measurable L := L.continuous.measurable
  obtain ⟨v,hv⟩ : ∃ v : ℝ≥0, G.μ.map L = gaussianReal 0 v := by
    have hg := G.gaussian.map_eq_gaussianReal L
    rw [G.centered L] at hg
    exact ⟨_,hg⟩
  have hn : v ≠ 0 := by
    intro hz
    rw [hz, gaussianReal_zero_var] at hv
    have ho : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    apply (ho.preimage L.continuous).measure_ne_zero G.μ ⟨x,hx⟩
    rw [← Measure.map_apply hm ho.measurableSet, hv]
    simp
  change G.μ (L ⁻¹' ({0} : Set ℝ)) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton _), hv]
  exact gaussianReal_absolutelyContinuous 0 hn (measure_singleton (0 : ℝ))

end MMSMPhysical.TotalAction.Realize
end
