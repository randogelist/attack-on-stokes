import Spine.PCDPhysical.RadiusBudget
import Spine.PCDPhysical.ConditionalAdmission
import BTierLeanTreeMirror.MMSM.PrefixTightness

/-! Actual generic T3/MMSM receiver specialization to the Bernoulli lattice
budget. The physical Gaussian NSE law is not identified with the Bernoulli law. -/
namespace IsingMatching.PC31Physical
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- This is literally the cached generic T3/MMSM predicate, specialized to
the PC31 fixed law and constructive finite cluster-radius count. -/
abbrev PC31PrefixTightness (p : Set.Icc (0 : ℝ) 1) : Prop :=
  BTierLeanTreeMirror.MMSM.PrefixTightness (bondLaw p) pc31PrefixBudget

/-- The actual donor theorem consumes the concrete below-budget and escape
proofs; no measurability or physical cross-law assumption is introduced. -/
theorem PC31_NSET3_PREFIX_NULL (p : Set.Icc (0 : ℝ) 1)
    (h : PC31PrefixTightness p) : bondLaw p infiniteOrigin = 0 := by
  rw [← PC31_RADIUS_BUDGET_TOP]
  apply BTierLeanTreeMirror.MMSM.infiniteBudget_null_of_prefixTightness
    (bondLaw p) pc31RadiusBudget pc31PrefixBudget
  · intro n ω
    exact le_iSup (fun j => pc31PrefixBudget j ω) n
  · exact PC31_RADIUS_ESCAPE
  · exact h

theorem PC31_PREFIX_TAIL_MASS (H : PC31PhysicalTransport)
    (p : Set.Icc (0 : ℝ) 1) (n M : ℕ) (hn : M < n) :
    BTierLeanTreeMirror.MMSM.cutoffTailMass (bondLaw p) pc31PrefixBudget M n =
      bondW (M+1) (p : ℝ) := by
  unfold BTierLeanTreeMirror.MMSM.cutoffTailMass
  rw [PC31_PREFIX_TAIL_EVENT n M hn]
  exact PCD_BOUNDARY_CYLINDER_SUM (M+1) p
    (PCD_LOCAL_RESTRICTION_MEASURABLE (M+1))
    (H.restriction_law (M+1) p) (H.event_transport (M+1))

theorem PC31_PREFIX_TIGHTNESS_IFF_NO_INFINITE (H : PC31PhysicalTransport)
    (p : Set.Icc (0 : ℝ) 1) :
    PC31PrefixTightness p ↔ bondLaw p infiniteOrigin = 0 := by
  constructor
  · exact PC31_NSET3_PREFIX_NULL p
  · intro h
    have hp : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := p.property
    have hparam : parameter (p : ℝ) = p := Subtype.ext (parameter_eq (p : ℝ) hp)
    have htheta : physicalTheta (p : ℝ) = 0 := by
      simp [physicalTheta, Measure.real, hparam, h]
    have hi : pcdBoxInf pcdBondBoxes (p : ℝ) = 0 :=
      (PC31_CONDITIONAL_THETA H (p : ℝ) hp).symm.trans htheta
    intro ε hε
    have hex : ∃ M : ℕ, bondW (M+1) (p : ℝ) < ε := by
      by_contra! hn
      have hle : ε ≤ ⨅ n : ℕ, bondW (n+1) (p : ℝ) := le_ciInf hn
      change ε ≤ pcdBoxInf pcdBondBoxes (p : ℝ) at hle
      rw [hi] at hle
      exact (not_le_of_gt hε) hle
    obtain ⟨M,hM⟩ := hex
    refine ⟨M, ?_⟩
    apply Filter.Eventually.frequently
    filter_upwards [eventually_gt_atTop M] with n hn
    rw [PC31_PREFIX_TAIL_MASS H p n M hn]
    exact hM

noncomputable def pc31PrefixCritical : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ ¬ PC31PrefixTightness (parameter p)}

theorem PC31_PREFIX_CRITICAL_EQ (H : PC31PhysicalTransport) :
    pc31PrefixCritical = physicalPC31 := by
  unfold pc31PrefixCritical physicalPC31 IsingCriticality.pcInf
  congr 1
  apply Set.ext
  intro p
  change (p ∈ Set.Icc 0 1 ∧ ¬ PC31PrefixTightness (parameter p)) ↔
    (p ∈ Set.Icc 0 1 ∧ 0 < physicalTheta p)
  rw [PC31_PREFIX_TIGHTNESS_IFF_NO_INFINITE H]
  have hz : (bondLaw (parameter p)) infiniteOrigin = 0 ↔ physicalTheta p = 0 := by
    unfold physicalTheta
    exact (measureReal_eq_zero_iff).symm
  rw [hz]
  have hnonneg : 0 ≤ physicalTheta p := measureReal_nonneg
  constructor
  · rintro ⟨hp,hn⟩
    exact ⟨hp, lt_of_le_of_ne hnonneg (Ne.symm hn)⟩
  · rintro ⟨hp,ht⟩
    exact ⟨hp, ne_of_gt ht⟩

theorem PC31_NSET3_ORDERED_ATTACHMENT (H : PC31PhysicalTransport) :
    pcdOrderedValue pcdBondBoxes = pc31PrefixCritical :=
  (PC31_CONDITIONAL_FORMAL_CLOSURE H).trans (PC31_PREFIX_CRITICAL_EQ H).symm

end IsingMatching.PC31Physical
