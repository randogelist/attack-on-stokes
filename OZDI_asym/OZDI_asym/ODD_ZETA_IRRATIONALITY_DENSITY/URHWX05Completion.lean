import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Reflection
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Trace

/-!
# WX-05. A matched completion and the finite disks

J is in the original s-coordinate. Poles and boundary orders must have
been corrected before supplying J. The centered divisor uses the very
same measure as the weaker construction by reflected abscissae.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter MeasureTheory TheEndOfRH
open scoped Topology ENNReal ComplexConjugate

def shift (z : ℂ) : ℂ := ⟨z.re + 1/2, z.im⟩

def centeredPoint (s : ℂ) : ℂ := ⟨s.re - 1/2, s.im⟩

theorem shift_centeredPoint (s : ℂ) : shift (centeredPoint s) = s :=
  Complex.ext (sub_add_cancel _ _) rfl

theorem centeredPoint_shift (z : ℂ) : centeredPoint (shift z) = z :=
  Complex.ext (add_sub_cancel_right _ _) rfl

theorem shift_reflected (z : ℂ) :
    shift (Complex.mk (-z.re) z.im) = mirror (shift z) := by
  apply Complex.ext
  · rw [mirror_re]
    change -z.re + 1/2 = 1 - (z.re + 1/2)
    ring
  · exact (mirror_im (shift z)).symm

structure Completion (H : StripLFamily) (m : H.Object) where
  J : ℂ → ℂ
  entire : AnalyticOnNhd ℂ J Set.univ
  identify : StripMatch H m J
  inside : ∀ s, J s = 0 → InCriticalStrip s
  ω : ℂ
  nonzero : ω ≠ 0
  equation : ∀ s ∈ strip, J s = ω * conj (J (mirror s))

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

theorem zero_iff (s : ℂ) : C.J s = 0 ↔ H.marked.nontrivialZero m s := by
  constructor
  · intro h
    have hs := C.inside s h
    exact ⟨hs, (C.identify.zero_iff hs).mp h⟩
  · intro h
    exact (C.identify.zero_iff h.1).mpr h.2

theorem mirror_zero {s : ℂ} (h : C.J s = 0) : C.J (mirror s) = 0 := by
  have he := (mul_eq_zero.mp ((C.equation s (C.inside s h)).symm.trans h)).resolve_left C.nonzero
  simpa using congrArg (fun z : ℂ => conj z) he

include C in
theorem reflection : ReflectLeft (H.marked.nontrivialZero m) :=
  C.identify.reflect (fun _ _ h => C.mirror_zero h)

theorem order_pos (s : ℂ) : C.J s = 0 ↔ 0 < analyticOrderNatAt C.J s := by
  constructor
  · intro h
    let t : Mark H m := ⟨s, (C.zero_iff s).mp h⟩
    change 0 < analyticOrderNatAt C.J t.val
    rw [C.identify.order t]
    exact multiplicity_pos H m t
  · exact fun h => apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'

theorem ae_zero : ∀ᵐ p ∂divisor H m, C.J (shift (Complex.mk p.1 p.2)) = 0 := by
  filter_upwards [supported_points H m] with p hp
  obtain ⟨s, rfl⟩ := hp
  change C.J (shift (centeredPoint s.val)) = 0
  rw [shift_centeredPoint]
  exact (C.zero_iff _).mpr s.property

theorem atom_order (z : ℂ) :
    divisor H m {(z.re, z.im)} = (analyticOrderNatAt C.J (shift z) : ℝ≥0∞) := by
  by_cases h : C.J (shift z) = 0
  · let t : Mark H m := ⟨shift z, (C.zero_iff _).mp h⟩
    have hp : point t.val = (z.re, z.im) := Prod.ext (add_sub_cancel_right _ _) rfl
    change _ = (analyticOrderNatAt C.J t.val : ℝ≥0∞)
    rw [C.identify.order t, ← hp, singleton_mass]
  · have hn : analyticOrderNatAt C.J (shift z) = 0 :=
      Nat.eq_zero_of_not_pos (fun hp => h ((C.order_pos _).mpr hp))
    rw [hn, Nat.cast_zero]
    apply measure_mono_null _ (ae_iff.mp C.ae_zero)
    exact Set.singleton_subset_iff.mpr h

def centered : CenteredDivisor (H.marked.nontrivialZero m) where
  F := fun z => C.J (shift z)
  divisor := divisor H m
  multiplicity := fun z => analyticOrderNatAt C.J (shift z)
  atom_multiplicity := C.atom_order
  multiplicity_exact := fun z => C.order_pos (shift z)
  offzero_null := ae_iff.mp C.ae_zero
  reflected_zero := by
    intro z h
    change C.J (shift (Complex.mk (-z.re) z.im)) = 0
    rw [shift_reflected]
    exact C.mirror_zero h
  zero_readout := by
    intro s hs
    change C.J (shift (centeredPoint s)) = 0
    rw [shift_centeredPoint]
    exact (C.zero_iff _).mpr hs
  no_extra_zeros := fun z h => ⟨shift z, (C.zero_iff _).mp h, (centeredPoint_shift z).symm⟩

def full (j : ℕ) : ℝ :=
  (deriv C.J (shift (oddAnchor j : ℂ)) / C.J (shift (oddAnchor j : ℂ))).re

theorem anchor_ne_zero (j : ℕ) : C.J (shift (oddAnchor j : ℂ)) ≠ 0 := by
  intro h
  have ht := (C.inside _ h).2
  change oddAnchor j + 1/2 < 1 at ht
  unfold oddAnchor at ht
  linarith [Nat.cast_nonneg (α := ℝ) j]

include C in
theorem disk_finite (R : ℝ) :
    {s : Mark H m | dist s.val ((1 : ℂ)/2) ≤ R}.Finite := by
  let K := Metric.closedBall ((1 : ℂ)/2) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hn : C.J ⁻¹' {0}ᶜ ∈ codiscreteWithin K :=
    codiscreteWithin_mono (Set.subset_univ K)
      (C.entire.preimage_zero_mem_codiscreteWithin (C.anchor_ne_zero 0)
        (Set.mem_univ _) isConnected_univ)
  have hf := hK.finite_sdiff_of_mem_codiscreteWithin hn
  apply (hf.preimage (f := fun s : Mark H m => s.val) Subtype.val_injective.injOn).subset
  intro s hs
  exact ⟨hs, fun h => h ((C.zero_iff _).mpr s.property)⟩

def disk (R : ℝ) : Finset (Mark H m) := (C.disk_finite R).toFinset

/-- Only one sequence of admissible radii per anchor is required. -/
def DiskLimit : Prop :=
  ∀ j, ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
    Tendsto (fun n => ∑ s ∈ C.disk (R n), fullTerm H m j s) atTop (𝓝 (C.full j))

theorem exhausts (hd : C.DiskLimit) (j : ℕ) : Exhausts (fullTerm H m j) (C.full j) := by
  intro S ε he
  obtain ⟨R, hr, hlim⟩ := hd j
  have hS : ∀ᶠ n in atTop, ∀ s ∈ S, dist s.val ((1 : ℂ)/2) ≤ R n :=
    (eventually_all_finset S).mpr fun s _ => hr.eventually (eventually_ge_atTop _)
  obtain ⟨n, hn, hh⟩ := (hS.and (Metric.tendsto_nhds.mp hlim ε he)).exists
  refine ⟨C.disk (R n), fun s hs => (C.disk_finite _).mem_toFinset.mpr (hn s hs), ?_⟩
  simpa only [Real.dist_eq] using hh

end Completion

end Secondgen.Admission.OddURH.WX05

end
