import TheEndOfRH.GL2ScaledFailuresR12.Spine.Band

/-! Compact zero windows of a nonzero entire function. The right edge
comes from nonvanishing on Re s > 1, so it is safe to truncate at one. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

structure EntireTwist where
  value : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ value Set.univ
  right : ∀ z : ℂ, 1 < z.re → value z ≠ 0

namespace EntireTwist

theorem ext_value {f g : EntireTwist} (he : f.value = g.value) : f = g := by
  cases f with
  | mk u _ _ =>
    cases g with
    | mk v _ _ =>
      change u = v at he
      subst v
      rfl

def box (v : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (v - 2) (v + 2)))

theorem compact_box (v : ℝ) : IsCompact (box v) := by
  unfold box
  apply (isCompact_Icc.prod isCompact_Icc).image
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem mem_box {z : ℂ} {v : ℝ} (hl : 0 ≤ z.re) (hu : z.re ≤ 1)
    (ht : |z.im - v| ≤ 2) : z ∈ box v := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ht
  exact ⟨(z.re, z.im), ⟨⟨hl, hu⟩, ⟨show v - 2 ≤ z.im by linarith,
    show z.im ≤ v + 2 by linarith⟩⟩,
    Complex.re_add_im z⟩

theorem at_two (f : EntireTwist) : f.value 2 ≠ 0 :=
  f.right 2 (by norm_num)

/-- Discreteness from the identity theorem and compactness give finiteness.
No finiteness or nonaccumulation assumption on a list of zeros occurs. -/
theorem finite_box_zeros (f : EntireTwist) (v : ℝ) :
    (box v \ (f.value ⁻¹' ({0} : Set ℂ)ᶜ)).Finite := by
  have hc := f.analytic.preimage_zero_mem_codiscreteWithin f.at_two
    (Set.mem_univ _) isConnected_univ
  exact (compact_box v).finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono (Set.subset_univ (box v))) hc)

def support (f : EntireTwist) (v : ℝ) : Finset ℂ :=
  (f.finite_box_zeros v).toFinset

@[simp] theorem mem_support (f : EntireTwist) (v : ℝ) (z : ℂ) :
    z ∈ f.support v ↔ z ∈ box v ∧ f.value z = 0 := by
  simp [support]

theorem covers (f : EntireTwist) {β v : ℝ} (hβ : 0 ≤ β) (z : ℂ) :
    z ∈ (f.support v).filter (fun w => β ≤ w.re ∧ |w.im - v| ≤ 2) ↔
      f.value z = 0 ∧ β ≤ z.re ∧ |z.im - v| ≤ 2 := by
  rw [Finset.mem_filter, mem_support]
  constructor
  · exact fun hz => ⟨hz.1.2, hz.2⟩
  · rintro ⟨hz, hl, ht⟩
    have hu : z.re ≤ 1 := le_of_not_gt (fun h => f.right z h hz)
    exact ⟨⟨mem_box (hβ.trans hl) hu ht, hz⟩, hl, ht⟩

theorem order_finite (f : EntireTwist) (z : ℂ) : analyticOrderAt f.value z ≠ ⊤ := by
  have h : analyticOrderAt f.value 2 = 0 :=
    (f.analytic 2 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr f.at_two
  exact f.analytic.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) (Set.mem_univ z) (by rw [h]; simp)

theorem multiplicity_pos (f : EntireTwist) {z : ℂ} (hz : f.value z = 0) :
    1 ≤ analyticOrderNatAt f.value z := by
  have hne : analyticOrderAt f.value z ≠ 0 :=
    (f.analytic z (Set.mem_univ _)).analyticOrderAt_ne_zero.mpr hz
  have hn : analyticOrderNatAt f.value z ≠ 0 := by
    intro he
    exact (ENat.toNat_eq_zero.mp he).elim hne (f.order_finite z)
  exact Nat.pos_of_ne_zero hn

/-- Only indices with ramified square use the degree-15 function. -/
def unitTwist : EntireTwist where
  value := fun _ => 1
  analytic := analyticOnNhd_const
  right := fun _ _ => one_ne_zero

end EntireTwist
end R07GL2.Scaled.R12
end
