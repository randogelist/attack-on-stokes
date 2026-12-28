import RiemannWetzel.Spine.Definitions
import RiemannWetzel.Spine.Cardinal

/-!
# BX16. Attained cardinal bounds for the restricted families

The three inputs to the final theorem separate uniqueness, existence of a
one-parameter family, and the support criterion for uncountable PC families.
-/

noncomputable section
namespace RiemannWetzel
open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Agreement at the nonzero points 2⁻ⁿ forces agreement everywhere. -/
theorem entire_eq_of_half_samples {f g : Fn} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hs : ∀ n : ℕ, f (half ^ n) = g (half ^ n)) :
    f = g := by
  have hnorm : ‖half‖ < 1 := by
    rw [half, norm_div, norm_one, Complex.norm_two]
    norm_num
  have hn : half ≠ 0 := by norm_num [half]
  have ht : Tendsto (fun n : ℕ => half ^ n) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm, ?_⟩
    exact Eventually.of_forall fun n => pow_ne_zero n hn
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    intro hbad
    obtain ⟨n, hne⟩ := (ht.eventually hbad).exists
    exact hne (hs n)
  have af := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have ag := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  exact af.eq_of_frequently_eq ag hfreq

/-- No assumption of CH or of pointwise countability is needed here. -/
theorem entire_card_le_continuum {S : Set Fn}
    (he : ∀ f ∈ S, Differentiable ℂ f) :
    Cardinal.mk S ≤ Cardinal.continuum := by
  let samples : ↥S → ℕ → ℂ := fun f n => f.val (half ^ n)
  have hi : Function.Injective samples := by
    intro f g h
    apply Subtype.ext
    exact entire_eq_of_half_samples (he f.val f.property) (he g.val g.property)
      (fun n => congrFun h n)
  calc
    Cardinal.mk S ≤ Cardinal.mk (ℕ → ℂ) := Cardinal.mk_le_of_injective hi
    _ = Cardinal.continuum := by
      simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_complex,
        Cardinal.mk_eq_aleph0 ℕ, Cardinal.continuum_power_aleph0]

/-- Cardinalities actually realized by pointwise countable subfamilies. -/
def PCSizes (U : Set ℝ) : Set Cardinal.{0} :=
  {κ | ∃ S : Set Fn, (∀ f ∈ S, Confined U f) ∧ PC S ∧ Cardinal.mk S = κ}

theorem bx16_empty {U : Set ℝ} (huniq : J U = ∅ → ∃! f, Confined U f)
    (hJ : J U = ∅) : IsGreatest (PCSizes U) 1 := by
  obtain ⟨f, hf, hunique⟩ := huniq hJ
  have hs : ∀ g ∈ ({f} : Set Fn), Confined U g := by
    intro g hg
    rw [mem_singleton_iff.mp hg]
    exact hf
  have hpc : PC ({f} : Set Fn) := fun z => (countable_singleton f).image (fun g => g z)
  refine ⟨⟨{f}, hs, hpc, Cardinal.mk_singleton f⟩, ?_⟩
  rintro κ ⟨S, hS, _, rfl⟩
  apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
  intro g hg k hk
  exact (hunique g (hS g hg)).trans (hunique k (hS k hk)).symm

/-- Restricting an injective real family to natural parameters attains ℵ₀. -/
theorem bx16_countable {U : Set ℝ}
    (hmany : (J U).Nonempty → ∃ F : ℝ → Fn, Function.Injective F ∧ ∀ t, Confined U (F t))
    (hiff : RW U ↔ CH ∧ (J U).Infinite)
    (hJ : (J U).Nonempty) (hsmall : (J U).Finite ∨ ¬ CH) :
    IsGreatest (PCSizes U) Cardinal.aleph0 := by
  obtain ⟨F, hi, hF⟩ := hmany hJ
  let G : ℕ → Fn := fun n => F (n : ℝ)
  have hiG : Function.Injective G := by
    intro m n h
    have hmn : (m : ℝ) = (n : ℝ) := hi h
    exact_mod_cast hmn
  have hs : ∀ f ∈ range G, Confined U f := by
    rintro _ ⟨n, rfl⟩
    exact hF (n : ℝ)
  have hpc : PC (range G) := fun z => (countable_range G).image (fun f => f z)
  have hc : Cardinal.mk (range G) = Cardinal.aleph0 :=
    (Cardinal.mk_range_eq G hiG).trans (Cardinal.mk_eq_aleph0 ℕ)
  refine ⟨⟨range G, hs, hpc, hc⟩, ?_⟩
  rintro κ ⟨S, hS, pc, rfl⟩
  apply Cardinal.le_aleph0_iff_set_countable.mpr
  by_contra hu
  have hboth := hiff.mp ⟨S, hu, hS, pc⟩
  rcases hsmall with hfin | hnot
  · exact hboth.2 hfin
  · exact hnot hboth.1

theorem bx16_uncountable {U : Set ℝ} (hiff : RW U ↔ CH ∧ (J U).Infinite)
    (hc : CH) (hJ : (J U).Infinite) :
    IsGreatest (PCSizes U) (Cardinal.aleph 1) := by
  obtain ⟨S, hu, hS, pc⟩ := hiff.mpr ⟨hc, hJ⟩
  have hcont : Cardinal.continuum = Cardinal.aleph 1 := Cardinal.mk_real.symm.trans hc
  have upper (T : Set Fn) (hT : ∀ f ∈ T, Confined U f) :
      Cardinal.mk T ≤ Cardinal.aleph 1 := by
    rw [← hcont]
    exact entire_card_le_continuum (fun f hf => (hT f hf).1.entire)
  have lower : Cardinal.aleph 1 ≤ Cardinal.mk S := by
    apply Cardinal.aleph_one_le_iff.mpr
    exact lt_of_not_ge (fun h => hu (Cardinal.le_aleph0_iff_set_countable.mp h))
  refine ⟨⟨S, hS, pc, le_antisymm (upper S hS) lower⟩, ?_⟩
  rintro κ ⟨T, hT, _, rfl⟩
  exact upper T hT

/-- With one available height the unrestricted class already has size continuum. -/
theorem bx16_unrestricted {U : Set ℝ}
    (hmany : (J U).Nonempty → ∃ F : ℝ → Fn, Function.Injective F ∧ ∀ t, Confined U (F t))
    (hJ : (J U).Nonempty) :
    Cardinal.mk {f : Fn | Confined U f} = Cardinal.continuum := by
  obtain ⟨F, hi, hF⟩ := hmany hJ
  have hsub : range F ⊆ {f : Fn | Confined U f} := by
    rintro _ ⟨t, rfl⟩
    exact hF t
  have hlow := Cardinal.mk_le_mk_of_subset hsub
  rw [Cardinal.mk_range_eq F hi, Cardinal.mk_real] at hlow
  refine le_antisymm ?_ hlow
  exact entire_card_le_continuum (S := {f : Fn | Confined U f}) (fun _ hf => hf.1.entire)

/-- The four rows of the cardinality table, together with the unrestricted size. -/
theorem bx16 (U : Set ℝ) (huniq : J U = ∅ → ∃! f, Confined U f)
    (hmany : (J U).Nonempty → ∃ F : ℝ → Fn, Function.Injective F ∧ ∀ t, Confined U (F t))
    (hiff : RW U ↔ CH ∧ (J U).Infinite) :
    (J U = ∅ → IsGreatest (PCSizes U) 1) ∧
    ((J U).Nonempty → (J U).Finite → IsGreatest (PCSizes U) Cardinal.aleph0) ∧
    ((J U).Infinite → ¬ CH → IsGreatest (PCSizes U) Cardinal.aleph0) ∧
    (CH → (J U).Infinite → IsGreatest (PCSizes U) (Cardinal.aleph 1)) ∧
    ((J U).Nonempty → Cardinal.mk {f : Fn | Confined U f} = Cardinal.continuum) :=
  ⟨bx16_empty huniq,
    fun hJ hf => bx16_countable hmany hiff hJ (Or.inl hf),
    fun hJ hc => bx16_countable hmany hiff hJ.nonempty (Or.inr hc),
    bx16_uncountable hiff, bx16_unrestricted hmany⟩

end RiemannWetzel
end
