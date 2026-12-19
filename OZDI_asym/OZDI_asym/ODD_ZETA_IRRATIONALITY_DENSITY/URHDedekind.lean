import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHDirectSeries
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# An odd-value criterion for the literal fieldwise Dedekind endpoint

The continuation and zero law below spell out the two fields and the two
conclusions of The_end_of_rh/DedekindRH/Statement.lean in this package.
No assertion is made about the series outside its half-plane of convergence.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter NumberField
open scoped Topology

def Continues (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F ({1}ᶜ : Set ℂ) ∧
    ∀ z : ℂ, 1 < z.re → F z = NumberField.dedekindZeta K z

def FieldLine (K : Type) [Field K] [NumberField K] : Prop :=
  (∃ F, Continues K F) ∧ ∀ F, Continues K F → ∀ s : ℂ,
    0 < s.re → s.re < 1 → F s = 0 → s.re = (1:ℝ)/2

theorem Continues.unique {K : Type} [Field K] [NumberField K] {F G : ℂ → ℂ}
    (hf : Continues K F) (hg : Continues K G) :
    Set.EqOn F G ({1}ᶜ : Set ℂ) := by
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine (hf.1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hg.1.analyticOnNhd isOpen_compl_singleton) hc h2 ?_
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hm : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  filter_upwards [ho.mem_nhds hm] with z hz
  exact (hf.2 z hz).trans (hg.2 z hz).symm

theorem DirichletPart.strip {D : ℂ → ℂ} (hd : DirichletPart D)
    {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) (hz : D s = 0) : s.re = (1:ℝ)/2 := by
  induction hd with
  | unit => exact (one_ne_zero hz).elim
  | atom χ => exact _root_.LFunction_eq_zero_re _ χ s hl hu hz
  | mul _ _ ha hb => exact (mul_eq_zero.mp hz).elim ha hb
  | inv _ ha => exact ha (inv_eq_zero.mp hz)

/-- For quotients the regularity of the chosen continuation must be checked
separately. For products it follows from the individual factors. -/
theorem field_line_of_sparse {K : Type} [Field K] [NumberField K] {D : ℂ → ℂ}
    (hd : DirichletPart D) (ha : DifferentiableOn ℂ D ({1}ᶜ : Set ℂ))
    (he : ∃ᶠ j : ℕ in atTop, NumberField.dedekindZeta K (3+2*(j:ℂ)) = D (3+2*(j:ℂ))) :
    FieldLine K := by
  have hc : Continues K D := by
    refine ⟨ha, fun z hz => ?_⟩
    unfold NumberField.dedekindZeta at he ⊢
    exact (direct_series_of_sparse hd he hz).LSeries_eq.symm
  refine ⟨⟨D,hc⟩, ?_⟩
  intro F hf s hl hu hz
  have hn : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hu; exact lt_irrefl _ hu
  exact hd.strip hl hu ((hc.unique hf hn).trans hz)

inductive CharacterProduct : (ℂ → ℂ) → Prop where
  | unit : CharacterProduct (fun _ => 1)
  | atom {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : CharacterProduct χ.LFunction
  | mul {A B : ℂ → ℂ} : CharacterProduct A → CharacterProduct B →
      CharacterProduct (fun s => A s * B s)

theorem CharacterProduct.data {D : ℂ → ℂ} (hd : CharacterProduct D) :
    DirichletPart D ∧ DifferentiableOn ℂ D ({1}ᶜ : Set ℂ) := by
  induction hd with
  | unit => exact ⟨.unit, differentiableOn_const _⟩
  | atom χ =>
    exact ⟨.atom χ, fun s hs => (χ.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt⟩
  | mul _ _ ha hb => exact ⟨.mul ha.1 hb.1, ha.2.mul hb.2⟩

theorem field_line_of_sparse_product {K : Type} [Field K] [NumberField K] {D : ℂ → ℂ}
    (hd : CharacterProduct D)
    (he : ∃ᶠ j : ℕ in atTop, NumberField.dedekindZeta K (3+2*(j:ℂ)) = D (3+2*(j:ℂ))) :
    FieldLine K :=
  field_line_of_sparse hd.data.1 hd.data.2 he

#print axioms Continues.unique
#print axioms DirichletPart.strip
#print axioms field_line_of_sparse
#print axioms field_line_of_sparse_product

end Secondgen.Admission.OddURH

end
