import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Permutation

/-!
# WX-03. A finite criterion for a full cyclotomic product

The test compares the actual primitive characters and checks the prime
divisors of each original modulus. Its arithmetic part has no strip
quantifier and needs no input about Frobenius distributions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH Filter Set DirichletCharacter
open scoped Classical Topology

namespace Lists

/-- If the primitive product is already correct, finite deletions cannot
cancel each other. Cancel first near 2, then continue the corrections. -/
theorem full {k : ℕ} (A : Fin k → Label)
    (h : Same A (fun i => Label.ofPrimitive (A i).core)) : ∀ i, (A i).Full := by
  let B := fun i => Label.ofPrimitive (A i).core
  let R := fun s => ∏ i, (A i).correction s
  have hr : DifferentiableOn ℂ R univ :=
    DifferentiableOn.fun_finsetProd fun i _ => (A i).correction_entire.differentiableOn
  have hone : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) univ := differentiableOn_const _
  have near : R =ᶠ[𝓝 (2 : ℂ)] (fun _ => (1 : ℂ)) := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    filter_upwards [ho.mem_nhds h2] with s hs
    change 1 < s.re at hs
    have hs' : s ≠ 1 := by intro he; rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs
    have hn : (∏ i, (B i).value s) ≠ 0 := by
      rw [((log_product B).right s hs).2]
      exact Complex.exp_ne_zero _
    have he := off_pole A B h hs'
    have hd : (∏ i, (A i).value s) = (∏ i, (B i).value s) * R s := by
      unfold R
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (A i).decompose hs'
    exact mul_left_cancel₀ hn (hd.symm.trans (he.trans (mul_one _).symm))
  have allR : Set.EqOn R (fun _ => (1 : ℂ)) univ :=
    (hr.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hone.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) near
  intro i
  apply (A i).full_of_no_zeros
  intro z hz
  have hzero : R z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
  exact one_ne_zero ((allR (mem_univ z)).symm.trans hzero)

end Lists

namespace Cyclotomic

variable (n : ℕ) [NeZero n]

abbrev Slots (n : ℕ) := Fin (Fintype.card (DirichletCharacter ℂ n))

def canonical (j : Slots n) : Label := Label.ofPrimitive (factor (listing n j))

theorem factor_injective :
    Function.Injective (fun χ : DirichletCharacter ℂ n => factor χ) := by
  let back (D : PrimitiveDirichletFactor) : DirichletCharacter ℂ n :=
    if hd : D.modulus ∣ n then changeLevel hd D.character else 1
  have hb (χ : DirichletCharacter ℂ n) : back (factor χ) = χ := by
    unfold back
    rw [dif_pos (show (factor χ).modulus ∣ n from χ.conductor_dvd_level)]
    exact χ.changeLevel_primitiveCharacter
  have hi : Function.LeftInverse back (fun χ : DirichletCharacter ℂ n => factor χ) := hb
  exact hi.injective

theorem canonical_injective : Function.Injective (fun j => (canonical n j).core) := by
  intro i j he
  simp only [canonical, Label.core_ofPrimitive] at he
  exact (listing n).injective (factor_injective n he)

theorem canonical_product (s : ℂ) :
    (∏ j, (canonical n j).value s) = total n s := (listed_product n s).symm

variable {k : ℕ} (A : Fin k → Label)

def Passes : Prop :=
  (∃ e : Slots n ≃ Fin k, ∀ j, (A (e j)).core = factor (listing n j)) ∧ ∀ i, (A i).Full

private theorem reindex (e : Slots n ≃ Fin k)
    (he : ∀ j, (A (e j)).core = factor (listing n j)) (s : ℂ) :
    (∏ i, (A i).core.value s) = total n s := by
  symm
  refine (listed_product n s).trans ?_
  exact Fintype.prod_equiv e (fun j => (factor (listing n j)).value s)
    (fun i => (A i).core.value s)
    (fun j => congrArg (fun D : PrimitiveDirichletFactor => D.value s) (he j).symm)

/-- Both directions apply at the original moduli, including modulus 1. -/
theorem product_iff :
    (∀ s, InCriticalStrip s → (∏ i, (A i).value s) = total n s) ↔ Passes n A := by
  constructor
  · intro h
    have hh : Lists.Same A (canonical n) :=
      fun s hs => (h s hs).trans (canonical_product n s).symm
    obtain ⟨e, he⟩ := Lists.permutation A (canonical n) hh (canonical_injective n)
    simp only [canonical, Label.core_ofPrimitive] at he
    exact ⟨⟨e, he⟩, Lists.full A fun s hs => (h s hs).trans (reindex n A e he s).symm⟩
  · rintro ⟨⟨e, he⟩, hf⟩ s hs
    refine Eq.trans ?_ (reindex n A e he s)
    exact Finset.prod_congr rfl fun i _ => (A i).value_of_full (hf i) (strip_avoids_pole hs)

/-- Detect distinct strip functions by their degrees. No value at 1
and no information identifying isomorphic fields is used. -/
theorem degree_eq (m : ℕ) [NeZero m]
    (h : ∀ s, InCriticalStrip s → total n s = total m s) : n.totient = m.totient := by
  have hh : Lists.Same (canonical n) (canonical m) := fun s hs =>
    (canonical_product n s).trans ((h s hs).trans (canonical_product m s).symm)
  have he := Lists.length_eq (canonical n) (canonical m) hh
  rw [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ n,
    ← card_eq_totient_of_hasEnoughRootsOfUnity ℂ m, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact he

end Cyclotomic

end Secondgen.Admission.OddURH.WX03

end
