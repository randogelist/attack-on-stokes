import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockProduct

/-!
# WX-03. Two selected objects, four primitive factors

Divide the characters modulo five into two pairs, in any order.
The row without the identity cannot stand alone. The two rows give
a literal product, and no single-label model can describe this family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Pairs

open TheEndOfRH DirichletCharacter
open scoped Classical

abbrev G := DirichletCharacter ℂ 5

theorem enumeration : Nonempty (Fin 2 × Fin 2 ≃ G) := by
  have hc : Nat.card G = 4 := by
    rw [card_eq_totient_of_hasEnoughRootsOfUnity ℂ 5, Nat.totient_prime (by decide : Nat.Prime 5)]
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

variable (e : Fin 2 × Fin 2 ≃ G)

def row (i : Fin 2) (s : ℂ) : ℂ := ∏ j : Fin 2, (Cyclotomic.factor (e (i, j))).value s

theorem pair_product (s : ℂ) : (∏ i, row e i s) = Cyclotomic.total 5 s := by
  unfold row
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv e (fun x => (Cyclotomic.factor (e x)).value s)
    (fun χ => (Cyclotomic.factor χ).value s) fun _ => rfl

def family : StripLFamily where
  Object := Fin 2
  value := row e
  holomorphic i := (DifferentiableOn.fun_finsetProd fun j _ =>
    Cyclotomic.regular (Cyclotomic.factor (e (i, j)))).mono fun _ hs => strip_avoids_pole hs
  nonzero i := by
    obtain ⟨s, hs, hn⟩ := continuation_nonzero_on_strip (Cyclotomic.continuation 5)
    refine ⟨s, hs, fun hz => hn ?_⟩
    change Cyclotomic.total 5 s = 0
    rw [← pair_product e]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

def model : BlockModel (family e) where
  width _ := 2
  pos _ := by decide
  labels i j := Label.ofPrimitive (Cyclotomic.factor (e (i, j)))
  identify _ := match_of_strip fun _ _ => rfl

theorem fits : (model e).Fits 5 := fun i j => (e (i, j)).conductor_dvd_level

theorem two (i : Fin 2) : AtLength (family e) i 2 :=
  ⟨(Cyclotomic.continuation 5).toLiteralValue, fun j => j, ⟨i, rfl⟩,
    fun s _ => (pair_product e s).symm⟩

theorem complete : (model e).Complete (fits e) :=
  ((model e).complete_iff (fits e)).mpr ((model e).supply_iff.mpr fun i => ⟨2, two e i⟩)

theorem no_single_model : ¬ Nonempty (DirichletModel (family e)) := by
  intro h
  have he : (2 : ℕ) = 1 := (model e).single_iff.mp h (0 : Fin 2)
  exact (by decide : (2 : ℕ) ≠ 1) he

private theorem no_one (i : Fin 2) (hi : ∀ j, e (i, j) ≠ 1) :
    ¬ AtLength (family e) i 1 := by
  rintro ⟨d, f, ⟨t, ht⟩, h⟩
  let A : Fin 2 → Label := (model e).labels i
  have hm : Descent.Matches A d.val := by
    intro s hs
    have he := h s hs
    rw [Fin.prod_univ_one, ← Subsingleton.elim t (0 : Fin 1), ht] at he
    exact he.symm
  have hd : ∀ j, (A j).q ∣ 5 := fun j => (e (i, j)).conductor_dvd_level
  have hl (j : Fin 2) : Descent.lifted A hd j = e (i, j) := by
    change changeLevel (e (i, j)).conductor_dvd_level (e (i, j)).primitiveCharacter = _
    exact (e (i, j)).changeLevel_primitiveCharacter
  obtain ⟨_, _, _, hq⟩ := (Descent.table_iff A hd).mp ⟨d, hm⟩
  obtain ⟨j, hj⟩ := hq 0 0
  rw [mul_inv_cancel, hl] at hj
  exact hi j hj

theorem spectrum (i : Fin 2) (hi : ∀ j, e (i, j) ≠ 1) :
    (model e).lengths (fits e) i = {2} := by
  obtain ⟨hg, htwo⟩ := ((model e).length_test (fits e) i).mp (two e i)
  ext k
  rw [Finset.mem_singleton]
  constructor
  · intro hk
    have ha := ((model e).length_test (fits e) i).mpr ⟨hg, hk⟩
    obtain ⟨f, ⟨j, _⟩, hp⟩ := ((model e).length_iff i).mp ha
    have hu := (model e).size_bound (fits e) f hp
    change (∑ _ : Fin k, (2 : ℕ)) ≤ Nat.totient 5 at hu
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.totient_prime (by decide : Nat.Prime 5)] at hu
    have hpos := j.isLt
    have hn : k ≠ 1 := by
      intro he
      rw [he] at ha
      exact no_one e i hi ha
    omega
  · rintro rfl
    exact htwo

theorem example_at_five :
    ∃ (H : StripLFamily) (M : BlockModel H) (h : M.Fits 5),
      M.Complete h ∧ ¬ Nonempty (DirichletModel H) ∧ ∃ L, M.lengths h L = {2} := by
  obtain ⟨u⟩ := enumeration
  let i : Fin 2 := if (u.symm 1).1 = 0 then 1 else 0
  have hi : i ≠ (u.symm 1).1 := by
    unfold i
    split
    · rename_i he
      rw [he]
      exact one_ne_zero
    · exact Ne.symm ‹(u.symm 1).1 ≠ 0›
  refine ⟨family u, model u, fits u, complete u, no_single_model u, i, spectrum u i ?_⟩
  intro j hj
  have he : (i, j) = u.symm 1 := u.injective (hj.trans (u.apply_symm_apply 1).symm)
  exact hi (congrArg Prod.fst he)

end Secondgen.Admission.OddURH.WX03.Pairs

end
