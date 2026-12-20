import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03LocalTests
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockFinite

/-!
# WX-03. Comparing two searches on Dirichlet blocks

The split-prime input holds at a multiple of the original moduli,
including for blocks that later fail the deletion test. A common
level gives exactly the lengths of the disjoint subgroup search.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.BlockModel

open TheEndOfRH ArithmeticFunction Descent
open scoped Classical

attribute [local instance] Cyclotomic.cyclotomicOverQ

variable {H : StripLFamily} (M : BlockModel H)

def euler : EulerModel H where
  row L := {
    value := fun s => ∏ i, (M.labels L i).value s
    regular := DifferentiableOn.fun_finsetProd fun i _ => (M.labels L i).regular
    coeff := ∑ i, (M.labels L i).coeff
    support := by
      intro m hm
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        simp [Label.coeff, vonMangoldt_eq_zero_iff.mpr hm]
    expansion := Lists.log_product (M.labels L) }
  identify := M.identify
  width := M.width
  positive := M.pos

variable {n : ℕ} [NeZero n]

theorem constant_cyclotomic (L : H.Object) (hn : ∀ i, (M.labels L i).q ∣ n) :
    M.euler.ConstantAt (CyclotomicField n ℚ) L := by
  let _ : IsGalois ℚ (CyclotomicField n ℚ) := IsCyclotomicExtension.isGalois {n} ℚ _
  refine ⟨(Finset.range (n + 1)).subtype Nat.Prime, fun p hp hs => ?_⟩
  have hd : ¬ p.val ∣ n := fun h =>
    hp (Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (NeZero.pos n) h))))
  have hf := ((split_galois (CyclotomicField n ℚ) p).mp hs).1
  rw [Pole.degree, IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd
    (m := n) p.val (CyclotomicField n ℚ) hd] at hf
  have h1 : (p.val : ZMod n) = 1 := orderOf_eq_one_iff.mp hf
  have hu (i : Fin (M.width L)) : (M.labels L i).coeff p.val = 1 := by
    have he := congrArg (ZMod.castHom (hn i) (ZMod (M.labels L i).q)) h1
    rw [map_natCast, map_one] at he
    rw [Label.coeff_prime _ p.property, he, map_one]
  change (∑ i, (M.labels L i).coeff) p.val = (M.width L : ℂ)
  simp [Finset.sum_apply, hu]

theorem local_model : M.euler.Local := by
  intro L
  let q := Descent.level (M.labels L)
  let _ : NeZero q := Descent.level_neZero (M.labels L)
  let B : GaloisBase := ⟨CyclotomicField q ℚ, inferInstance, inferInstance,
    IsCyclotomicExtension.isGalois {q} ℚ (CyclotomicField q ℚ)⟩
  exact ⟨B, M.constant_cyclotomic L (divides_level (M.labels L))⟩

theorem over_cyclotomic (hn : M.Fits n) : M.euler.Over (CyclotomicField n ℚ) :=
  fun L => M.constant_cyclotomic L (hn L)

theorem compare (hn : M.Fits n) (hf : M.euler.FiniteRows) {S : Finset ℕ}
    (hs : M.euler.Sufficient (CyclotomicField n ℚ) S) (L : H.Object) :
    M.euler.preview hf (CyclotomicField n ℚ) S L = M.spectrum hn L := by
  let _ : IsGalois ℚ (CyclotomicField n ℚ) := IsCyclotomicExtension.isGalois {n} ℚ _
  ext k
  rw [M.euler.mem_exact (M.over_cyclotomic hn) hf hs L, M.mem_spectrum hn L]

theorem compare_prefix (hn : M.Fits n) (hf : M.euler.FiniteRows) :
    ∃ b : ℕ, ∀ t ≥ b, ∀ L,
      M.euler.preview hf (CyclotomicField n ℚ) (EulerModel.through t) L = M.spectrum hn L := by
  let _ : IsGalois ℚ (CyclotomicField n ℚ) := IsCyclotomicExtension.isGalois {n} ℚ _
  obtain ⟨b, hb⟩ := M.euler.stabilizes (M.over_cyclotomic hn) hf
  refine ⟨b, fun t ht L => ?_⟩
  ext k
  rw [hb t ht L k, M.mem_spectrum hn L]

end Secondgen.Admission.OddURH.WX03.BlockModel

end
