import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockProduct
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# WX-03. Level independence and finite selected families

For an individual object discard the search result if the object's
own presentation fails. The remaining lengths are intrinsic. A finite
carrier gives a common level and a finite enumeration of the catalogue.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.BlockModel

open TheEndOfRH
open scoped Classical

variable {H : StripLFamily} (M : BlockModel H) {n : ℕ} [NeZero n] (hn : M.Fits n)

def spectrum (L : H.Object) : Finset ℕ :=
  if M.Good hn L then M.lengths hn L else ∅

theorem mem_spectrum (L : H.Object) {k : ℕ} :
    k ∈ M.spectrum hn L ↔ AtLength H L k := by
  rw [M.length_test hn L, spectrum]
  by_cases hg : M.Good hn L <;> simp [hg]

theorem spectrum_eq (N : BlockModel H) {m : ℕ} [NeZero m] (hm : N.Fits m) (L : H.Object) :
    M.spectrum hn L = N.spectrum hm L := by
  ext k
  rw [M.mem_spectrum hn, N.mem_spectrum hm]

theorem spectrum_iff : (∀ L, (M.spectrum hn L).Nonempty) ↔ M.Supply := by
  rw [M.supply_iff]
  exact forall_congr' fun L => exists_congr fun _ => M.mem_spectrum hn L

section Finite

variable [Fintype H.Object]

def level := Finset.univ.lcm fun L => Finset.univ.lcm fun j => (M.labels L j).q

instance level_neZero : NeZero M.level := by
  refine ⟨?_⟩
  unfold level
  exact Finset.lcm_ne_zero_iff.mpr fun L _ =>
    Finset.lcm_ne_zero_iff.mpr fun j _ => (M.labels L j).nz.out

theorem level_dvd_iff (m : ℕ) : M.level ∣ m ↔ M.Fits m := by
  simp [level, Fits, Finset.lcm_dvd_iff]

theorem fits_level : M.Fits M.level := (M.level_dvd_iff _).mp (dvd_refl _)

theorem catalogue_eq : M.catalogue hn =
    (Finset.univ.filter (M.Good hn)).image (M.support hn) := by
  ext B
  rw [M.mem_catalogue hn]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem finite_iff :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔
      ∀ L, (M.spectrum M.fits_level L).Nonempty :=
  M.literal_iff.trans (M.spectrum_iff M.fits_level).symm

end Finite

end Secondgen.Admission.OddURH.WX03.BlockModel

end
