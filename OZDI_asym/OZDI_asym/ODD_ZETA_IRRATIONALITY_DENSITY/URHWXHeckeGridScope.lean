import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGrid
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHecke
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.EquivFin

/-!
# How far can one move the finite choice in BX-15?

A list fixed across all boxes is equivalent to coverage by that very
list. A single gamma lift has this property. An abstract strip family
can satisfy the box tests even when no such finite list exists.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH WX02.Grid
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Classical

def FixedList (H : StripLFamily) (L : H.Object) (T : StripLFamily) (A : Finset T.Object) : Prop :=
  ∀ k : ℕ, ∀ hk : 3 ≤ k, ∃ᶠ n : ℕ in atTop,
    ∀ z ∈ (boxMesh k hk).nodes n, Test (H.value L) T A n z

private def withinList (T : StripLFamily) (A : Finset T.Object) : StripLFamily where
  Object := ↥A
  value := fun g => T.value g.val
  holomorphic := fun g => T.holomorphic g.val
  nonzero := fun g => T.nonzero g.val

theorem fixed_list_iff (H : StripLFamily) (L : H.Object) (T : StripLFamily) (A : Finset T.Object) :
    FixedList H L T A ↔
      ∀ s, InCriticalStrip s → H.value L s = 0 → ∃ g ∈ A, T.value g s = 0 := by
  constructor
  · intro h s hs hz
    obtain ⟨k, hk, hsk⟩ := mem_box hs
    have hf : Frequent (H.value L) (withinList T A) (boxMesh k hk) := by
      refine ⟨(Finset.univ : Finset ↥A), (h k hk).mono ?_⟩
      intro n hn z hzn ht
      obtain ⟨g, hg, he⟩ := hn z hzn ht
      exact ⟨⟨g, hg⟩, Finset.mem_univ (⟨g, hg⟩ : ↥A), he⟩
    have hd := (H.holomorphic L).differentiableAt (strip_open.mem_nhds hs)
    obtain ⟨g, hg⟩ := hf.witness (box_subset hk) hsk hd hz
    change ↥A at g
    exact ⟨g.val, g.property, hg⟩
  · intro h k hk
    have hu : UniformOn (H.value L) (withinList T A) (box k) := by
      refine uniform_of_cover (compact_box k) (box_subset hk)
        ((H.holomorphic L).analyticOnNhd strip_open) (H.nonzero L) ?_
      intro s hs hz
      obtain ⟨g, hg, he⟩ := h s (box_subset hk hs) hz
      exact ⟨⟨g, hg⟩, he⟩
    obtain ⟨_, he⟩ := hu.eventual (boxMesh k hk)
    refine he.frequently.mono ?_
    intro n hn z hz ht
    obtain ⟨g, _, hg⟩ := hn z hz ht
    change ↥A at g
    exact ⟨g.val, g.property, hg⟩

theorem GammaLift.singleton_test {H : StripLFamily} {L : H.Object} {F : LanglandsFamily}
    (G : GlobalPLSIAdapter F.nontrivialZero) {g : F.Datum}
    (M : GammaLift (H.value L) (G.data g)) :
    FixedList H L (GrandValues.ofAdapter (F := F) G).family {g} := by
  apply (fixed_list_iff _ _ _ _).mpr
  intro s hs hz
  obtain ⟨u, hu⟩ := M.match_strip (G.analytic g).entire s hs
  rw [hz, mul_zero] at hu
  exact ⟨g, Finset.mem_singleton_self _, hu⟩

namespace GridScope

/-- The source has simple zeros at 1/2 + 2πij for all integers j. -/
def source : StripLFamily where
  Object := Unit
  value := fun _ s => Complex.exp (s - 1/2) - 1
  holomorphic := fun _ =>
    (differentiableOn_id.sub (differentiableOn_const _)).cexp.sub (differentiableOn_const _)
  nonzero := by
    intro _
    refine ⟨(Real.pi : ℂ) * Complex.I + 1/2, ?_, ?_⟩
    · norm_num [InCriticalStrip, Complex.mul_I_re]
    · rw [add_sub_cancel_right, Complex.exp_pi_mul_I]
      norm_num

def offset (j : ℤ) : ℂ := j * (2 * Real.pi * Complex.I)

def lattice : LanglandsFamily where
  Datum := ℤ
  nontrivialZero := fun j s => s - 1/2 = offset j
  primeStatistic := fun _ _ _ => 0
  zeroStatistic := fun _ _ => 0

def targets : GrandValues lattice where
  W := fun j z => z - offset j
  entire := fun _ => differentiable_id.sub_const _
  nonzero := fun j => ⟨1 + offset j, by rw [add_sub_cancel_right]; exact one_ne_zero⟩
  marks := by
    intro j s _
    have hc : PoissonLelong.center s = s - 1/2 := by
      apply Complex.ext <;> norm_num [PoissonLelong.center]
    change s - 1/2 = offset j ↔ PoissonLelong.center s - offset j = 0
    rw [hc, sub_eq_zero]

theorem box_lists : EventualGridCover source targets.family := by
  apply eventual_grids_of_cover
  apply (targets.cover_iff source).mpr
  intro L s hs
  have he : Complex.exp (s - 1/2) - 1 = 0 := hs.2
  exact Complex.exp_eq_one_iff.mp (sub_eq_zero.mp he)

theorem no_global_list : ¬ ∃ A : Finset ℤ, FixedList source () targets.family A := by
  rintro ⟨A, hA⟩
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset A
  have hs : InCriticalStrip (offset j + 1/2) := by
    norm_num [InCriticalStrip, offset, Complex.mul_re, Complex.mul_im]
  have hz : source.value () (offset j + 1/2) = 0 := by
    change Complex.exp (offset j + 1/2 - 1/2) - 1 = 0
    rw [add_sub_cancel_right, sub_eq_zero]
    exact Complex.exp_eq_one_iff.mpr ⟨j, rfl⟩
  obtain ⟨g, hg, he⟩ := (fixed_list_iff _ _ _ _).mp hA _ hs hz
  change ℤ at g
  have he' : offset j + 1/2 - 1/2 = offset g := (targets.marks g _ hs).mpr he
  rw [add_sub_cancel_right] at he'
  have hc : (j : ℂ) = (g : ℂ) := mul_right_cancel₀ Complex.two_pi_I_ne_zero he'
  have hjg : j = g := by exact_mod_cast hc
  exact hj (hjg.symm ▸ hg)

end GridScope

#print axioms fixed_list_iff
#print axioms GammaLift.singleton_test
#print axioms GridScope.box_lists
#print axioms GridScope.no_global_list

end Secondgen.Admission.OddURH.WX01

end
