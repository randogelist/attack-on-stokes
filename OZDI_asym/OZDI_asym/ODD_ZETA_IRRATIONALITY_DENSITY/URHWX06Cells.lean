import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Character
import LanglandsAssembly.AHVRPNTCompactCorrection
import Mathlib.Analysis.PSeries

/-!
# WX-06. A sufficient matching estimate for the literal sharp statistic

Only the cell discrepancy and the compact correction enter. The bound
on the latter comes from the existing moving-base theorem.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open MeasureTheory LanglandsAssembly LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.AHVRPNTMovingAbelUniformBase
open scoped CompactlySupported

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {f : TestFunction} {u : ℕ → ℝ}

def cellMajorant (m : ℕ) : ℝ := 1 / |(m:ℝ) + 1| ^ (3/2 : ℝ)

/-- The discrepancy uses the sign and π normalization of (52.1).
The cutoff-one fixed response is the completion correction on [-2,2]. -/
def CellMatch (χ : DirichletCharacter ℂ q) (f : TestFunction) (u : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 2 ≤ X →
    |u X - (-Real.pi) * primeStatistic χ X f| ≤
      K * (localL1 (fixedResponse χ 1 (width X)) 2 +
        ∑ m ∈ Finset.range X, cellMajorant m)

theorem CellMatch.error (h : CellMatch χ f u) :
    Small (fun X => u X - (-Real.pi) * primeStatistic χ X f) := by
  obtain ⟨K, hK, hm⟩ := h
  obtain ⟨C, hC, hc⟩ := MOVING_BASE_RESPONSE_L1_BOUND χ 2 (by norm_num)
  have hs : Summable cellMajorant :=
    (Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)
  have hp (m : ℕ) : 0 ≤ cellMajorant m := by
    unfold cellMajorant
    positivity
  have ht : 0 ≤ ∑' m, cellMajorant m := tsum_nonneg hp
  let r := fun X => u X - (-Real.pi) * primeStatistic χ X f
  apply Small.of_bound (M := |r 0| + |r 1| + K * (C + ∑' m, cellMajorant m)) (by positivity)
  intro X
  change |r X| ≤ _
  by_cases hx : 2 ≤ X
  · have hb := hs.sum_le_tsum (Finset.range X) (fun m _ => hp m)
    exact (hm X hx).trans ((mul_le_mul_of_nonneg_left (add_le_add (hc X hx) hb) hK).trans
      (le_add_of_nonneg_left (by positivity)))
  · have hrest : 0 ≤ K * (C + ∑' m, cellMajorant m) := by positivity
    rcases (show X = 0 ∨ X = 1 by omega) with rfl | rfl
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right hrest)
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right hrest)

theorem CellMatch.small [NeZero q] (h : CellMatch χ f u)
    (reconstruct : SharpReconstruction χ) : Small u := by
  have he : u = fun X => (-Real.pi) * primeStatistic χ X f +
      (u X - (-Real.pi) * primeStatistic χ X f) := by
    funext X
    ring
  rw [he]
  exact ((small_of_sharp reconstruct f).scale (-Real.pi)).add h.error

theorem CellMatch.span [NeZero q] (h : CellMatch χ f u)
    (hp : χ.IsPrimitive) : CharacterSpan u := by
  refine ⟨1, fun _ X => primeStatistic χ X f, fun _ => -Real.pi,
    fun X => u X - (-Real.pi) * primeStatistic χ X f,
    fun _ => ⟨q, inferInstance, χ, f, hp, rfl⟩, h.error, ?_⟩
  intro X
  simp only [Fin.sum_univ_one]
  ring

end Secondgen.Admission.OddURH.WX06

end
