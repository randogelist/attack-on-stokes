import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06CellPower
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ChangeMain

/-!
# WX-06. Transport the register's continuous subtraction

Use the exact unit cells of the continuous main term. A sum of finitely
many cell errors changes neither subpower test.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

namespace PoleList

variable (B : PoleList)

/-- Sum the consecutive integrals starting at 1. -/
def continuousMain (X : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (X-1), ∑ i, poleCell (B.loc i) (m+1)

theorem continuousMain_step (n : ℕ) (hn : 1 ≤ n) :
    B.continuousMain (n+1) - B.continuousMain n = ∑ i, poleCell (B.loc i) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [continuousMain, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, add_sub_cancel_left]

theorem row_succ (n : ℕ) (hn : 1 ≤ n) :
    B.row (n+1) = ∑ i, ((n+1 : ℕ) : ℂ) ^ (B.loc i - 1) := by
  have hn1 : n+1 ≠ 1 := by omega
  simp [row, Finset.sum_apply, poleRow, powerRow, LSeries.delta, hn1]

theorem cell_error (n : ℕ) (hn : 1 ≤ n) :
    ‖(B.continuousMain (n+1) - B.continuousMain n) - B.row (n+1)‖ ≤
      (∑ i, 2 * ‖B.loc i - 1‖) / ((n:ℝ)+1) := by
  rw [B.continuousMain_step n hn, B.row_succ n hn, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact poleCell_bound (B.loc i) (B.bound i) n hn

end PoleList

variable {S : AutomorphicData} {d : S.Datum} {B : PoleList}

theorem closeSteps_continuous (S : AutomorphicData) (d : S.Datum) (B : PoleList) :
    CloseSteps (polarError S d B) (centeredPrime S d B.continuousMain) := by
  refine ⟨∑ i, 2 * ‖B.loc i - 1‖, Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have he : (polarError S d B (n+1) - polarError S d B n) -
      (centeredPrime S d B.continuousMain (n+1) - centeredPrime S d B.continuousMain n) =
      (B.continuousMain (n+1) - B.continuousMain n) - B.row (n+1) := by
    unfold polarError centeredPrime
    rw [← B.main_step n]
    ring
  rw [he]
  exact B.cell_error n hn

theorem finitePoleTest_of_continuous (hp : PoleGerm S d B) (hl : LocalLogLaw S d)
    (test : TwoReadings (centeredPrime S d B.continuousMain)) :
    FinitePoleTest S d :=
  ⟨B, hp, hl, test.change_main (closeSteps_continuous S d B)⟩

end Secondgen.Admission.OddURH.WX06

end
