import FRONTIER_PRIME.Euler.RealLaplace
import FRONTIER_PRIME.Euler.ThetaReflection
import FRONTIER_PRIME.ExpandedAnalysis

/-! The functional equation still needs an arithmetic proof. Here it is
isolated as a reflection of the real measure in the positive moment formula. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem E09_of_theta {m n : ℕ} (h : ThetaReflection m n)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  obtain ⟨a,ha,hr⟩ := h
  refine E09_of_real_laplace F ((fieldMeasure m n).restrict (Set.Ioi 0)) a ha ?_ ?_
    (reflected_real_completion ha hr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_of_lt ht
  · intro x hx
    exact (idealGamma_spec (KField m n) (rCount m n) (cCount m n) (logDiscK m n) x hx).1.restrict

def ThetaFamily : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ThetaReflection m n

theorem E09_family_of_theta (h : ThetaFamily) : E09_Family :=
  fun m n hm he hn hs hc F => E09_of_theta (h m n hm he hn hs hc) F

theorem FRONTIER_PRIME_FINAL_OF_THETA (h : ThetaFamily) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E09 (E09_family_of_theta h)

end FrontierPrime.Expanded
