import FRONTIER_PRIME.SplittingCriterion.RationalStructure
import FRONTIER_PRIME.UniformChebotarev.Kernel
import FRONTIER_PRIME.UniformChebotarev.Arch
import FRONTIER_PRIME.UniformChebotarev.ArchAxis

/-! Two exact Dedekind identities. AxisUnit derives the second from the first.
The zero index is fixed by the continuation with analytic multiplicities. -/

noncomputable section
namespace FrontierPrime.UC
open NumberField NumberField.InfinitePlace TheEndOfRH
set_option autoImplicit false

abbrev rCount (m n : ℕ) := nrRealPlaces (ES.KField m n)
abbrev cCount (m n : ℕ) := nrComplexPlaces (ES.KField m n)

private theorem signature_transport (K : Type) [Field K] [NumberField K]
    {M : Module ℚ K} :
    nrRealPlaces K + 2 * nrComplexPlaces K = @Module.finrank ℚ K _ _ M := by
  rw [Subsingleton.elim M (fieldRatModule K)]
  exact card_add_two_mul_card_eq_rank K

theorem signature_eq (m n : ℕ) : rCount m n + 2 * cCount m n = ES.degreeK m n :=
  signature_transport (ES.KField m n) (M := inferInstance)

/-- Contribution of q to the Euler series for -ζ'_K/ζ_K at 2j. -/
def eulerTerm (m n j q : ℕ) : ℝ :=
  if q.Prime then
    (primesAbove m n q : ℝ) * (inertiaDegree m n q : ℝ) * Real.log (q : ℝ) /
      ((q : ℝ) ^ (2 * j * inertiaDegree m n q) - 1) else 0

theorem eulerTerm_nonneg (m n j q : ℕ) : 0 ≤ eulerTerm m n j q := by
  unfold eulerTerm
  split
  · rename_i hq
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq.pos)
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg h1))
      (sub_nonneg.mpr (one_le_pow₀ h1))
  · exact le_rfl

variable {m n : ℕ}

abbrev ZeroIndex (F : DedekindContinuation (ES.KField m n)) :=
  Σ z : {z : ℂ // InCriticalStrip z ∧ F.value z = 0},
    Fin (analyticOrderNatAt F.value z.val)

def zeroValue (F : DedekindContinuation (ES.KField m n)) (i : ZeroIndex F) : ℂ :=
  i.1.val

theorem zero_on_line (F : DedekindContinuation (ES.KField m n))
    (hRH : DedekindFieldRH (ES.KField m n)) (i : ZeroIndex F) :
    (zeroValue F i).re = (1 : ℝ) / 2 :=
  hRH.2 F _ i.1.property.1 i.1.property.2

/-- The real logarithmic derivative of the completed entire function at 2j. -/
def AxisIdentity (F : DedekindContinuation (ES.KField m n)) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ E : ℝ, HasSum (eulerTerm m n j) E ∧
    HasSum (fun i : ZeroIndex F => poisson j (zeroValue F i))
      (axis (rCount m n) (cCount m n) j (ES.logDiscK m n) - E)

/-- Difference of two unit averages of the explicit formula, at v and 1.
The constant Laurent term cancels. The prime-power function is constant
almost everywhere on each unit interval with integral endpoints. -/
def UnitIdentity (F : DedekindContinuation (ES.KField m n)) : Prop :=
  ∀ v : ℕ, 2 ≤ v →
    HasSum (fun i : ZeroIndex F => (kernel v (zeroValue F i)).re)
      ((v : ℝ) - 1 - arch (rCount m n) (cCount m n) v - psi m n v)

/-- Exact analytic inputs at admissible fields, equivalent to AU.AxisFamily in AxisUnit. -/
def ExplicitIdentities : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ F : DedekindContinuation (ES.KField m n), AxisIdentity F ∧ UnitIdentity F

end FrontierPrime.UC
end
