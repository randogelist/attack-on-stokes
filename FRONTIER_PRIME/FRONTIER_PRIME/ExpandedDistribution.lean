import FRONTIER_PRIME.ExpandedFields
import FRONTIER_PRIME.ExpandedWeights
import FRONTIER_PRIME.DiscriminantBound

/-! E13 is an explicit hypothesis until the prime-power estimate is proved. -/
namespace FrontierPrime.Expanded
set_option autoImplicit false

attribute [local instance] kFieldNumberField

theorem fieldRH_eq (m n : ℕ) :
    FieldRH (KField m n) = TheEndOfRH.DedekindFieldRH (FrontierPrime.ES.KField m n) := by
  let d : Polynomial ℚ → Prop := fun p =>
    letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ p.SplittingField
    FieldRH p.SplittingField
  exact congrArg d (congrFun (congrFun definingPolynomial_eq m) n)

theorem E13_UniformChebotarev_eq :
    E13_UniformChebotarev = FrontierPrime.ES.UniformChebotarev := by
  delta E13_UniformChebotarev
  delta errorSize
  rw [fullySplit_eq, degreeK_eq, logDiscK_eq]
  simp only [fieldRH_eq] <;> rfl

/-- The field bounds and the splitting criterion are supplied by the
arithmetic modules imported through DiscriminantBound. -/
theorem E14_of_E13 (h13 : E13_UniformChebotarev) : E14_DistributionGoal :=
  fun hCX => FrontierPrime.FRONTIER_PRIME_EFFECTIVE_OF_UNIFORM_CHEBOTAREV
    (E13_UniformChebotarev_eq.mp h13) (FrontierPrime.kummer_of_dedekind hCX)

theorem E15_of_distribution (h14 : E14_DistributionGoal) :
    CX_DedekindGRH → E15_RealTailStatement :=
  fun hCX => E15_of_E04_E14 E04_closed (h14 hCX)

theorem E16_of_distribution (h14 : E14_DistributionGoal) : E16_RequestedStatements :=
  E16_of_E01_E04_E14 E01_closed E04_closed h14

theorem final_of_chebotarev (h13 : E13_UniformChebotarev) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  final_of_distribution (E14_of_E13 h13)

end FrontierPrime.Expanded
