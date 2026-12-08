import PortBaseCofinal_uncompiled
import OddZetaIrrationalitySpine_uncompiled

/-! Connect the independent upstream port to the project's exact oddZetaSequence.
No SOLOBOLO or Pearson research hypothesis is used. -/
namespace ZetaOdd.Irrationality

theorem ODD_ZETA_COFINAL_IRRATIONALITY_PORT :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ Irrational (oddZetaSequence k) := by
  simpa only [oddZetaSequence, ZetaOdd.SOLOBOLO.oddZetaValue,
    ZetaOdd.SOLOBOLO.oddWeight] using
    PortBase.ODD_ZETA_COFINAL_IRRATIONALITY_A_TIER

end ZetaOdd.Irrationality

#print axioms ZetaOdd.Irrationality.ODD_ZETA_COFINAL_IRRATIONALITY_PORT
