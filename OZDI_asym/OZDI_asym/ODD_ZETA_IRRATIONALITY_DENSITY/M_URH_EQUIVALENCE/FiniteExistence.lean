import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.main

namespace MURHEquivalence

structure WitnessBackend (h : Provider) (L : ℕ) where
  admissible : ℕ → Bool
  F : ℕ → ℤ
  sound :
    (∃ w : ℕ, admissible w = true ∧ F w < 0) →
      AllPass h L

theorem M_URH_FINITE_EXISTENCE
    {h : Provider}
    {L : ℕ}
    (B : WitnessBackend h L)
    (hw : ∃ w : ℕ,
      B.admissible w = true ∧ B.F w < 0) :
    SpecNonhalt h L :=
  (spec_nonhalt_iff h L).mpr (B.sound hw)

theorem URH_OF_FINITE_EXISTENCE
    {h : Provider}
    {L : ℕ}
    {line : ℕ → Prop}
    {U : Prop}
    (hc : RowCalibration h L line)
    (cov : Coverage line U)
    (B : WitnessBackend h L)
    (hw : ∃ w : ℕ,
      B.admissible w = true ∧ B.F w < 0) :
    U :=
  (spec_nonhalt_iff_target hc cov).mp
    (M_URH_FINITE_EXISTENCE B hw)

#print axioms M_URH_FINITE_EXISTENCE
#print axioms URH_OF_FINITE_EXISTENCE

end MURHEquivalence
