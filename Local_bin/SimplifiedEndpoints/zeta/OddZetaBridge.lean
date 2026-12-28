import OddZetaConditional
import ZetaOddConditional

namespace OddZetaBridge

theorem oddZeta_three : AttackOnZeta.oddZeta 3 = ZetaOdd.zetaSeven := by
  norm_num [AttackOnZeta.oddZeta, ZetaOdd.zetaSeven]

theorem harmonic_seven (n : ℕ) : AttackOnZeta.harmonic 7 n = ZetaOdd.harmonicSeven n := by
  simp [AttackOnZeta.harmonic, ZetaOdd.harmonicSeven]

theorem momentDet_seven (n : ℕ) (x : ℚ) :
    AttackOnZeta.momentDet 7 n x = ZetaOdd.determinantValue n x := by
  simp only [AttackOnZeta.momentDet, ZetaOdd.determinantValue, harmonic_seven]
  rfl

theorem circleEnergy_eq (R : ℕ → ℂ → ℂ) (m : ℕ) :
    AttackOnZeta.circleEnergy (AttackOnZeta.circleTrace (R m)) = ZetaOdd.mixedCircleEnergy R m := by
  simp only [AttackOnZeta.circleEnergy, AttackOnZeta.circleTrace, AttackOnZeta.circlePoint,
    ZetaOdd.mixedCircleEnergy, mul_comm Complex.I]

end OddZetaBridge
