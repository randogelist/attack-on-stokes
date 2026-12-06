import Zeta3Anchor.RiemannBridge
import Zeta3Irrational.Basic

/-!
PROOF-BEARING wrapper; imports the original theorem
`zeta_3_irratoinal` (upstream spelling, Liu–Zhang–Zhi).
No axiom/assumption of irrationality is added by this wrapper.
Source: https://github.com/ahhwuhu/zeta_3_irrational
-/

noncomputable section
namespace Zeta3Anchor

/-- Imported upstream Apéry–Beukers theorem about the actual Riemann zeta. -/
theorem ZETA3_RIEMANN_NO_RATIONAL :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta 3 := by
  exact zeta_3_irratoinal

/-- Discharge the irrationality of the canonical *real* series. -/
theorem ZETA3_REAL_NO_RATIONAL :
    ¬ ∃ q : ℚ, (q : ℝ) = zetaThree := by
  rintro ⟨q, hq⟩
  apply ZETA3_RIEMANN_NO_RATIONAL
  refine ⟨q, ?_⟩
  rw [ZETA3_RIEMANN_IDENTIFIED]
  exact_mod_cast hq

/-- Project-wide irrationality anchor. -/
theorem ZETA3_IRRATIONAL : Irrational zetaThree := by
  intro h
  obtain ⟨q, hq⟩ := h
  exact ZETA3_REAL_NO_RATIONAL ⟨q, hq⟩

/-- The upstream double logarithmic integral (J 0 0 = 2 ζ(3)). -/
theorem ZETA3_LOG_KERNEL_IDENTIFIED : J 0 0 = 2 * zetaThree := by
  simpa [zetaThree] using (zeta_3)

/-- An elementary real integral, rather than a newly axiomatized constant. -/
def elementaryIntegral : ℝ := J 0 0 / 2

theorem ZETA3_ELEMENTARY_IDENTIFIED : elementaryIntegral = zetaThree := by
  unfold elementaryIntegral
  rw [ZETA3_LOG_KERNEL_IDENTIFIED]
  ring

theorem ZETA3_ELEMENTARY_IRRATIONAL : Irrational elementaryIntegral := by
  rw [ZETA3_ELEMENTARY_IDENTIFIED]
  exact ZETA3_IRRATIONAL

end Zeta3Anchor
