import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OmittedAnchors
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.IteratedRows

/-!
The fixed-site error tends to zero, but is a translate of a rational
sequence. It cannot give the successive new directions of a BR trace.
-/

namespace Secondgen.Admission.Anchored

open Filter OZDIAsym.OddDensity

theorem iterate_not_trace {σ : ℕ → ℕ} (s : BRTraceSchedule σ)
    {p : Poly} (hp : Relation p) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0)
    (k : ℕ) (stage : ℕ → ℕ) :
    ¬ (∀ᶠ n in atTop, brTrace σ p n = ((centered k - iterateRow (stage n) k : ℝ) : ℂ)) := by
  choose q hq using fun n => iterateRow_rational (stage n) k
  intro he
  apply no_scalar_residual s hp hg (centered k : ℂ) q
  filter_upwards [he] with n hn
  rw [hn, hq n, Complex.ofReal_sub, Complex.ofReal_ratCast]

#print axioms iterate_not_trace

end Secondgen.Admission.Anchored
