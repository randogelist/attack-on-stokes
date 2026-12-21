import AWPIRH.XiCore

set_option autoImplicit false
noncomputable section

namespace AngularMaster

open AWPIRH

/-- Every zero of the actual completed xi lies on the critical line. -/
def XiZerosCritical : Prop :=
  ∀ s : ℂ, xi s = 0 → s.re = 1 / 2

theorem xi_zero_mem_critical_strip {s : ℂ} (hs : xi s = 0) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hn
    have hle : s.re ≤ 0 := le_of_not_gt hn
    have hre : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    apply xi_ne_zero_of_one_le_re hre
    rw [xi_reflection]
    exact hs
  · by_contra hn
    exact xi_ne_zero_of_one_le_re (le_of_not_gt hn) hs

theorem nontrivialZero_of_strip_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hzeta : riemannZeta s = 0) : NontrivialZero s := by
  refine ⟨hzeta, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp [Complex.mul_re] at hre
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro he
    rw [he, Complex.one_re] at h1
    exact (lt_irrefl _ h1)

theorem nontrivialZero_of_xi_zero {s : ℂ} (hs : xi s = 0) :
    NontrivialZero s := by
  have hstrip := xi_zero_mem_critical_strip hs
  exact nontrivialZero_of_strip_zero hstrip.1 hstrip.2 (zeta_zero_of_xi_zero hs)

/-- Reflect each completed zero. Only the upper bound in the open strip is needed. -/
theorem xiZerosCritical_of_strip_half
    (upper : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re ≤ 1 / 2) :
    XiZerosCritical := by
  have high {z : ℂ} (hxi : xi z = 0) : z.re ≤ 1 / 2 := by
    have hstrip := xi_zero_mem_critical_strip hxi
    exact upper z hstrip.1 hstrip.2 (zeta_zero_of_xi_zero hxi)
  intro s hxi
  have hu := high hxi
  have hl := high ((xi_reflection s).trans hxi)
  rw [Complex.sub_re, Complex.one_re] at hl
  linarith only [hu, hl]

theorem native_RH_iff_xi_zeros_critical :
    _root_.RiemannHypothesis ↔ XiZerosCritical := by
  constructor
  · intro hRH s hs
    have hz := nontrivialZero_of_xi_zero hs
    exact hRH s hz.1 hz.2.1 hz.2.2
  · intro hXi s hz htriv hs1
    exact hXi s (xi_zero_of_nontrivialZero ⟨hz, htriv, hs1⟩)

end AngularMaster
