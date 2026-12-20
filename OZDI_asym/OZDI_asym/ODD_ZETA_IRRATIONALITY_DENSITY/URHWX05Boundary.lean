import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Removal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Euler
import Mathlib.Algebra.Polynomial.Roots

/-!
# WX-05. Right-half-plane data and the corrected germ

U is already pole-cleared. D records its remaining boundary zeros,
including any reflected factors outside the open right half-plane.
F can contain a conductor, gamma factors and reflected pole factors.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

structure RightData (H : StripLFamily) (m : H.Object) where
  arithmetic : EulerMatch H m
  pole_ne : ∀ s : ℂ, 1 < s.re → arithmetic.data.pole.eval s ≠ 0
  F : ℂ → ℂ
  regular : AnalyticOnNhd ℂ F {s | 0 < s.re}
  unit : ∀ s : ℂ, 0 < s.re → F s ≠ 0
  D : Polynomial ℂ
  roots : ∀ s : ℂ, 0 < s.re → D.eval s = 0 → s.re = 1
  orders : ∀ s : ℂ, s.re = 1 →
    analyticOrderAt arithmetic.U s = analyticOrderAt (fun z => D.eval z) s

theorem polynomial_high {P : Polynomial ℂ} (hp : P ≠ 0) :
    ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, |s.im| = T → P.eval s ≠ 0 := by
  obtain ⟨M, hM⟩ := Set.exists_upper_bound_image _ (fun s : ℂ => |s.im|)
    (Polynomial.finite_setOfPred_isRoot hp)
  filter_upwards [eventually_gt_atTop |M.im|] with T ht s hs hz
  exact ht.not_ge (hs.symm.le.trans (hM s hz))

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m)

def den (s : ℂ) : ℂ := B.D.eval s

def raw (s : ℂ) : ℂ := B.F s * (B.arithmetic.U s / B.den s)

def right (s : ℂ) : ℂ := B.F s * fillQuotient B.arithmetic.U B.den s

theorem den_analytic (s : ℂ) : AnalyticAt ℂ B.den s :=
  B.D.differentiable.analyticAt s

theorem den_ne {s : ℂ} (hs : 0 < s.re) (h : s.re ≠ 1) : B.den s ≠ 0 :=
  fun hz => h (B.roots s hs hz)

theorem den_finite (s : ℂ) : analyticOrderAt B.den s ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ B.den Set.univ := fun z _ => B.den_analytic z
  have ht : B.den 2 ≠ 0 := B.den_ne (by norm_num) (by norm_num)
  apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) (Set.mem_univ s)
  rw [(B.den_analytic 2).analyticOrderAt_eq_zero.mpr ht]
  simp

theorem den_high : ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, |s.im| = T → B.den s ≠ 0 := by
  have hp : B.D ≠ 0 := by
    intro he
    have hn : B.den 2 ≠ 0 := B.den_ne (by norm_num) (by norm_num)
    exact hn (by simp [den, he])
  exact polynomial_high hp

theorem boundary {s : ℂ} (hs : s.re = 1) :
    AnalyticAt ℂ (fillQuotient B.arithmetic.U B.den) s ∧
      fillQuotient B.arithmetic.U B.den s ≠ 0 :=
  fill_equal_order (B.arithmetic.analytic s (show 0 < s.re by linarith))
    (B.den_analytic s) (B.orders s hs) (B.den_finite s)

theorem right_analytic : AnalyticOnNhd ℂ B.right {s | 0 < s.re} := by
  intro s hs
  change AnalyticAt ℂ (B.F * fillQuotient B.arithmetic.U B.den) s
  apply (B.regular s hs).mul
  by_cases h : s.re = 1
  · exact (B.boundary h).1
  · exact (fill_regular (B.arithmetic.analytic s hs) (B.den_analytic s) (B.den_ne hs h)).1

theorem right_eq {s : ℂ} (hs : 0 < s.re) (h : B.den s ≠ 0) : B.right s = B.raw s := by
  rw [right, raw, (fill_regular (B.arithmetic.analytic s hs) (B.den_analytic s) h).2]

theorem right_ne {s : ℂ} (hs : 1 ≤ s.re) : B.right s ≠ 0 := by
  have hp : 0 < s.re := by linarith
  rcases hs.eq_or_lt with he | ht
  · exact mul_ne_zero (B.unit s hp) (B.boundary he.symm).2
  obtain ⟨z, _, hu⟩ := B.arithmetic.euler s ht
  have hn := B.den_ne hp ht.ne'
  rw [B.right_eq hp hn, raw, hu]
  exact mul_ne_zero (B.unit s hp)
    (div_ne_zero (mul_ne_zero (B.pole_ne s ht) (Complex.exp_ne_zero z)) hn)

end RightData

end Secondgen.Admission.OddURH.WX05

end
