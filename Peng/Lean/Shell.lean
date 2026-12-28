import CriticalBase
import ShellPrimitive

noncomputable section
namespace Peng.Critical
open Finset
set_option maxHeartbeats 1500000

theorem Shell.identity {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Shell.f ((a:ℝ) / ↑(a+b)) = -((↑(a+b) : ℝ)^2) * T a b := by
  have hc : 1 ≤ a+b := by omega
  have A := cr_pos ha
  have B := cr_pos hb
  have C := cr_pos hc
  have hu : 1-(a:ℝ)/↑(a+b) = (b:ℝ)/↑(a+b) := by
    push_cast; field_simp; ring
  have hr {u : ℕ} : Shell.rt ((u:ℝ)/↑(a+b)) = cr u / cr (a+b) := by
    exact Real.div_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg (a+b)) (1/3 : ℝ)
  have he : cr (a+b)^3 = cr a^3+cr b^3 := by simp [cr_cube]
  dsimp only [Shell.f, T,K,Q]
  rw [hu,hr,hr,← cr_cube a,← cr_cube b,← cr_cube (a+b)]
  generalize cr a = x, cr b = y, cr (a+b) = z at A B C he ⊢
  rw [show (x^3)^2+x^3*y^3+(y^3)^2 = z^6 - x^3*y^3 by
    rw [show z^6 = (z^3)^2 by ring,he]; ring]
  field_simp
  ring

/-- At fixed sum a+b=c, the critical kernel costs no more than both
orientations of the product budget together. -/
theorem shell (c : ℕ) (hc : 2 ≤ c) :
    (∑ a ∈ Finset.Icc 1 (c-1), T a (c-a)) ≤ 0 := by
  have h := Shell.pos_sum c hc
  have hs : (∑ a ∈ Icc 1 (c-1), Shell.f ((a:ℝ)/c)) =
      -((c:ℝ)^2) * ∑ a ∈ Icc 1 (c-1), T a (c-a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hah := mem_Icc.mp ha
    have hh := Shell.identity hah.1 (show 1 ≤ c-a by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ c)] at hh
  rw [hs,neg_mul] at h
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp h) (by positivity)

end Peng.Critical
