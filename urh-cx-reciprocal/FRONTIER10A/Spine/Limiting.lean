import FRONTIER10A.Spine.Receiver
import URHStage01.Spine.Arithmetic

/-! Common real comparison row for the support and Schur arguments. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.FRONTIER10A

open S01Core

def eta (i : ℕ) : ℝ := harmonic (6+i)
def uPole (i : ℕ) : ℝ := 1 / (5 + (i : ℝ))
def primePart (x : Registry.Row) (i : ℕ) : ℝ :=
  ∑' j : ℕ, x.coeff (j+2) / ((j : ℝ)+2)^(6+i)
def limiting (x : Registry.Row) (i : ℕ) : ℝ :=
  (x.bias : ℝ) * eta i + (x.pole : ℝ) * uPole i - primePart x i

/-- Paper estimate (A) at the scalar level. It is an input. -/
def Rounding (x : Registry.Row) (m : ℕ) : Prop :=
  ∀ i : Fin m, |(sample x.code m i.val : ℝ) - limiting x i.val| ≤
    (5/4 : ℝ) / (m : ℝ)^3

def Q (f : ℕ → ℝ) {m : ℕ} (v : Fin m → ℚ) : ℝ :=
  gapForm f (fun i => (v i : ℝ))

theorem rounding_margin (x : Registry.Row) {m : ℕ} (hm : 0 < m)
    (hr : Rounding x m) (v : Fin m → ℚ) :
    Q (limiting x) v + 17 / (22 * (m : ℝ)^2) * (∑ i, (v i : ℝ)^2) ≤
      (form x.code m v : ℝ) := by
  have b := real_margin_at x.code m hm (limiting x) (5/4) (by norm_num) hr v
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have coeff : (11 - 2 * (5/4 : ℝ)) / (11 * (m : ℝ)^2) = 17 / (22 * (m : ℝ)^2) := by
    field_simp <;> ring
  rw [coeff] at b
  exact b

theorem decompose (x : Registry.Row) {m : ℕ} (v : Fin m → ℚ) :
    Q (limiting x) v =
      (x.bias : ℝ) * Q eta v + (x.pole : ℝ) * Q uPole v - Q (primePart x) v := by
  have distribute (a b : ℝ) (p q r : Fin m → ℝ) :
      a * (∑ i, p i) + b * (∑ i, q i) - (∑ i, r i) =
        ∑ i, (a * p i + b * q i - r i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold Q gapForm gapEntry limiting
  rw [distribute]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [distribute]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end URHConditional.FRONTIER10A
end
