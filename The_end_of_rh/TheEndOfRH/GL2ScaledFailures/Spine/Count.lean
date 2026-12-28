import TheEndOfRH.GL2LitSym.Spine.Comparison

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled

open Filter GrandRHGL12.Arithmetic R07GL2.GoodGrid R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField ENNReal Topology Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- The gate multiplied by the number of grid points per unit length. -/
def scale (n : ℕ) : ℝ := (3 / 2 : ℝ)^n

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem scale_eq (n : ℕ) : scale n = gate n * (2 : ℝ)^n := by
  unfold scale gate
  rw [← mul_pow, show (3/4 : ℝ) * 2 = 3/2 by norm_num]

def ratio (F : CuspEigen K) (n : ℕ) : ℝ :=
  ((failures (stage F) n).card : ℝ) / scale n

/-- Use the complete lattice of extended nonnegative reals. In particular,
a sequence tending to infinity cannot pass via an unbounded real supremum. -/
def ZeroLiminf (F : CuspEigen K) : Prop :=
  liminf (fun n => ENNReal.ofReal (ratio F n)) atTop = 0

def ScaledFailures : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L], ∀ F : CuspEigen L, ZeroLiminf F

theorem zero_of_cofinal {F : CuspEigen K} (h : Cofinal (stage F)) : ZeroLiminf F := by
  unfold ZeroLiminf
  rw [liminf_eq_iSup_iInf_of_nat]
  refine le_antisymm (iSup_le ?_) bot_le
  intro M
  obtain ⟨n, hn, hp⟩ := h M
  have hz := ((pass_iff_count (stage F) n).mp hp).2
  exact iInf_le_of_le n (iInf_le_of_le hn (by simp [ratio, hz]))

theorem not_zero_of_many {F : CuspEigen K} {c : ℝ} (hc : 0 < c)
    (many : ∀ᶠ n in atTop, c * scale n ≤ ((failures (stage F) n).card : ℝ)) :
    ¬ ZeroLiminf F := by
  intro h
  obtain ⟨M, hM⟩ := eventually_atTop.1 many
  have hb : ENNReal.ofReal c ≤ liminf (fun n => ENNReal.ofReal (ratio F n)) atTop := by
    rw [liminf_eq_iSup_iInf_of_nat]
    refine le_iSup_of_le M (le_iInf fun n => le_iInf fun hn => ?_)
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (scale_pos n)).mpr (hM n hn))
  unfold ZeroLiminf at h
  rw [h] at hb
  exact (ENNReal.ofReal_pos.mpr hc).not_ge hb

/-- One unconditional direction of the comparison of the two declarations. -/
theorem scaled_of_WX03 (h : WX03.{u}) : ScaledFailures.{u} := by
  intro L _ _ F
  exact zero_of_cofinal (h L F)

end R07GL2.Scaled
end
