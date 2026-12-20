import FRONTIER_WITNESS.FiniteMatrix
import FRONTIER_WITNESS.Spine.Primes

/-! Arithmetic and matrix conclusions for the same sixteen integers.
No moving-window input is used by this branch. -/
noncomputable section
namespace FrontierWitness
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder
open PrimeSeedAdmissibility

theorem finite_locations :
    StrictMono nodes ∧ ∀ j, scale16 < (nodes j : ℝ) ∧ (nodes j : ℝ) ≤ 2 * scale16 :=
  frame_locations (r := nodes) (X := scale16) (ε := 1/16384)
    (by unfold scale16; positivity) (fun j => (nodes_arithmetic j).1.1.pos)
    finite_cells (by norm_num)

theorem finite_good (j : Fin 16) : good (18480^2) (nodes j) := by
  obtain ⟨hp, hq, hf⟩ := nodes_arithmetic j
  have hn : (0 : ℝ) < (nodes j : ℝ) := by exact_mod_cast hp.1.pos
  have hup : (nodes j : ℝ) ≤ (2 : ℝ)^51 := by
    refine (finite_locations.2 j).2.trans_eq ?_
    unfold scale16
    norm_num
  have hl := Real.log_le_log hn hup
  rw [Real.log_pow] at hl
  have hs : Real.sqrt (Real.log (nodes j)) ≤ 1024 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1024)).mpr
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl, Real.log_two_lt_d9]
  refine ⟨hp, hq, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs hn.le) ?_⟩
  rw [mul_comm (nodes j : ℝ) 1024]
  exact_mod_cast hf

def FiniteArithmetic : Prop :=
  StrictMono nodes ∧ ∀ j, scale16 < (nodes j : ℝ) ∧ (nodes j : ℝ) ≤ 2 * scale16 ∧
    good (18480^2) (nodes j) ∧ 1024 * nodes j < primeStep (nodes j)

theorem FRONTIER_WITNESS_ARITHMETIC : FiniteArithmetic :=
  ⟨finite_locations.1, fun j => ⟨(finite_locations.2 j).1,
    (finite_locations.2 j).2, finite_good j, (nodes_arithmetic j).2.2⟩⟩

theorem FRONTIER_WITNESS_FINITE :
    FiniteArithmetic ∧ Loewner16 V16 ∧ JetBounds C16 :=
  ⟨FRONTIER_WITNESS_ARITHMETIC, FRONTIER_WITNESS_FINITE_MATRICES⟩

end FrontierWitness
end
