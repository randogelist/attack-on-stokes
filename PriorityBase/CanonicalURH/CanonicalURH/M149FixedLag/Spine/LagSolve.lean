import CanonicalURH.M149FixedLag.Spine.LagArray
import CanonicalURH.M149FixedLag.Spine.LagLeastSquares
import CanonicalURH.M149FixedLag.Spine.LagRankOne

/-! Exact adjugate solve of the integer system in (617).
The objective is scaled by moving b² into the positive penalty n b². -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def solveQ (K : Matrix ι ι ℤ) (w : ι → ℤ) (i : ι) : ℚ :=
  (K.adjugate.mulVec w i : ℚ) / (K.det : ℚ)

theorem solveQ_spec (K : Matrix ι ι ℤ) (w : ι → ℤ) (hk : 0 < K.det) :
    (K.map fun z : ℤ => (z : ℝ)).mulVec (fun i => (solveQ K w i : ℝ)) =
    fun i => (w i : ℝ) := by
  have ha : K.mulVec (K.adjugate.mulVec w) = K.det • w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hk' : (0 : ℝ) < (K.det : ℝ) := by exact_mod_cast hk
  let z := K.adjugate.mulVec w
  have hz : (K.map fun t : ℤ => (t : ℝ)).mulVec (fun i => (z i : ℝ)) =
      (K.det : ℝ) • (fun i => (w i : ℝ)) := by
    funext i
    have hi : K.mulVec z i = K.det * w i := by
      simpa [z, smul_eq_mul] using congrFun ha i
    have he := congrArg (fun t : ℤ => (t : ℝ)) hi
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using he
  have hy : (fun i => (solveQ K w i : ℝ)) =
      (K.det : ℝ)⁻¹ • (fun i => (z i : ℝ)) := by
    funext i
    simp [solveQ, z, div_eq_mul_inv, mul_comm]
  rw [hy, Matrix.mulVec_smul, hz, inv_smul_smul₀ hk'.ne']

end

namespace Packet
variable {n : ℕ} (d : Packet n)

def Treal : Matrix (Fin n) (Fin n) ℝ := d.T.map fun z => (z : ℝ)
def wreal : Fin n → ℝ := fun i => (d.w i : ℝ)
def y : Fin n → ℝ := fun i => (solveQ d.K d.w i : ℝ)

def predictorQ : Fin n → ℚ :=
  -((d.T.transpose.map fun z => (z : ℚ)).mulVec (solveQ d.K d.w))

def predictor : Fin n → ℝ := fun i => (d.predictorQ i : ℝ)

def cost : ℝ := objective (d.penalty : ℝ) d.Treal d.wreal d.predictor

def residual : ℝ :=
  let v := d.wreal + d.Treal.mulVec d.predictor
  dotProduct v v / (d.penalty : ℝ)

theorem predictor_eq : d.predictor = -(d.Treal.transpose.mulVec d.y) := by
  funext i
  simp [predictor, predictorQ, Treal, y, Matrix.mulVec, dotProduct]

theorem cast_K : (d.K.map fun z => (z : ℝ)) = gram (d.penalty : ℝ) d.Treal := by
  ext i j
  simp only [K, gram, Treal, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases h : i = j <;> simp [h, smul_eq_mul]

theorem cast_det_pos (hc : 0 < d.penalty) :
    0 < (d.K.map fun z => (z : ℝ)).det := by
  rw [d.cast_K]
  exact gram_det_pos _ _ (by exact_mod_cast hc)

theorem det_pos (hc : 0 < d.penalty) : 0 < d.K.det :=
  (int_det_pos_iff d.K).mpr (d.cast_det_pos hc)

theorem solve (hc : 0 < d.penalty) :
    (d.K.map fun z => (z : ℝ)).mulVec d.y = d.wreal :=
  solveQ_spec d.K d.w (d.det_pos hc)

theorem normal_min (hc : 0 < d.penalty) :
    d.cost = dotProduct d.wreal d.y ∧
      ∀ p : Fin n → ℝ, d.cost ≤ objective (d.penalty : ℝ) d.Treal d.wreal p := by
  have h := d.solve hc
  rw [d.cast_K] at h
  have hm := objective_min (d.penalty : ℝ) d.Treal d.wreal d.y (by exact_mod_cast hc) h
  have he : d.cost = dotProduct d.wreal d.y := by
    unfold cost
    rw [d.predictor_eq]
    exact hm.1
  exact ⟨he, fun p => he.le.trans (hm.2 p)⟩

/-- In particular, a zero determinant is a failure of the strict inequality. -/
theorem determinant_pos_iff (l : ℕ) (hc : 0 < d.penalty) :
    0 < d.determinant l ↔ (l : ℝ) * d.cost < 1 := by
  rw [(d.normal_min hc).1]
  have h := rankOne_int_pos_iff d.K d.w d.y (l : ℤ) (d.solve hc) (d.cast_det_pos hc)
  rw [Int.cast_natCast] at h
  exact h

theorem cost_nonneg (hc : 0 < d.penalty) : 0 ≤ d.cost :=
  objective_nonneg (d.penalty : ℝ) d.Treal d.wreal d.predictor (by exact_mod_cast hc.le)

end Packet

def energy (a : ArrayRow) (n : ℕ) : ℝ := (pack (a n) n).cost

theorem pass_iff (a : ArrayRow) (n : ℕ) :
    Pass a n ↔ valid a n ∧ (ell n : ℝ) * energy a n < 1 := by
  constructor
  · rintro ⟨hv, hp⟩
    exact ⟨hv, ((pack (a n) n).determinant_pos_iff (ell n) (penalty_pos hv)).mp hp⟩
  · rintro ⟨hv, hp⟩
    exact ⟨hv, ((pack (a n) n).determinant_pos_iff (ell n) (penalty_pos hv)).mpr hp⟩

end UniversalRHTransfer.FixedLag
end
