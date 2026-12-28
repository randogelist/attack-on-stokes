import CanonicalURH.M149Transfer.Spine.Kernel

/-! The operator of (175) on the coefficient space of (77).
Slot k corresponds to the positive paper index j = k+1.
The inverse is constructed as the inverse of a linear equivalence. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open scoped ComplexConjugate

def penalty176 (L : ℕ) : ℝ := 1 / (2 * (18 : ℝ)^(2*L))

theorem penalty176_pos (L : ℕ) : 0 < penalty176 L := by
  unfold penalty176
  positivity

def factor176 (k : ℕ) : ℝ := ((k : ℝ)+1)^2

theorem factor176_pos (k : ℕ) : 0 < factor176 k := by
  unfold factor176
  positivity

variable {L : ℕ}

def inner176 (q p : Coeff L) : ℂ := ∑ i, conj (q i) * p i

def column176 (L : ℕ) (z : ℂ) : Coeff L := fun i => conj (z ^ (i : ℕ))

theorem inner176_swap (q p : Coeff L) :
    inner176 q p = conj (inner176 p q) := by
  simp [inner176, map_sum, mul_comm]

theorem column176_eval (q : Coeff L) (z : ℂ) :
    inner176 (column176 L z) q = peval q z := by
  simp [inner176, column176, peval, mul_comm]

private theorem inner176_sub_left (q r p : Coeff L) :
    inner176 (q-r) p = inner176 q p - inner176 r p := by
  simp only [inner176, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem inner176_sub_right (q r p : Coeff L) :
    inner176 q (r-p) = inner176 q r - inner176 q p := by
  simp only [inner176, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem norm176 (z : ℂ) : conj z * z = (↑(‖z‖^2) : ℂ) := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem mass176_zero {q : Coeff L} (h : mass q ≤ 0) : q = 0 := by
  funext i
  have hi : ‖q i‖^2 ≤ mass q :=
    Finset.single_le_sum (f := fun a => ‖q a‖^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  change q i = 0
  by_contra hn
  exact (not_le_of_gt (pow_pos (norm_pos_iff.mpr hn) 2)) (hi.trans h)

namespace Blocks
variable (B : Blocks L)

def cost176 (k : ℕ) (q : Coeff L) : ℝ :=
  penalty176 L * mass q + factor176 k * B.slice k q

theorem penalty_le176 (k : ℕ) (q : Coeff L) :
    penalty176 L * mass q ≤ B.cost176 k q :=
  le_add_of_nonneg_right (mul_nonneg (factor176_pos k).le (B.slice_nonneg k q))

theorem term_le176 (k : ℕ) (q : Coeff L) :
    factor176 k * B.slice k q ≤ B.cost176 k q :=
  le_add_of_nonneg_left (mul_nonneg (penalty176_pos L).le (mass_nonneg q))

theorem cost176_nonneg (k : ℕ) (q : Coeff L) : 0 ≤ B.cost176 k q :=
  (mul_nonneg (penalty176_pos L).le (mass_nonneg q)).trans (B.penalty_le176 k q)

theorem cost176_scale (k : ℕ) (a : ℂ) (q : Coeff L) :
    B.cost176 k (scale a q) = ‖a‖^2 * B.cost176 k q := by
  simp only [cost176, mass_scale, slice_scale]
  ring

def mode176 (k : ℕ) (q : Coeff L) (t : Fin 80)
    (r : Fin (32 * 2^(k+1) + 1)) : ℂ := ∑ i, q i * B.leg k t r i

def den176 {n : ℕ} (r : Fin n) : ℝ := 4 * (2 * ((r : ℕ) : ℝ) + 1)

/-- The regularized Gram operator acting on a coefficient column. -/
def operator176 (k : ℕ) : Coeff L →ₗ[ℂ] Coeff L where
  toFun q i := (penalty176 L : ℂ) * q i + (factor176 k : ℂ) *
    ∑ t, ∑ r, conj (B.leg k t r i) * B.mode176 k q t r / (den176 r : ℂ)
  map_add' q p := by
    funext i
    simp only [mode176, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, add_div]
    ring
  map_smul' a q := by
    funext i
    have hs (t : Fin 80) (r : Fin (32 * 2^(k+1) + 1)) :
        B.mode176 k (a • q) t r = a * B.mode176 k q t r := by
      simp only [mode176, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hs, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro r _
      ring

private theorem pairing176 (k : ℕ) (q p : Coeff L) :
    inner176 q (B.operator176 k p) =
      (penalty176 L : ℂ) * inner176 q p + (factor176 k : ℂ) *
        ∑ t, ∑ r, conj (B.mode176 k q t r) * B.mode176 k p t r / (den176 r : ℂ) := by
  change (∑ i, conj (q i) * ((penalty176 L : ℂ) * p i + (factor176 k : ℂ) *
      ∑ t, ∑ r, conj (B.leg k t r i) * B.mode176 k p t r / (den176 r : ℂ))) = _
  simp only [mul_add, Finset.sum_add_distrib, inner176, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have hmode : conj (B.mode176 k q t r) =
        ∑ i, conj (q i) * conj (B.leg k t r i) := by
      simp only [mode176, map_sum, map_mul]
    rw [hmode, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem hermitian176 (k : ℕ) (q p : Coeff L) :
    inner176 q (B.operator176 k p) = conj (inner176 p (B.operator176 k q)) := by
  rw [B.pairing176, B.pairing176, inner176_swap q p]
  simp [map_sum, mul_comm]

theorem quadratic176 (k : ℕ) (q : Coeff L) :
    inner176 q (B.operator176 k q) = (B.cost176 k q : ℂ) := by
  rw [B.pairing176]
  simp only [inner176, norm176, cost176, mass, slice, mode176, den176, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div]

theorem operator176_injective (k : ℕ) : Function.Injective (B.operator176 k) := by
  intro p q he
  have hz : B.operator176 k (p-q) = 0 := by rw [map_sub, he, sub_self]
  have hzero : B.cost176 k (p-q) = 0 := by
    apply Complex.ofReal_injective
    rw [← B.quadratic176, hz]
    simp [inner176]
  have hm := B.penalty_le176 k (p-q)
  rw [hzero] at hm
  apply sub_eq_zero.mp
  apply mass176_zero
  by_contra! h
  exact (not_le_of_gt (mul_pos (penalty176_pos L) h)) hm

def equiv176 (k : ℕ) : Coeff L ≃ₗ[ℂ] Coeff L :=
  LinearEquiv.ofBijective (B.operator176 k)
    ⟨B.operator176_injective k,
      LinearMap.injective_iff_surjective.mp (B.operator176_injective k)⟩

def solve176 (k : ℕ) (z : ℂ) : Coeff L :=
  (B.equiv176 k).symm (column176 L z)

theorem apply_solve176 (k : ℕ) (z : ℂ) :
    B.operator176 k (B.solve176 k z) = column176 L z :=
  (B.equiv176 k).apply_symm_apply _

/-- This is v* A⁻¹ v, evaluated by the exact linear solve. -/
def kernel176 (k : ℕ) (z : ℂ) : ℝ :=
  (inner176 (column176 L z) (B.solve176 k z)).re

theorem peval_solve176 (k : ℕ) (z : ℂ) :
    peval (B.solve176 k z) z = (B.cost176 k (B.solve176 k z) : ℂ) := by
  rw [← column176_eval, inner176_swap, ← B.apply_solve176 k z, B.quadratic176]
  simp

theorem kernel176_eq (k : ℕ) (z : ℂ) :
    B.kernel176 k z = B.cost176 k (B.solve176 k z) := by
  rw [kernel176, column176_eval, B.peval_solve176, Complex.ofReal_re]

theorem kernel176_pos (k : ℕ) (z : ℂ) : 0 < B.kernel176 k z := by
  rw [B.kernel176_eq]
  have hs : B.solve176 k z ≠ 0 := by
    intro h
    have hh := B.apply_solve176 k z
    rw [h, map_zero] at hh
    have h0 := congrFun hh (0 : Fin (L+1))
    simp [column176] at h0
  have hm : 0 < mass (B.solve176 k z) := lt_of_not_ge (fun h => hs (mass176_zero h))
  exact (mul_pos (penalty176_pos L) hm).trans_le (B.penalty_le176 _ _)

/-- Completing the square at the inverse column, with unit evaluation. -/
theorem one_le_kernel_cost176 (k : ℕ) (z : ℂ) (q : Coeff L) (hq : peval q z = 1) :
    1 ≤ B.kernel176 k z * B.cost176 k q := by
  let K := B.kernel176 k z
  let p := scale (K : ℂ) q
  let u := B.solve176 k z
  have hk : 0 < K := B.kernel176_pos k z
  have hcross : inner176 u (B.operator176 k p) = (K : ℂ) := by
    rw [B.hermitian176, show B.operator176 k u = column176 L z from B.apply_solve176 k z,
      ← inner176_swap, column176_eval]
    simp [p,peval_scale,hq]
  have hcross' : inner176 p (B.operator176 k u) = (K : ℂ) := by
    rw [B.hermitian176, hcross]
    simp
  have hsub : B.cost176 k (p-u) = B.cost176 k p - K := by
    apply Complex.ofReal_injective
    rw [← B.quadratic176, map_sub, inner176_sub_left, inner176_sub_right,
      inner176_sub_right, hcross, hcross', B.quadratic176, B.quadratic176,
      show B.cost176 k u = K from (B.kernel176_eq k z).symm, Complex.ofReal_sub]
    ring
  have hp := B.cost176_nonneg k (p-u)
  rw [hsub, sub_nonneg] at hp
  dsimp only [p] at hp
  rw [B.cost176_scale, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at hp
  change 1 ≤ K * B.cost176 k q
  by_contra! hbad
  have hlt := mul_lt_mul_of_pos_left hbad hk
  rw [← mul_assoc, ← sq, mul_one] at hlt
  exact (not_le_of_gt hlt) hp

/-- The normalized optimum in (178), defined for every grid point. -/
def vector176 (k : ℕ) (z : ℂ) : Coeff L :=
  scale (B.kernel176 k z : ℂ)⁻¹ (B.solve176 k z)

theorem vector176_eval (k : ℕ) (z : ℂ) :
    peval (B.vector176 k z) z = 1 := by
  rw [vector176, peval_scale, B.peval_solve176, ← B.kernel176_eq]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (B.kernel176_pos k z).ne')

theorem vector176_cost (k : ℕ) (z : ℂ) :
    B.cost176 k (B.vector176 k z) = 1 / B.kernel176 k z := by
  have hk := B.kernel176_pos k z
  rw [vector176, B.cost176_scale, ← B.kernel176_eq, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hk]
  field_simp <;> ring

theorem eval_kernel176 (k : ℕ) (q : Coeff L) (z : ℂ) :
    ‖peval q z‖^2 ≤ B.kernel176 k z * B.cost176 k q := by
  by_cases h : peval q z = 0
  · rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (B.kernel176_pos k z).le (B.cost176_nonneg k q)
  have he : peval (scale (peval q z)⁻¹ q) z = 1 := by
    rw [peval_scale, inv_mul_cancel₀ h]
  have hn : ‖peval q z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have hp := B.one_le_kernel_cost176 k z _ he
  rw [B.cost176_scale, norm_inv, inv_pow, mul_left_comm] at hp
  calc
    _ = ‖peval q z‖^2 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end Blocks
end UniversalRHTransfer
end
