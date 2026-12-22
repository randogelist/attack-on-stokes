import URHStrong.Spine.Arithmetic
import URHStrong.Spine.ChebBlock

/-!
The finite rational-node definition of Block implies an identity of real
polynomials by interpolation. Reflecting the designated factor preserves
the squared coefficient norm, as seen at the middle product coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong
open Polynomial Finset

namespace BlockProof

def vecP {m : ℕ} (v : Fin m → ℚ) : ℝ[X] :=
  ∑ i : Fin m, C (v i : ℝ) * X^i.val

theorem vecP_eval {m : ℕ} (v : Fin m → ℚ) (x : ℝ) :
    (vecP v).eval x = ∑ i : Fin m, (v i : ℝ) * x^i.val := by
  simp [vecP, eval_finsetSum]

private theorem vecP_rat {m : ℕ} (v : Fin m → ℚ) (x : ℚ) :
    (vecP v).eval (x : ℝ) = (poly v x : ℝ) := by
  rw [vecP_eval, poly]
  change _ = (Rat.castHom ℝ) (∑ i : Fin m, v i * x^i.val)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  <;> rfl

private theorem vecP_coeff {m : ℕ} (v : Fin m → ℚ) (j : Fin m) :
    (vecP v).coeff j.val = (v j : ℝ) := by
  rw [vecP, finsetSum_coeff, Finset.sum_eq_single j]
  · simp [coeff_C_mul_X_pow]
  · intro i _ hij
    rw [coeff_C_mul_X_pow, if_neg (show j.val ≠ i.val from fun he => hij (Fin.ext he.symm))]
  · simp

private theorem vecP_deg {m : ℕ} (v : Fin m → ℚ) : (vecP v).degree < (m : WithBot ℕ) :=
  degree_sum_fin_lt (fun i => (v i : ℝ))

private theorem vecP_natDeg {m : ℕ} (v : Fin m → ℚ) : (vecP v).natDegree ≤ m :=
  natDegree_le_of_degree_le (vecP_deg v).le

/-- All m tests are used. The empty quotient polynomial when h=m is allowed. -/
theorem interpolate {m h : ℕ} {mode : Bool} (v : Fin m → ℚ) (q : Fin (m-h) → ℚ)
    (hm : 0 < m)
    (hv : ∀ j : Fin m, poly v (j.val : ℚ) =
      (if mode then cheb h (4 * (j.val : ℚ) - 1) else (j.val : ℚ)^h) * poly q (j.val : ℚ)) :
    vecP v = factor mode h * vecP q := by
  have hinj : Function.Injective (fun j : Fin m => ((j.val : ℚ) : ℝ)) := by
    intro i j e
    change ((i.val : ℚ) : ℝ) = ((j.val : ℚ) : ℝ) at e
    rw [Rat.cast_inj, Nat.cast_inj] at e
    exact Fin.ext e
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hinj
  · intro i
    rw [vecP_rat, eval_mul, factor_at, vecP_rat, hv, Rat.cast_mul]
  · rw [Fintype.card_fin]
    apply max_lt
    · by_cases hz : vecP v = 0
      · simpa [hz] using hm
      · exact (natDegree_lt_iff_degree_lt hz).mpr (vecP_deg v)
    · by_cases hz : vecP q = 0
      · simpa [hz] using hm
      · have dq := (natDegree_lt_iff_degree_lt hz).mpr (vecP_deg q)
        have df := factor_deg mode h
        exact (natDegree_mul_le (p := factor mode h) (q := vecP q)).trans_lt (by omega)

private theorem middle (m : ℕ) (p : ℝ[X]) :
    (p * p.reflect m).coeff m = ∑ i ∈ range (m+1), (p.coeff i)^2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * (p.reflect m).coeff j) m]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [coeff_reflect, revAt_le (Nat.sub_le m i), show m - (m-i) = i by omega, sq]

private theorem vecP_energy {m : ℕ} (v : Fin m → ℚ) :
    (∑ i ∈ range (m+1), ((vecP v).coeff i)^2) = (energy v : ℝ) := by
  rw [Finset.sum_range_succ, coeff_eq_zero_of_degree_lt (vecP_deg v)]
  rw [Finset.sum_range (fun i => ((vecP v).coeff i)^2)]
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  change _ = (Rat.castHom ℝ) (∑ i : Fin m, (v i)^2)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecP_coeff, map_pow]
  <;> rfl

private theorem reflected_deg {h : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ h) :
    (p.reflect h).natDegree ≤ h :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

private theorem preserve {m h : ℕ} (hh : h ≤ m) (p q : ℝ[X])
    (hp : p.natDegree ≤ h) (hq : q.natDegree ≤ m-h) :
    (∑ i ∈ range (m+1), ((p.reflect h * q).coeff i)^2) =
      ∑ i ∈ range (m+1), ((p * q).coeff i)^2 := by
  have e₁ : (p * q).reflect m = p.reflect h * q.reflect (m-h) := by
    simpa only [Nat.add_sub_of_le hh] using reflect_mul p q hp hq
  have e₂ : (p.reflect h * q).reflect m = p * q.reflect (m-h) := by
    simpa only [Nat.add_sub_of_le hh, reflect_reflect] using
      reflect_mul (p.reflect h) q (reflected_deg hp) hq
  have e : p.reflect h * q * (p.reflect h * q).reflect m =
      p * q * (p * q).reflect m := by
    rw [e₂, e₁]
    ring
  rw [← middle, ← middle, e]

private theorem geom_bound (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    (∑ i ∈ range (m+1), (x^i)^2) ≤ (231 / 200 : ℝ)^2 := by
  have hx2 : x^2 ≤ (1/4 : ℝ) := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (by norm_num)
  calc
    _ ≤ ∑ i ∈ range (m+1), (1/4 : ℝ)^i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← pow_mul, Nat.mul_comm i 2, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg x) hx2 i
    _ ≤ _ := by
      have he := geom_sum_mul_neg (1/4 : ℝ) (m+1)
      have hp : (0 : ℝ) ≤ (1/4 : ℝ)^(m+1) := by positivity
      linarith only [he, hp]

private theorem eval_estimate {m : ℕ} (v : Fin m → ℚ) (p : ℝ[X])
    (hp : p.natDegree ≤ m)
    (he : (∑ i ∈ range (m+1), (p.coeff i)^2) = (energy v : ℝ))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |p.eval x| ≤ 231 / 200 * Real.sqrt (energy v : ℝ) := by
  have hv : 0 ≤ (energy v : ℝ) := by
    rw [← he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 ≤ 231 / 200 * Real.sqrt (energy v : ℝ) := by positivity
  refine (sq_le_sq₀ (abs_nonneg _) hpos).mp ?_
  rw [sq_abs, eval_eq_sum_range' (Nat.lt_succ_of_le hp) x, mul_pow, Real.sq_sqrt hv]
  calc
    _ ≤ (∑ i ∈ range (m+1), (p.coeff i)^2) * ∑ i ∈ range (m+1), (x^i)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (range (m+1)) p.coeff (fun i => x^i)
    _ ≤ _ := by
      rw [he, mul_comm (energy v : ℝ)]
      exact mul_le_mul_of_nonneg_right (geom_bound m x hx) hv

theorem block_estimate {m h : ℕ} (mode : Bool) (v : Fin m → ℚ)
    (hh : h ≤ m) (hv : Block mode h v) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |(vecP v).eval x| * (gain mode h : ℝ) ≤ 231 / 200 * Real.sqrt (energy v : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [vecP, energy]
  obtain ⟨q, hq⟩ := hv
  have ep := interpolate (h := h) (mode := mode) v q (Nat.pos_of_ne_zero hm) hq
  let p := factor mode h
  have hp : p.natDegree ≤ h := factor_deg mode h
  have hd : (p.reflect h * vecP q).natDegree ≤ m :=
    (natDegree_mul_le_of_le (reflected_deg hp) (vecP_natDeg q)).trans
      (Nat.add_sub_of_le hh).le
  have he : (∑ i ∈ range (m+1), ((p.reflect h * vecP q).coeff i)^2) = (energy v : ℝ) := by
    rw [preserve hh p (vecP q) hp (vecP_natDeg q)]
    change (∑ i ∈ range (m+1), ((factor mode h * vecP q).coeff i)^2) = _
    rw [← ep]
    exact vecP_energy v
  have hb : (gain mode h : ℝ) * |p.eval x| ≤ |(p.reflect h).eval x| :=
    factor_bound mode h x hx
  calc
    _ = ((gain mode h : ℝ) * |p.eval x|) * |(vecP q).eval x| := by
      rw [ep, eval_mul, abs_mul]
      dsimp only [p]
      ring
    _ ≤ |(p.reflect h * vecP q).eval x| := by
      rw [eval_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ ≤ _ := eval_estimate v _ hd he x hx

end BlockProof

theorem block_eval {m h : ℕ} (mode : Bool) (v : Fin m → ℚ) (hh : h ≤ m)
    (hv : Block mode h v) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |∑ i : Fin m, (v i : ℝ) * x^i.val| ≤
      231 / 200 * Real.sqrt (energy v : ℝ) / (gain mode h : ℝ) := by
  rw [le_div_iff₀ (BlockProof.gain_real_pos mode h), ← BlockProof.vecP_eval]
  exact BlockProof.block_estimate mode v hh hv x hx

end URHStrong
end
