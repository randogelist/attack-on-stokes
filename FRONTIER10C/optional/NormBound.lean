import FRONTIER10C.Spine.Truncation

/-!
A denominator and archimedean bound, both exponential in the last
permitted degree, are stable under polynomial operations. The product
of the conjugates of the cleared value is a nonzero integer.
-/

set_option autoImplicit false
open scoped Classical
open nonZeroDivisors

namespace FRONTIER10C
namespace NormBound
noncomputable section

def B (n : ℕ) := Nat.factorial (2 ^ n - 1)

theorem B_pos (n : ℕ) : 0 < B n := Nat.factorial_pos _

private theorem le_two_pow (n : ℕ) : n < (2 : ℕ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem le_B {n d : ℕ} (h : d ∈ Finset.range (n-1)) (w : Path) :
    marker w (d+1) ≤ B n := by
  have hd := Finset.mem_range.mp h
  have hu := (key_bounds w (d+1)).2
  have hp : (2 : ℕ) ^ (d+1+1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.factorial_le (show key w (d+1) ≤ 2 ^ n - 1 by omega)

private theorem count_le (n : ℕ) : ((n-1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B n := by
  have h := le_two_pow n
  have hb : n-1 ≤ B n := le_trans (by omega) (Nat.self_le_factorial (2 ^ n - 1))
  exact_mod_cast hb.trans (le_two_pow (B n)).le

variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]

private theorem clear_one (x : K) :
    ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : K) * x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨d, hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization ℤ⁰ x hx
  refine ⟨d.val, nonZeroDivisors.coe_ne_zero d, ?_⟩
  simpa only [Submonoid.smul_def, zsmul_eq_mul] using hd

private theorem bound_one (x : K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun σ : K →ₐ[ℚ] ℂ => ‖σ x‖)).bddAbove
  exact ⟨max 1 r, le_max_left _ _, fun σ => le_trans (hr ⟨σ,rfl⟩) (le_max_right _ _)⟩

def Controlled (y : ℕ → K) : Prop :=
  ∃ (d : ℤ) (R : ℝ), d ≠ 0 ∧ 1 ≤ R ∧
    ∀ n : ℕ, IsIntegral ℤ ((d : K) ^ B n * y n) ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (y n)‖ ≤ R ^ B n

theorem const (x : K) : Controlled (fun _ => x) := by
  obtain ⟨d, hd, hi⟩ := clear_one x
  obtain ⟨R, hR, h⟩ := bound_one x
  refine ⟨d, R, hd, hR, fun n => ⟨?_, fun σ => (h σ).trans ?_⟩⟩
  · have hB : B n - 1 + 1 = B n := Nat.sub_add_cancel (B_pos n)
    have h' := ((show IsIntegral ℤ (d : K) from isIntegral_intCast d).pow (B n-1)).mul hi
    rw [← mul_assoc, ← pow_succ, hB] at h'
    exact h'
  · simpa only [pow_one] using pow_le_pow_right₀ hR (show 1 ≤ B n from B_pos n)

theorem Controlled.add {x y : ℕ → K} (hx : Controlled x) (hy : Controlled y) :
    Controlled (fun n => x n + y n) := by
  obtain ⟨d, R, hd, hR, hx⟩ := hx
  obtain ⟨e, S, he, hS, hy⟩ := hy
  let T := max R S
  have hT : 1 ≤ T := hR.trans (le_max_left _ _)
  refine ⟨d*e, 2*T, mul_ne_zero hd he, by linarith, fun n => ⟨?_, ?_⟩⟩
  · rw [Int.cast_mul, mul_pow]
    have h1 := (hx n).1.mul ((show IsIntegral ℤ (e : K) from isIntegral_intCast e).pow (B n))
    have h2 := (hy n).1.mul ((show IsIntegral ℤ (d : K) from isIntegral_intCast d).pow (B n))
    convert h1.add h2 using 1
    ring
  · intro σ
    rw [map_add, mul_pow]
    have hx' := ((hx n).2 σ).trans (pow_le_pow_left₀ (by linarith) (show R ≤ T from le_max_left _ _) (B n))
    have hy' := ((hy n).2 σ).trans (pow_le_pow_left₀ (by linarith) (show S ≤ T from le_max_right _ _) (B n))
    have h2 : (2 : ℝ) ≤ 2 ^ B n := by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show 1 ≤ B n from B_pos n)
    calc
      _ ≤ T ^ B n + T ^ B n := (norm_add_le _ _).trans (add_le_add hx' hy')
      _ = 2 * T ^ B n := (two_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)

theorem Controlled.mul {x y : ℕ → K} (hx : Controlled x) (hy : Controlled y) :
    Controlled (fun n => x n * y n) := by
  obtain ⟨d, R, hd, hR, hx⟩ := hx
  obtain ⟨e, S, he, hS, hy⟩ := hy
  refine ⟨d*e, R*S, mul_ne_zero hd he, one_le_mul_of_one_le_of_one_le hR hS,
    fun n => ⟨?_, ?_⟩⟩
  · rw [Int.cast_mul, mul_pow]
    convert (hx n).1.mul (hy n).1 using 1
    ring
  · intro σ
    rw [map_mul, norm_mul, mul_pow]
    exact mul_le_mul ((hx n).2 σ) ((hy n).2 σ) (norm_nonneg _) (pow_nonneg (by linarith) _)

def trunc (x : K) (u : Coord) (n : ℕ) : K :=
  ∑ l ∈ Finset.range (n-1), (marker u.1 (l+1) : K) ^ u.2 * x ^ marker u.1 (l+1)

theorem controlled_trunc (x : K) (u : Coord) : Controlled (trunc x u) := by
  obtain ⟨d, hd, hi⟩ := clear_one x
  obtain ⟨R, hR, h⟩ := bound_one x
  have hR0 : 0 < R := by linarith
  refine ⟨d, 2 * (2 ^ u.2 * R), hd, ?_, fun n => ⟨?_, ?_⟩⟩
  · exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR)
  · unfold trunc
    rw [Finset.mul_sum]
    apply IsIntegral.sum
    intro l hl
    let m := marker u.1 (l+1)
    have hm : m ≤ B n := le_B hl u.1
    have hc : IsIntegral ℤ (m : K) := isIntegral_natCast _
    have hd' : IsIntegral ℤ (d : K) := isIntegral_intCast _
    have h' := ((hc.pow u.2).mul (hd'.pow (B n - m))).mul (hi.pow m)
    have he : (d : K) ^ (B n - m) * (d : K) ^ m = (d : K) ^ B n := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    change IsIntegral ℤ ((d : K) ^ B n * ((m : K) ^ u.2 * x ^ m))
    rw [← he]
    convert h' using 1
    ring
  · intro σ
    unfold trunc
    rw [map_sum]
    let T := (2 : ℝ) ^ u.2 * R
    calc
      _ ≤ ∑ l ∈ Finset.range (n-1), ‖σ ((marker u.1 (l+1) : K) ^ u.2 *
          x ^ marker u.1 (l+1))‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.range (n-1), T ^ B n := by
        apply Finset.sum_le_sum
        intro l hl
        let m := marker u.1 (l+1)
        have hm : m ≤ B n := le_B hl u.1
        have hm' : (m : ℝ) ≤ (2 : ℝ) ^ B n := by
          exact_mod_cast hm.trans (le_two_pow (B n)).le
        change ‖σ ((m : K) ^ u.2 * x ^ m)‖ ≤ ((2 : ℝ) ^ u.2 * R) ^ B n
        rw [map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow,
          Complex.norm_natCast, mul_pow, ← pow_mul, Nat.mul_comm u.2, pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm' _)
          ((pow_le_pow_left₀ (norm_nonneg _) (h σ) _).trans (pow_le_pow_right₀ hR hm))
          (by positivity) (by positivity)
      _ = ((n-1 : ℕ) : ℝ) * T ^ B n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 ^ B n * T ^ B n := mul_le_mul_of_nonneg_right (count_le n) (by unfold T; positivity)
      _ = _ := (mul_pow (2 : ℝ) T (B n)).symm

theorem controlled_eval {s : ℕ} (x : Fin s → K) (u : Fin s → Coord)
    (P : MvPolynomial (Fin s) ℚ) :
    Controlled (fun n => MvPolynomial.aeval (fun i => trunc (x i) (u i) n) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (controlled_trunc _ _)

private theorem int_bound {z : ℤ} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have hp := abs_pos.mpr hz
  rw [Complex.norm_intCast]
  exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)

private theorem norm_bound {x : K} (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
  have hN : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact hN hz.symm
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ x, ← hz]
  simpa using int_bound hz0

theorem Controlled.lower {y : ℕ → K} (hy : Controlled y) (τ : K →ₐ[ℚ] ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, y n ≠ 0 → Real.exp (-C * B n) ≤ ‖τ (y n)‖ := by
  obtain ⟨d, R, hd, hR, h⟩ := hy
  let S := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase τ
  let D := ‖(d : ℂ)‖
  let A := D * (D * R) ^ S.card
  have hD : 1 ≤ D := int_bound hd
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD hR))
  have hA0 : 0 < A := by linarith
  refine ⟨Real.log A + 1, by linarith [Real.log_nonneg hA], fun n hn => ?_⟩
  let x := (d : K) ^ B n * y n
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
  have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero _ hdK) hn
  have he (σ : K →ₐ[ℚ] ℂ) : ‖σ x‖ = D ^ B n * ‖σ (y n)‖ := by
    unfold x D
    rw [map_mul, map_pow, map_intCast, norm_mul, norm_pow]
  have hprod : (∏ σ ∈ S, ‖σ x‖) ≤ ((D*R) ^ B n) ^ S.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
    intro σ _
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_left ((h n).2 σ) (pow_nonneg (norm_nonneg _) _)
  have he' : 1 ≤ ‖τ (y n)‖ * A ^ B n := by
    calc
      _ ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := norm_bound (h n).1 hx
      _ = ‖τ x‖ * ∏ σ ∈ S, ‖σ x‖ :=
        (Finset.mul_prod_erase _ (fun σ => ‖σ x‖) (Finset.mem_univ τ)).symm
      _ ≤ ‖τ x‖ * ((D*R) ^ B n) ^ S.card := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = _ := by
        rw [he, ← pow_mul, Nat.mul_comm (B n) S.card, pow_mul]
        unfold A
        rw [mul_pow]
        ring
  calc
    _ ≤ Real.exp (-(B n : ℝ) * Real.log A) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) (B n)]
    _ = 1 / A ^ B n := by
      rw [neg_mul, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos hA0 _), one_div]
    _ ≤ _ := (div_le_iff₀ (pow_pos hA0 _)).mpr he'

private def complexInclusion : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with commutes' := by intro q; simp }

theorem prefix_lower_bound : PrefixLowerBound := by
  intro s P u t
  let T := Set.range (fun i => (t i).val)
  let L := IntermediateField.adjoin ℚ T
  haveI : Finite T := (Set.finite_range (fun i => (t i).val)).to_subtype
  haveI : FiniteDimensional ℚ L := by
    refine IntermediateField.finiteDimensional_adjoin (S := T) ?_
    rintro _ ⟨i, rfl⟩
    exact (t i).property.2.2.isIntegral
  let x : Fin s → L := fun i =>
    ⟨(t i).val, IntermediateField.subset_adjoin ℚ T (show (t i).val ∈ T from ⟨i,rfl⟩)⟩
  let y (n : ℕ) := MvPolynomial.aeval (fun i => trunc (x i) (u i) n) P
  have hy : Controlled y := controlled_eval x u P
  obtain ⟨C, hC, h⟩ := hy.lower (complexInclusion.comp L.val)
  refine ⟨C, hC, fun n _ => ?_⟩
  have hx (i : Fin s) : L.val (trunc (x i) (u i) n) = prefixValue n (t i).val (u i) := by
    unfold trunc prefixValue scale
    simp only [map_sum, map_mul, map_pow, map_natCast] <;> rfl
  have he : L.val (y n) = MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P := by
    unfold y
    rw [MvPolynomial.comp_aeval_apply]
    simp only [hx]
  change MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P ≠ 0 → _
  intro hn
  have hy0 : y n ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hn he.symm
  have hh := h n hy0
  change Real.exp (-C * B n) ≤ ‖(L.val (y n) : ℂ)‖ at hh
  rw [Complex.norm_real, Real.norm_eq_abs, he] at hh
  exact hh

theorem height_E07 : E07 := e07_iff_lower_bound.mpr prefix_lower_bound

end
end NormBound
end FRONTIER10C
