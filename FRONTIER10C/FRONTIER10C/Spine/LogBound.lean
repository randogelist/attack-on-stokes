import FRONTIER10C.Spine.Place

/-! E07 by absolute logarithmic heights. The same number field contains all
evaluation points. The estimates use only the last allowed exponent. -/

set_option autoImplicit false
open Height
namespace FRONTIER10C
namespace LogBound
noncomputable section

def size (n : ℕ) : ℝ := (Nat.factorial (2 ^ n - 1) : ℝ)

theorem one_le_size (n : ℕ) : 1 ≤ size n := by
  unfold size
  exact_mod_cast (show 1 ≤ Nat.factorial (2 ^ n - 1) from Nat.factorial_pos _)

theorem double_size (n : ℕ) (hn : 1 ≤ n) : 2 * size n ≤ size (n+1) := by
  have hh : 2 ≤ (2 : ℕ)^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hn
  have ht : 2 ^ n ≤ (2 : ℕ)^(n+1)-1 := by rw [pow_succ]; omega
  have h : 2 * Nat.factorial (2 ^ n - 1) ≤ Nat.factorial (2 ^ (n+1) - 1) := by
    refine le_trans (Nat.mul_le_mul_right _ hh) ?_
    rw [← cutoff_factor]
    exact Nat.factorial_le ht
  unfold size
  exact_mod_cast h

theorem upper (w : Path) (n : ℕ) : (marker w n : ℝ) ≤ size (n+1) := by
  unfold size marker
  exact_mod_cast Nat.factorial_le (Nat.le_sub_one_of_lt (key_bounds w n).2)

variable {K : Type} [Field K] [NumberField K]
def cost (K : Type) [Field K] [NumberField K] : ℝ := (totalWeight K : ℝ) * Real.log 2

theorem cost_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ cost K :=
  mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le

theorem nat_height (K : Type) [Field K] [NumberField K] (m : ℕ) :
    logHeight₁ (m : K) ≤ (m : ℝ) * cost K := by
  induction m with
  | zero => simp [logHeight₁_zero]
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    refine (logHeight₁_add_le (m : K) 1).trans ?_
    rw [logHeight₁_one, add_zero]
    change cost K + logHeight₁ (m : K) ≤ ((m : ℝ) + 1) * cost K
    rw [add_mul, one_mul, add_comm (cost K)]
    exact add_le_add ih le_rfl

def partialValue (x : K) (i : Coord) (n : ℕ) : K :=
  ∑ l ∈ Finset.range (n-1), (marker i.1 (l+1) : K)^i.2 * x ^ marker i.1 (l+1)

def Small (y : ℕ → K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → logHeight₁ (y n) ≤ C * size n

theorem partial_small (x : K) (i : Coord) : Small (partialValue x i) := by
  let A := (i.2 : ℝ) * cost K + logHeight₁ x
  have h0 := cost_nonneg K
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (by positivity) h0) (zero_le_logHeight₁ _)
  let C := 2 * (cost K + A)
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (add_nonneg h0 hA)
  refine ⟨C, hc, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [partialValue, Nat.sub_self, Finset.range_zero, Finset.sum_empty, logHeight₁_zero]
    exact mul_nonneg hc (le_trans zero_le_one (one_le_size 1))
  | succ n hn ih =>
    let m := marker i.1 n
    have hstep : partialValue x i (n+1) = partialValue x i n + (m : K)^i.2 * x^m := by
      let f (l : ℕ) := (marker i.1 (l+1) : K)^i.2 * x ^ marker i.1 (l+1)
      have hh := Finset.sum_range_succ f (n-1)
      rw [Nat.sub_add_cancel hn] at hh
      simpa only [partialValue, Nat.add_sub_cancel, f, Nat.sub_add_cancel hn, m] using hh
    have hterm : logHeight₁ ((m : K)^i.2 * x^m) ≤ A * size (n+1) := by
      refine (logHeight₁_mul_le _ _).trans ?_
      rw [logHeight₁_pow, logHeight₁_pow]
      calc
        _ ≤ (i.2 : ℝ) * ((m : ℝ) * cost K) + m * logHeight₁ x :=
          add_le_add (mul_le_mul_of_nonneg_left (nat_height K m) (by positivity)) le_rfl
        _ = A * (m : ℝ) := by unfold A; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (upper i.1 n) hA
    rw [hstep]
    refine (logHeight₁_add_le _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (one_le_size (n+1)) h0
    have h2 := mul_le_mul_of_nonneg_left (double_size n hn) hc
    change cost K + _ + _ ≤ _
    unfold C at ih h2 ⊢
    linarith only [ih, hterm, h1, h2]

theorem poly_small {s : ℕ} (x : Fin s → K) (u : Fin s → Coord)
    (P : MvPolynomial (Fin s) ℚ) :
    Small (fun n => MvPolynomial.aeval (fun i => partialValue (x i) (u i) n) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact ⟨_, zero_le_logHeight₁ (algebraMap ℚ K a),
      fun n _ => le_mul_of_one_le_right (zero_le_logHeight₁ _) (one_le_size n)⟩
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    have hc := cost_nonneg K
    refine ⟨cost K + A + B, by positivity, fun n hn => ?_⟩
    change logHeight₁ (MvPolynomial.aeval (fun j => partialValue (x j) (u j) n)
      (p + q)) ≤ (cost K + A + B) * size n
    rw [map_add, add_mul, add_mul]
    exact (logHeight₁_add_le _ _).trans (add_le_add
      (add_le_add (le_mul_of_one_le_right hc (one_le_size n)) (hp n hn)) (hq n hn))
  | mul_X p i hp =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hb⟩ := partial_small (x i) (u i)
    refine ⟨A+B, by positivity, fun n hn => ?_⟩
    change logHeight₁ (MvPolynomial.aeval (fun j => partialValue (x j) (u j) n)
      (p * MvPolynomial.X i)) ≤ (A + B) * size n
    rw [map_mul, MvPolynomial.aeval_X, add_mul]
    exact (logHeight₁_mul_le _ _).trans (add_le_add (hp n hn) (hb n hn))

theorem lower : PrefixLowerBound := by
  intro s P u t
  obtain ⟨K, hK, hN, f, x, hx⟩ := finite_points s t
  letI : Field K := hK
  letI : NumberField K := hN
  let y (n : ℕ) := MvPolynomial.aeval (fun i => partialValue (x i) (u i) n) P
  obtain ⟨C,hC,h⟩ := poly_small x u P
  refine ⟨C+1, by linarith, fun n hn => ?_⟩
  have he : f (y n) = MvPolynomial.aeval
      (fun i => prefixValue n (t i).val (u i)) P := by
    unfold y
    rw [MvPolynomial.comp_aeval_apply]
    simp only [partialValue, prefixValue, scale, map_sum, map_mul, map_pow, map_natCast, hx]
  change MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P ≠ 0 → _
  intro hv
  have hy : y n ≠ 0 := by
    intro hz
    exact hv (he.symm.trans ((congrArg f hz).trans (map_zero f)))
  change Real.exp (-(C+1) * size n) ≤ |MvPolynomial.aeval
    (fun i => prefixValue n (t i).val (u i)) P|
  rw [← he]
  refine le_trans (Real.exp_monotone ?_) (arch_lower K f (y n) hy)
  have hc : logHeight₁ (y n) ≤ C * size n := h n hn
  linarith [one_le_size n]

end
end LogBound
end FRONTIER10C
