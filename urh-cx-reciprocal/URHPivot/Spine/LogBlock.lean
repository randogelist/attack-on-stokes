import URHPivot.Spine.LogError
import URHPivot.Spine.Pole
import URHPivot.Spine.HarmonicLower
import URHPivot.Spine.Window
import URHPivot.Spine.Pairs

/-! A logarithmic prefix and at most one pole constraint. -/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

private def logDepth (c : Code) (n : ℕ) : ℕ :=
  (1 + c.bias * (6 + n)) * (n)^3

private theorem logDepth_error (c : Code) (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    |(c.bias:ℚ)*URHConditional.harmonic (6+i) - (c.bias:ℚ)*approxH (logDepth c n) i| ≤
      1 / (n:ℚ)^3 := by
  have hn0 : 0 < n := by omega
  have hd : 0 < logDepth c n := by unfold logDepth; positivity
  have hq : (i:ℚ) ≤ (n:ℚ) := by exact_mod_cast hi.le
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (approxH_err _ _ hd) (Nat.cast_nonneg c.bias)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  unfold logDepth
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left (show 6 + (i:ℚ) ≤ 6 + (n:ℚ) by linarith only [hq]) (Nat.cast_nonneg c.bias)).trans
    (le_add_of_nonneg_left (by norm_num))


private theorem log_model {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℚ)
    (b p : ℚ) (hp : 0 ≤ p) (hb : 6*p ≤ b) (N : ℕ) (hn : 1 ≤ N)
    (hz : p * (∑ i, v i / (5 + (a i:ℚ))) = 0) :
    0 ≤ form (fun i j => ((b*approxH N (a i) + p/(5+(a i:ℚ))) +
      (b*approxH N (a j) + p/(5+(a j:ℚ)))) / (11+(a i:ℚ)+(a j:ℚ))) v := by
  let C : MatQ n := fun i j => 1 / (11+(a i:ℚ)+(a j:ℚ))
  let H : MatQ n := fun i j => (approxH N (a i) + approxH N (a j)) / (11+(a i:ℚ)+(a j:ℚ))
  let P : MatQ n := fun i j => (p/(5+(a i:ℚ)) + p/(5+(a j:ℚ))) / (11+(a i:ℚ)+(a j:ℚ))
  have eq : form (fun i j => ((b*approxH N (a i) + p/(5+(a i:ℚ))) +
      (b*approxH N (a j) + p/(5+(a j:ℚ)))) / (11+(a i:ℚ)+(a j:ℚ))) v =
      b * form H v + form P v := by
    unfold form
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [H,P]
    ring
  rw [eq]
  have cpos : 0 ≤ form C v := cauchy_psd a v
  have hh : (2/3:ℚ) * form C v ≤ form H v := harmonic_lower a v N hn
  have hl : -(4*p) * form C v ≤ form P v := pole_lower a v p hp hz
  have hb' : 0 ≤ b := by linarith
  linarith only [mul_le_mul_of_nonneg_left hh hb', mul_le_mul_of_nonneg_right hb cpos, hl]

/-- Only one equation remains on the high coordinates, and it vanishes
identically for a pole-free row. -/
def LogPositive (c : Code) : Prop :=
  ∀ m k : ℕ, 2 ≤ m → 2*m^4 ≤ 2^(5+k) →
    ∀ v : Fin (m-k) → ℚ, v ≠ 0 →
    (c.pole:ℚ) * (∑ i, v i / (5 + ((k+i.val:ℕ):ℚ))) = 0 →
    0 < form (fun i j => grid c m (k+i.val) (k+j.val)) v

theorem log_positive (c : Code) (hb : 6*c.pole ≤ c.bias)
    (bound : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, 2 ≤ r → r ≤ m →
      |c.digit m r| ≤ 2 * (m:ℤ)^4 * (r:ℤ)) : LogPositive c := by
  intro m k hm hk v hv hz
  let a (i : Fin (m-k)) := k + i.val
  let N := logDepth c m
  let t (i : Fin (m-k)) := (c.bias:ℚ) * approxH N (a i) + (c.pole:ℚ)/(5+(a i:ℚ))
  let e (i : Fin (m-k)) := sample c m (a i) - t i
  have hm0 : 0 < m := by omega
  have mp : (0:ℚ) < m := by positivity
  have hN : 1 ≤ N := by
    change 0 < N
    unfold N logDepth
    positivity
  have he (i : Fin (m-k)) : |e i| ≤ 3 / (m:ℚ)^3 := by
    have hi : a i < m := by dsimp [a]; omega
    have hpow : 2*m^4 ≤ 2^(5+a i) :=
      hk.trans (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by dsimp [a]; omega))
    have eq : e i =
        (sample c m (a i) - ((c.bias:ℚ)*URHConditional.harmonic (6+a i) +
          (c.pole:ℚ)/(5+(a i:ℚ)))) +
        ((c.bias:ℚ)*URHConditional.harmonic (6+a i) - (c.bias:ℚ)*approxH N (a i)) := by
      unfold e t
      ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (log_error c m _ hm hpow (bound m hm))
      (logDepth_error c m _ hm hi)).trans ?_
    exact le_of_eq (by ring)
  let R : MatQ (m-k) := fun i j => (e i + e j)/(11+(a i:ℚ)+(a j:ℚ))
  let T : MatQ (m-k) := fun i j => (t i + t j)/(11+(a i:ℚ)+(a j:ℚ))
  let W : MatQ (m-k) := fun i j => R i j + if i = j then ((m:ℚ)⁻¹)^2 else 0

  have hW : Positive W := by
    refine window_guard R (6 / (11*(m:ℚ)^3)) _ (by positivity) ?_ ?_
    · have hdim : ((m-k:ℕ):ℚ) ≤ (m:ℚ) := by exact_mod_cast Nat.sub_le m k
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdim (by positivity)) ?_
      rw [inv_pow]
      field_simp <;> nlinarith
    · intro i j
      dsimp only [R]
      rw [abs_div, abs_of_pos (by positivity : 0 < 11+(a i:ℚ)+(a j:ℚ))]
      have d : 11 ≤ 11 + (a i:ℚ) + (a j:ℚ) := by
        linarith only [show (0:ℚ) ≤ a i by positivity, show (0:ℚ) ≤ a j by positivity]
      refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) d).trans ?_
      refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (he i) (he j)))
        (by norm_num : (0:ℚ) ≤ 11)).trans ?_
      exact le_of_eq (by field_simp <;> ring)
  have ht : 0 ≤ form T v := log_model a v (c.bias:ℚ) (c.pole:ℚ) (by positivity)
    (by exact_mod_cast hb) N hN hz
  have heq : (fun i j : Fin (m-k) => grid c m (k+i.val) (k+j.val)) =
      (fun i j => T i j + W i j) := by
    funext i j
    have eij : k + i.val = k + j.val ↔ i = j :=
      ⟨fun h => Fin.ext (Nat.add_left_cancel h), fun h => by rw [h]⟩
    unfold grid
    simp only [eij]
    dsimp only [T, W, R, e, a]
    ring
  rw [heq, window_add T W v]
  exact add_pos_of_nonneg_of_pos ht (hW v hv)

theorem row_log (e : Row) (hb : 6*e.pole ≤ e.bias)
    (bound : ∀ a : ℕ, 2 ≤ a → |e.coeff a| ≤ (a:ℝ)) : LogPositive e.code :=
  log_positive e.code hb (fun m hm => PairError.digit_bound_one e m hm bound)

private theorem vm_log_bound (a : ℕ) (ha : 2 ≤ a) :
    ArithmeticFunction.vonMangoldt a ≤ (a : ℝ) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))

theorem zeta_log : LogPositive zeta.code := by
  refine row_log zeta (by change (6 : ℕ) ≤ 60; decide) ?_
  intro a ha
  change |ArithmeticFunction.vonMangoldt a| ≤ (a : ℝ)
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact vm_log_bound a ha

theorem character_log (D : PrimitiveDirichletFactor) :
    LogPositive (dirichlet D).code := by
  letI : NeZero D.modulus := D.nonzero
  refine row_log (dirichlet D) ?_ ?_
  · change 6 * (if D.modulus = 1 then 1 else 0 : ℕ) ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
    split <;> omega
  · intro a ha
    change |(D.character (a : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt a| ≤
      (a : ℝ)
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := (Complex.abs_re_le_norm (D.character (a : ZMod D.modulus))).trans
      (D.character.norm_le_one _)
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg h1).trans
      (vm_log_bound a ha)

end URHConditional.Pivot

#print axioms URHConditional.Pivot.zeta_log
#print axioms URHConditional.Pivot.character_log
