import URHPivot.Spine.Harmonic
import URHPivot.Spine.Window
import URHPivot.Spine.Pairs

/-! Strict positivity on the last quarter of the frozen grid of size 4n. -/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

/-- This is a restriction of the original grid, at its original precision. -/
def lastBlock (c : Code) (n : ℕ) : MatQ n :=
  fun i j => grid c (4*n) (3*n+i.val) (3*n+j.val)

private def depth (c : Code) (n : ℕ) : ℕ :=
  (1 + c.bias * (6 + 4*n)) * (4*n)^3

private theorem depth_error (c : Code) (n i : ℕ) (hn : 8 ≤ n) (hi : i < 4*n) :
    |(c.bias:ℚ)*URHConditional.harmonic (6+i) - (c.bias:ℚ)*approxH (depth c n) i| ≤
      1 / ((4:ℚ)*n)^3 := by
  have hn0 : 0 < n := by omega
  have hd : 0 < depth c n := by unfold depth; positivity
  have hq : (i:ℚ) ≤ 4*(n:ℚ) := by exact_mod_cast hi.le
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (approxH_err _ _ hd) (Nat.cast_nonneg c.bias)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  unfold depth
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left (show 6 + (i:ℚ) ≤ 6 + 4*(n:ℚ) by linarith only [hq]) (Nat.cast_nonneg c.bias)).trans
    (le_add_of_nonneg_left (by norm_num))

private theorem scaled_harmonic {n : ℕ} (a : Fin n → ℕ) (c : Code) (N : ℕ)
    (v : Fin n → ℚ) :
    0 ≤ form (fun i j => ((c.bias:ℚ)*approxH N (a i) + (c.bias:ℚ)*approxH N (a j)) /
      (11+(a i:ℚ)+(a j:ℚ))) v := by
  have eq : form (fun i j => ((c.bias:ℚ)*approxH N (a i) + (c.bias:ℚ)*approxH N (a j)) /
      (11+(a i:ℚ)+(a j:ℚ))) v =
      (c.bias:ℚ) * form (fun i j => (approxH N (a i) + approxH N (a j)) /
        (11+(a i:ℚ)+(a j:ℚ))) v := by
    unfold form
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eq]
  exact mul_nonneg (Nat.cast_nonneg _) (approxH_psd a v N)

theorem row_block (e : Row) (pole : e.pole ≤ 1)
    (bound : ∀ a : ℕ, 2 ≤ a → |e.coeff a| ≤ (a:ℝ)) (n : ℕ) (hn : 8 ≤ n) :
    Positive (lastBlock e.code n) := by
  let c := e.code
  let a (i : Fin n) := 3*n + i.val
  let s (i : Fin n) := sample c (4*n) (a i)
  let t (i : Fin n) := (c.bias:ℚ) * approxH (depth c n) (a i)
  have hn0 : 0 < n := by omega
  have ha (i : Fin n) : 3*n ≤ a i := Nat.le_add_right _ _
  have hb (i : Fin n) : a i < 4*n := by unfold a; omega
  have hp : (c.pole:ℚ) ≤ 1 := by exact_mod_cast (show c.pole ≤ 1 from pole)
  have size := PairError.digit_bound_one e (4*n) (by omega) bound
  have he (i : Fin n) : |s i - (t i + (c.pole:ℚ) / (5+(a i:ℚ)))| ≤
      1 / ((4:ℚ)*n)^2 := by
    let H := (c.bias:ℚ) * URHConditional.harmonic (6+a i)
    let p := (c.pole:ℚ) / (5+(a i:ℚ))
    change |s i - (t i + p)| ≤ _
    rw [show s i - (t i + p) = (s i - (H+p)) + (H - t i) by ring]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (PairError.high_error c n (a i) hn (ha i) size)
      (depth_error c n (a i) hn (hb i))).trans ?_
    have m : (8:ℚ) ≤ n := by exact_mod_cast hn
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (n:ℚ)), sq_nonneg (n:ℚ)]
  have pos := window_positive a s t (c.pole:ℚ) hn ha (Nat.cast_nonneg _) hp he
    (scaled_harmonic a c (depth c n))
  have eq : lastBlock e.code n = (fun i j : Fin n =>
      (s i + s j) / (11 + (a i:ℚ) + (a j:ℚ)) +
      if i = j then (((4:ℚ)*n)⁻¹)^2 else 0) := by
    funext i j
    have eij : 3*n + i.val = 3*n + j.val ↔ i = j := by
      exact ⟨fun h => Fin.ext (Nat.add_left_cancel h), fun h => by rw [h]⟩
    unfold lastBlock grid
    simp only [eij, Nat.cast_mul, Nat.cast_ofNat, s, a, c]
  rw [eq]
  exact pos

theorem zeta_last_block (n : ℕ) (hn : 8 ≤ n) : Positive (lastBlock zeta.code n) := by
  refine row_block zeta (by change (1:ℕ) ≤ 1; decide) ?_ n hn
  intro a ha
  change |ArithmeticFunction.vonMangoldt a| ≤ (a : ℝ)
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))

theorem character_last_block (D : PrimitiveDirichletFactor) (n : ℕ) (hn : 8 ≤ n) :
    Positive (lastBlock (dirichlet D).code n) := by
  letI : NeZero D.modulus := D.nonzero
  refine row_block (dirichlet D) ?_ ?_ n hn
  · change (if D.modulus = 1 then 1 else 0 : ℕ) ≤ 1
    split <;> omega
  · intro a ha
    change |(D.character (a : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt a| ≤
      (a : ℝ)
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := (Complex.abs_re_le_norm (D.character (a : ZMod D.modulus))).trans
      (D.character.norm_le_one _)
    have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg h1).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num))))

end URHConditional.Pivot

#print axioms URHConditional.Pivot.zeta_last_block
#print axioms URHConditional.Pivot.character_last_block
