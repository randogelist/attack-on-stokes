import URHConditional.Spine.Registry
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Unconditional diagonal tests on the original project arithmetic. Neither Part A,
an exact analytic kernel nor any line law is a hypothesis.
-/
set_option autoImplicit false

namespace URHConditional.Pivot

/-- Only the upper side is needed, including for signed digits. -/
def Upper (c : Code) (D : ℕ) : Prop :=
  ∀ m r : ℕ, 2 ≤ r → r ≤ m →
    c.digit m r ≤ (m : ℤ)^4 * (D : ℤ) * (r : ℤ)

private theorem div_bound (x K : ℤ) (i k : ℕ) (hk : 1 ≤ k)
    (hK : 0 ≤ K) (hx : x ≤ K * ((k : ℤ)+1)) :
    ((x / ((k : ℤ)+1)^(6+i) : ℤ) : ℚ) ≤
      (K : ℚ) / k - (K : ℚ) / ((k : ℚ)+1) := by
  let d := ((k : ℤ)+1)^(6+i)
  have hd : 0 < d := by unfold d; positivity
  have ha : x / d * d ≤ K * ((k : ℤ)+1) := by
    have hh := Int.emod_add_mul_ediv x d
    rw [mul_comm d (x / d)] at hh
    exact le_trans (by linarith only [hh, Int.emod_nonneg x hd.ne'] : x / d * d ≤ x) hx
  have hb : ((x / d : ℤ) : ℚ) * ((k : ℚ)+1)^(6+i) ≤ (K : ℚ) * ((k : ℚ)+1) := by
    have h : ((x / d * d : ℤ) : ℚ) ≤ ((K * ((k : ℤ)+1) : ℤ) : ℚ) := by exact_mod_cast ha
    dsimp only [d] at h ⊢
    push_cast at h
    exact h
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have kp : (0 : ℚ) < k := by linarith
  have kn : (0 : ℚ) ≤ K := by exact_mod_cast hK
  have powers : (k : ℚ) * ((k : ℚ)+1)^2 ≤ ((k : ℚ)+1)^(6+i) := by
    calc
      _ ≤ ((k : ℚ)+1) * ((k : ℚ)+1)^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = ((k : ℚ)+1)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((k : ℚ)+1)^(6+i))
  refine hb.trans ?_
  have hpos : (0 : ℚ) ≤ (K : ℚ) / k - (K : ℚ) / ((k : ℚ)+1) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left kn kp (by linarith))
  exact le_trans (le_of_eq (show
    (K : ℚ) * ((k : ℚ)+1) = ((K : ℚ) / k - (K : ℚ) / ((k : ℚ)+1)) *
      ((k : ℚ) * ((k : ℚ)+1)^2) by field_simp <;> ring)) (mul_le_mul_of_nonneg_left powers hpos)

theorem word_nonneg {c : Code} {D : ℕ} (size : Upper c D) (bias : D ≤ c.bias)
    (m i : ℕ) (hm : 1 ≤ m) : 0 ≤ word c m i := by
  let K := (m : ℤ)^4 * (D : ℤ)
  let A (r : ℕ) := c.digit m r / (r : ℤ)^(6+i)
  have hK : 0 ≤ K := by unfold K; positivity
  have prefixBound (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ m) :
      ((∑ r ∈ Finset.Icc 2 k, A r : ℤ) : ℚ) ≤ (K : ℚ) - (K : ℚ) / k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · subst k
        have he : Finset.Icc 2 (0+1 : ℕ) = ∅ := by decide
        rw [he]
        simp
      have hk1 : 1 ≤ k := by omega
      have hh : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hs := size m (k+1) (by omega) hle
      rw [Nat.cast_add, Nat.cast_one] at hs
      have term : (A (k+1) : ℚ) ≤ (K : ℚ)/k - (K : ℚ)/((k : ℚ)+1) := by
        dsimp only [A]
        rw [Nat.cast_add, Nat.cast_one]
        exact div_bound _ K i k hk1 hK hs
      rw [hh, Finset.sum_insert (by simp), Int.cast_add, Nat.cast_add, Nat.cast_one]
      linarith only [term, ih hk1 (by omega)]
  have sum_le : (∑ r ∈ Finset.Icc 2 m, A r) ≤ K := by
    have h : ((∑ r ∈ Finset.Icc 2 m, A r : ℤ) : ℚ) ≤ (K : ℚ) :=
      (prefixBound m hm le_rfl).trans (sub_le_self _ (by positivity))
    exact_mod_cast h
  have harm : (1 : ℚ) ≤ URHConditional.harmonic (6+i) := by
    have h := Finset.single_le_sum (f := fun r : ℕ => 1 / (r : ℚ))
      (s := Finset.Icc 1 (6+i)) (fun _ _ => by positivity)
      (show 1 ∈ Finset.Icc 1 (6+i) from Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simpa only [URHConditional.harmonic, Nat.cast_one, div_one] using h
  have low : K ≤ ⌊(m : ℚ)^4 * c.bias * URHConditional.harmonic (6+i)⌋ := by
    apply Int.le_floor.mpr
    dsimp only [K]
    push_cast
    calc
      _ ≤ (m : ℚ)^4 * c.bias :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast bias) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) harm
  have pole : 0 ≤ ⌊(m : ℚ)^4 * c.pole / (5+(i : ℚ))⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  exact sub_nonneg.mpr (sum_le.trans (low.trans (le_add_of_nonneg_right pole)))

theorem diagonal_pos {c : Code} {D : ℕ} (size : Upper c D) (bias : D ≤ c.bias)
    (m i : ℕ) (hm : 1 ≤ m) : 0 < grid c m i i := by
  have hm' : 0 < m := hm
  have hw := word_nonneg size bias m i hm
  unfold grid sample
  rw [if_pos rfl]
  positivity

open Registry TheEndOfRH LanglandsAssembly

theorem upper_of_coeff (e : Row) (D : ℕ)
    (bound : ∀ a : ℕ, 2 ≤ a → e.coeff a ≤ (D : ℝ) * a) : Upper e.code D := by
  intro m r hr _
  have h : (⌊(m : ℝ)^4 * e.coeff r⌋ : ℝ) ≤
      (m : ℝ)^4 * (D : ℝ) * (r : ℝ) := by
    rw [mul_assoc ((m : ℝ)^4)]
    exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left (bound r hr) (by positivity))
  change ⌊(m : ℝ)^4 * e.coeff r⌋ ≤ _
  exact_mod_cast h

/-- No conductor cutoff. Includes the principal character at level one. -/
theorem character_upper (D : PrimitiveDirichletFactor) :
    Upper (dirichlet D).code 1 := by
  letI : NeZero D.modulus := D.nonzero
  apply upper_of_coeff
  intro a ha
  change (D.character (a : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt a ≤
    ((1 : ℕ) : ℝ) * (a : ℝ)
  rw [Nat.cast_one, one_mul]
  have h1 := (Complex.abs_re_le_norm (D.character (a : ZMod D.modulus))).trans
    (D.character.norm_le_one _)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  calc
    _ ≤ 1 * ArithmeticFunction.vonMangoldt a :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1)
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (a : ℝ) := by
      rw [one_mul]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))

theorem zeta_upper : Upper zeta.code 1 := by
  apply upper_of_coeff
  intro a ha
  change ArithmeticFunction.vonMangoldt a ≤ ((1 : ℕ) : ℝ) * (a : ℝ)
  rw [Nat.cast_one, one_mul]
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))

theorem character_diagonal (D : PrimitiveDirichletFactor)
    (m i : ℕ) (hm : 1 ≤ m) : 0 < grid (dirichlet D).code m i i := by
  refine diagonal_pos (character_upper D) ?_ m i hm
  change 1 ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
  omega

end URHConditional.Pivot

#print axioms URHConditional.Pivot.word_nonneg
#print axioms URHConditional.Pivot.character_diagonal
