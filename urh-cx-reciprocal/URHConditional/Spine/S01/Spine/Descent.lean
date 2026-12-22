import URHConditional.Spine.S01.Spine.Forms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A rational comparison for the original grid, with an explicit sample bound. -/
set_option autoImplicit false
namespace URHConditional.S01Core

private def bare (c : Code) (n i j : ℕ) : ℚ :=
  (sample c n i + sample c n j) / (11 + (i : ℚ) + (j : ℚ))

private def bareForm (c : Code) (n : ℕ) {m : ℕ} (v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * bare c n i.val j.val * v j

private theorem separate_diag (c : Code) (n : ℕ) {m : ℕ} (v : Fin m → ℚ) :
    (∑ i : Fin m, ∑ j : Fin m, v i * grid c n i.val j.val * v j) =
      bareForm c n v + ((n : ℚ)⁻¹)^2 * (∑ i, (v i)^2) := by
  have row (i : Fin m) :
      (∑ j : Fin m, v i * grid c n i.val j.val * v j) =
      (∑ j : Fin m, v i * bare c n i.val j.val * v j) +
      ((n : ℚ)⁻¹)^2 * (v i)^2 := by
    change (∑ j : Fin m, v i * (bare c n i.val j.val +
      (if i.val = j.val then ((n : ℚ)⁻¹)^2 else 0)) * v j) = _
    simp_rw [mul_add, add_mul]
    rw [Finset.sum_add_distrib]
    apply congrArg (fun z : ℚ => (∑ j : Fin m, v i * bare c n i.val j.val * v j) + z)
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      ring
    · intro j _ hji
      have h : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [h]
    · simp
  unfold bareForm
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

private theorem bare_bound (c : Code) (m n : ℕ)
    (stable : ∀ i : Fin m, |sample c m i.val - sample c n i.val| ≤
      2 / (m : ℚ)^3) (v : Fin m → ℚ) :
    bareForm c n v ≤ bareForm c m v +
      (2 * (m : ℚ) * (2 / (m : ℚ)^3 / 11)) * (∑ i, (v i)^2) := by
  let B : ℚ := 2 / (m : ℚ)^3 / 11
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have diff (i j : Fin m) :
      |bare c m i.val j.val - bare c n i.val j.val| ≤ 2 * B := by
    have hd : (11 : ℚ) ≤ 11 + (i.val : ℚ) + (j.val : ℚ) := by
      exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg i.val))
        (le_add_of_nonneg_right (Nat.cast_nonneg j.val))
    have hpos : (0 : ℚ) < 11 + (i.val : ℚ) + (j.val : ℚ) := by positivity
    unfold bare
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [show sample c m i.val + sample c m j.val -
          (sample c n i.val + sample c n j.val) =
        (sample c m i.val - sample c n i.val) +
          (sample c m j.val - sample c n j.val) by ring]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (stable i) (stable j)) ?_)
    calc
      _ = 2 * B * 11 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have term (i j : Fin m) :
      v i * bare c n i.val j.val * v j ≤
        v i * bare c m i.val j.val * v j + B * ((v i)^2 + (v j)^2) := by
    have h : |v i * bare c m i.val j.val * v j - v i * bare c n i.val j.val * v j| ≤
        B * ((v i)^2 + (v j)^2) := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
      calc
        _ ≤ |v i| * (2 * B) * |v j| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (diff i j) (abs_nonneg _)) (abs_nonneg _)
        _ = B * (2 * |v i| * |v j|) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hb
          nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    linarith only [(abs_le.mp h).1]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
          (v i * bare c m i.val j.val * v j + B * ((v i)^2 + (v j)^2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      unfold bareForm
      simp only [mul_add B, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [B]
      ring

def block (c : Code) (n : ℕ) {d : ℕ} (v : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, ∑ j : Fin d, v i * grid c n i.val j.val * v j

/-- A signed test at an independently chosen size is enough for one vector.
The trailing block may lose up to a third of the original diagonal. -/
theorem signed_descent (c : Code) (m n : ℕ) (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (stable : ∀ i : Fin m, |sample c m i.val - sample c n i.val| ≤ 2 / (m : ℚ)^3)
    (v : Fin m → ℚ) (hv : v ≠ 0)
    (late : 0 ≤ block c n v + ((m : ℚ)⁻¹)^2 / 3 * ∑ i, (v i)^2) :
    0 < form c m v := by
  have mp : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hmp : (0 : ℚ) < (m : ℚ) := by exact_mod_cast mp
  have hnm : 2 * (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hi : (n : ℚ)⁻¹ ≤ (2 * (m : ℚ))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hnm
  have hs : ((n : ℚ)⁻¹)^2 ≤ ((2 * (m : ℚ))⁻¹)^2 :=
    pow_le_pow_left₀ (by positivity) hi 2
  have gap : 2 * (m : ℚ) * (2 / (m : ℚ)^3 / 11) + ((n : ℚ)⁻¹)^2 + ((m : ℚ)⁻¹)^2 / 3 <
      ((m : ℚ)⁻¹)^2 := by
    refine lt_of_le_of_lt (add_le_add (add_le_add le_rfl hs) le_rfl) ?_
    field_simp <;> norm_num <;> nlinarith
  have some_ne : ∃ i : Fin m, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi'⟩ := some_ne
  have epos : 0 < (∑ j : Fin m, (v j)^2) :=
    Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi'⟩
  unfold block at late
  rw [separate_diag] at late
  unfold form
  rw [separate_diag]
  linarith only [late, bare_bound c m n stable v, mul_lt_mul_of_pos_right gap epos]

/-- A nonnegative leading block at a later size forces strict positivity at m. -/
theorem descending (c : Code) (m n : ℕ) (hm : 2 ≤ m) (hn : 4*m ≤ n)
    (stable : ∀ i : Fin m, |sample c m i.val - sample c n i.val| ≤ 2 / (m : ℚ)^3)
    (late : ∀ v : Fin m → ℚ, 0 ≤
      ∑ i : Fin m, ∑ j : Fin m, v i * grid c n i.val j.val * v j) :
    Strict c m := by
  refine ⟨by omega, ?_⟩
  intro v hv
  apply signed_descent c m n hm (by omega) stable v hv
  exact add_nonneg (late v) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- Restrict an actual passing factorization to the first d rows. -/
theorem block_nonneg {c : Code} {n d : ℕ} (hp : Pass c n) (hd : d ≤ n)
    (v : Fin d → ℚ) : 0 ≤ block c n v := by
  obtain ⟨_, L, Δ, _, _, hpos, he⟩ := hp
  let e (i : Fin d) : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
  let f (k : Fin n) (i : Fin d) := v i * L (e i) k
  have ent (i j : Fin d) :
      v i * grid c n i.val j.val * v j = ∑ k, Δ k * f k i * f k j := by
    have hij : grid c n i.val j.val = ∑ k, Δ k * L (e i) k * L (e j) k :=
      he (e i) (e j)
    rw [hij, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    ring
  have row (i : Fin d) :
      (∑ j, v i * grid c n i.val j.val * v j) =
        ∑ k, Δ k * f k i * (∑ j, f k j) := by
    simp_rw [ent]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have eq : block c n v = ∑ k, Δ k * (∑ i, f k i)^2 := by
    unfold block
    simp_rw [row]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
  rw [eq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hpos k).le (sq_nonneg _)

end URHConditional.S01Core

#print axioms URHConditional.S01Core.descending
#print axioms URHConditional.S01Core.block_nonneg

#print axioms URHConditional.S01Core.signed_descent
