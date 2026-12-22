import RRHerglotzFrontier.Spine.Certificate
import RRHerglotzFrontier.Spine.Series

/-!
Comparison of every leading block with the exact grid.
The diagonal regularization is extracted before the absolute values.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open scoped BigOperators

private def rrSampleDiff (L : Input) (M i : ℕ) : ℝ :=
  (sample L.code M i : ℝ) - axis L (6+i)

private theorem rrSampleAbs (L : Input) (M i : ℕ) (he : eligible L M) :
    |rrSampleDiff L M i| ≤ 253 / (200*(M : ℝ)^3) := by
  have hm : 2 ≤ M := (max_le_iff.mp he).1
  have hd : L.d ≤ M := (max_le_iff.mp he).2
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast hm
  have hp : (0 : ℝ) < M := by linarith
  have hd' : (L.d : ℝ) ≤ M := by exact_mod_cast hd
  have hr : |(sample L.code M i : ℝ) - (rawSample L.code M i : ℝ)| ≤
      1 / (M : ℝ)^3 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (raw_rounding L.code M i hm)
    push_cast at h
    exact h
  have ha := raw_error L M i (by omega)
  have hc : (7 : ℝ)/320 + L.d/4 ≤ (53/200)*(M : ℝ) := by
    linarith only [hm', hd']
  have ht : (1 : ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  unfold rrSampleDiff
  calc
    _ ≤ 1 / (M : ℝ)^3 + ((7:ℝ)/320 + L.d/4) / (M:ℝ)^4 / 2^i :=
      (abs_sub_le _ (rawSample L.code M i : ℝ) _).trans (add_le_add hr ha)
    _ ≤ 1 / (M : ℝ)^3 + ((7:ℝ)/320 + L.d/4) / (M:ℝ)^4 := by
      refine add_le_add le_rfl ?_
      rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)]
      exact le_mul_of_one_le_right (by positivity) ht
    _ ≤ 1 / (M : ℝ)^3 + (53/200)*(M : ℝ) / (M:ℝ)^4 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hc (by positivity))
    _ = _ := by field_simp <;> ring

private def rrEntry (L : Input) (M i j : ℕ) : ℝ :=
  (rrSampleDiff L M i + rrSampleDiff L M j) / (11+(i:ℝ)+(j:ℝ))

private theorem rrEntryAbs (L : Input) (M i j : ℕ) (he : eligible L M) :
    |rrEntry L M i j| ≤ 23 / (100*(M : ℝ)^3) := by
  have hd : (11 : ℝ) ≤ 11+(i:ℝ)+(j:ℝ) := by
    have hi : 0 ≤ (i : ℝ) := by positivity
    have hj : 0 ≤ (j : ℝ) := by positivity
    exact le_trans (le_add_of_nonneg_right hi) (le_add_of_nonneg_right hj)
  unfold rrEntry
  rw [abs_div, abs_of_pos (by positivity : 0 < 11+(i:ℝ)+(j:ℝ))]
  calc
    _ ≤ (253 / (200*(M : ℝ)^3) + 253 / (200*(M : ℝ)^3)) /
          (11+(i:ℝ)+(j:ℝ)) :=
      div_le_div_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add (rrSampleAbs L M i he) (rrSampleAbs L M j he)))
        (by positivity)
    _ ≤ (253 / (200*(M : ℝ)^3) + 253 / (200*(M : ℝ)^3)) / 11 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = _ := by
      have hm0 : 0 < M := by unfold eligible at he; omega
      field_simp <;> ring

private theorem rrGridSplit (L : Input) (M i j : ℕ) :
    realGrid L.code M i j = exactGrid L i j + rrEntry L M i j +
      (if i = j then 1 / (M : ℝ)^2 else 0) := by
  unfold realGrid grid exactGrid rrEntry rrSampleDiff
  rw [show shift i + shift j = 11 + (i : ℝ) + (j : ℝ) by unfold shift; ring]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    push_cast
    ring
  · rw [if_neg h, if_neg h]
    push_cast
    ring

private theorem rrQuadraticSplit (L : Input) (M m : ℕ) (x : Fin m → ℝ) :
    quad (realGrid L.code M) m x - quad (exactGrid L) m x -
      1 / (M : ℝ)^2 * normSq x = ∑ i, ∑ j, x i * rrEntry L M i.val j.val * x j := by
  have entry (i j : Fin m) :
      x i * realGrid L.code M i.val j.val * x j =
        x i * exactGrid L i.val j.val * x j +
          x i * rrEntry L M i.val j.val * x j +
          (if i = j then 1 / (M : ℝ)^2 * (x i)^2 else 0) := by
    rw [rrGridSplit]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
      ring
    · have h' : i.val ≠ j.val := fun hval => h (Fin.ext hval)
      rw [if_neg h', if_neg h]
      ring
  have diag (i : Fin m) : (∑ j : Fin m,
      if i = j then 1 / (M : ℝ)^2 * (x i)^2 else 0) =
      1 / (M : ℝ)^2 * (x i)^2 := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg (Ne.symm hj)]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  unfold quad normSq
  simp only [entry, Finset.sum_add_distrib, diag, Finset.mul_sum]
  ring

theorem grid_bound : GridBound := by
  intro L M m he hm x
  have hm0 : 0 < M := by unfold eligible at he; omega
  have hp : (0 : ℝ) < M := by exact_mod_cast hm0
  have hnorm : 0 ≤ normSq x := by
    unfold normSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : (∑ i, |x i|)^2 ≤ (m : ℝ) * normSq x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun i => |x i|)
    simpa [sq_abs, normSq] using h
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : ℝ) ≤ M) hnorm)
  rw [rrQuadraticSplit]
  calc
    _ ≤ ∑ i, ∑ j, 23 / (100*(M : ℝ)^3) * (|x i| * |x j|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rrEntryAbs L M i.val j.val he) (abs_nonneg _))
        (abs_nonneg _)).trans ?_
      exact le_of_eq (by ring)
    _ = 23 / (100*(M : ℝ)^3) * (∑ i, |x i|)^2 := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ 23 / (100*(M : ℝ)^3) * ((M : ℝ)*normSq x) :=
      mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = _ := by field_simp <;> ring

end URHConditional.RRHerglotzFrontier
end
