import AttackOnCollatz.Inputs

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

theorem starts_card (X : ℕ) : (starts X).card = X := by
  simp [starts, Nat.card_Icc]

theorem primes_card_pos {X : ℕ} (hX : 2 ≤ X) :
    0 < (primesUpTo X).card := by
  apply Finset.card_pos.mpr
  refine ⟨2, ?_⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, Nat.prime_two⟩

theorem shiftPair_sum_mem {X H : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ shiftPairs X H) : z.1 + z.2 ∈ starts (X + H) := by
  have hp := (Finset.mem_product.mp hz).1
  have hd := (Finset.mem_product.mp hz).2
  have hp' : z.1 ∈ starts X := (Finset.mem_filter.mp hp).1
  have hp'' := Finset.mem_Icc.mp hp'
  have hd' := Finset.mem_Icc.mp hd
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem sourceMean_eq_primeMean (X H : ℕ) (hX : 2 ≤ X) (hH : 0 < H)
    (f : ℕ → ℝ) : sourceMean X H f = primeMean X f := by
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hH)
  have hp : ((primesUpTo X).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (primes_card_pos hX))
  unfold sourceMean pairWeight shiftPairs primeMean
  have hc : ((primesUpTo X).product (starts H)).card =
      (primesUpTo X).card * (starts H).card :=
    Finset.card_product _ _
  rw [hc, starts_card, Nat.cast_mul]
  let w : ℝ := (((primesUpTo X).card : ℝ) * (H : ℝ))⁻¹
  change (∑ z ∈ (primesUpTo X).product (starts H), w * f z.1) =
    ((primesUpTo X).card : ℝ)⁻¹ * ∑ p ∈ primesUpTo X, f p
  have hs : (∑ z ∈ (primesUpTo X).product (starts H), w * f z.1) =
      ∑ p ∈ primesUpTo X, ∑ _d ∈ starts H, w * f p :=
    Finset.sum_product (primesUpTo X) (starts H) (fun z => w * f z.1)
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp'
  rw [Finset.sum_const, starts_card, nsmul_eq_mul]
  dsimp [w]
  field_simp [hp, hh] <;> ring

theorem shiftedMean_eq_window_sum (X H : ℕ) (f : ℕ → ℝ) :
    shiftedMean X H f = ∑ n ∈ starts (X + H), windowMass X H n * f n := by
  classical
  unfold shiftedMean windowMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  symm
  rw [Finset.sum_eq_single (z.1 + z.2)]
  · simp
  · intro n hn hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (shiftPair_sum_mem hz)).elim

theorem integerMean_eq_uniform_sum (X H : ℕ) (f : ℕ → ℝ) :
    integerMean X f = ∑ n ∈ starts (X + H), uniformMass X n * f n := by
  have hs : starts X ⊆ starts (X + H) := by
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  symm
  calc
    _ = ∑ n ∈ starts X, uniformMass X n * f n := by
      symm
      apply Finset.sum_subset hs
      intro n hn hnot
      simp [uniformMass, hnot]
    _ = integerMean X f := by
      unfold integerMean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp [uniformMass, hn]

theorem native_finite_reindexing : FiniteReindexing where
  source := sourceMean_eq_primeMean
  window := fun X H _ _ f => shiftedMean_eq_window_sum X H f
  uniform := fun X H _ _ f => integerMean_eq_uniform_sum X H f

end AttackOnCollatz
