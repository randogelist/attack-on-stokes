import URHConditional.Spine.S01.main
import URHConditional.Spine.S01.Spine.Harmonic

/-! Transfer cofinality to a larger fixed harmonic bias. A late precision
clears all denominators visible in the desired block. -/
set_option autoImplicit false
namespace URHConditional.S01Core

def Reaches (c : Code) : Prop := ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ Pass c n

theorem Reaches.at_size {c : Code} {D : ℕ} (cof : Reaches c) (h : Controlled c D)
    (m : ℕ) (hm : 2 ≤ m) (hd : D ≤ m) : Pass c m := by
  obtain ⟨n, hn, hp⟩ := cof (4*m)
  exact (pass_iff_strict _ _).mpr (descending c m n hm hn (stable_samples h m n hm hd hn)
    (block_nonneg hp (by omega : m ≤ n)))

private theorem common_precision (m M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧
      ∀ i : Fin m, ∃ z : ℤ, (z : ℚ) = (n : ℚ)^4 * harmonic (6+i.val) := by
  let f (i : Fin m) := harmonic (6+i.val)
  let d := ∏ i : Fin m, (f i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (f i).den_pos
  let n := d * (M+1)
  have hn : M+1 ≤ n := le_mul_of_one_le_left (Nat.zero_le _) hd
  refine ⟨n, by omega, by omega, ?_⟩
  intro i
  have hn' : (f i).den ∣ n := by
    let k := ∏ j ∈ Finset.univ.erase i, (f j).den
    have he : d = (f i).den * k :=
      (Finset.mul_prod_erase Finset.univ (fun j => (f j).den) (Finset.mem_univ i)).symm
    exact ⟨k * (M+1), by unfold n; rw [he, mul_assoc]⟩
  obtain ⟨k, hk⟩ := hn'
  refine ⟨(n : ℤ)^3 * (k : ℤ) * (f i).num, ?_⟩
  have hp : (0 : ℚ) < (f i).den := by exact_mod_cast (f i).den_pos
  have he := (div_eq_iff hp.ne').mp (f i).num_div_den
  have he' : (n : ℚ) = ((f i).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  change _ = (n : ℚ)^4 * f i
  push_cast
  rw [he, he']
  ring

private theorem sample_shift (c d : Code) (dig : c.digit = d.digit) (pole : c.pole = d.pole)
    (n i : ℕ) (hn : 0 < n) (z : ℤ) (hz : (z : ℚ) = (n : ℚ)^4 * harmonic (6+i)) :
    sample d n i = sample c n i + ((d.bias : ℚ) - c.bias) * harmonic (6+i) := by
  have exact_floor (b : ℕ) :
      ⌊(n : ℚ)^4 * b * harmonic (6+i)⌋ = (b : ℤ) * z := by
    have h : (n : ℚ)^4 * b * harmonic (6+i) = (↑((b : ℤ)*z) : ℚ) := by
      push_cast
      rw [hz]
      ring
    rw [h, Int.floor_intCast]
  unfold sample word
  rw [dig, pole, exact_floor d.bias, exact_floor c.bias]
  push_cast
  rw [hz]
  field_simp
  <;> ring

private theorem block_shift (c d : Code) (n m : ℕ) (v : Fin m → ℚ)
    (same : ∀ i : Fin m, sample d n i.val = sample c n i.val +
      ((d.bias : ℚ) - c.bias) * harmonic (6+i.val)) :
    block d n v = block c n v + ((d.bias : ℚ) - c.bias) *
      (∑ i : Fin m, ∑ j : Fin m, v i *
        ((harmonic (6+i.val) + harmonic (6+j.val)) /
          (11 + (i.val : ℚ) + (j.val : ℚ))) * v j) := by
  unfold block
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold grid
  rw [same i, same j]
  ring

theorem Reaches.raise_bias {c d : Code} {D : ℕ} (cof : Reaches c) (h : Controlled c D)
    (dig : c.digit = d.digit) (pole : c.pole = d.pole) (bias : c.bias ≤ d.bias) :
    Reaches d := by
  have h' : Controlled d D := by
    refine ⟨h.positive, ?_, ?_⟩
    · simpa only [digitQ, dig] using h.size
    · simpa only [digitQ, dig] using h.consistent
  intro M
  let m := max M (max 2 D)
  have hm : 2 ≤ m := le_trans (le_max_left _ D) (le_max_right _ _)
  have hd : D ≤ m := le_trans (le_max_right 2 _) (le_max_right _ _)
  obtain ⟨n, hn, hn0, clear⟩ := common_precision m (4*m)
  have hp := cof.at_size h n (by omega) (by omega)
  have hs (i : Fin m) : sample d n i.val = sample c n i.val +
      ((d.bias : ℚ) - c.bias) * harmonic (6+i.val) := by
    obtain ⟨z,hz⟩ := clear i
    exact sample_shift c d dig pole n i.val hn0 z hz
  refine ⟨m, le_max_left _ _, (pass_iff_strict d m).mpr ?_⟩
  apply descending d m n hm hn (stable_samples h' m n hm hd hn)
  intro v
  change 0 ≤ block d n v
  rw [block_shift c d n m v hs]
  exact add_nonneg (block_nonneg hp (by omega : m ≤ n) v)
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast bias)) (harmonic_psd m v))

end URHConditional.S01Core
#print axioms URHConditional.S01Core.Reaches.raise_bias
