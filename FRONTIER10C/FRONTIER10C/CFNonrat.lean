import FRONTIER10C.CFCore

/-! An infinite continued fraction with all tails strictly between zero
and one cannot have a rational tail. -/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false

/-- A denominator for one tail yields the strictly smaller denominator
given by its positive numerator for the next tail. No reduction of the
fraction to lowest terms is needed. -/
private theorem cf_no_integer_tail (x : ℕ → ℝ) (a : ℕ → ℕ)
    (hx : ∀ n : ℕ, x n ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ n : ℕ, x n = cfStep (a n) (x (n+1))) (q : ℕ) :
    ∀ (n : ℕ) (p : ℤ), 0 < q → x n * (q : ℝ) = (p : ℝ) → False := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro n p hq hp
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hpr : (0 : ℝ) < p := by
      rw [← hp]
      exact mul_pos (hx n).1 hqr
    have hlt : (p : ℝ) < q := by
      rw [← hp]
      exact mul_lt_of_lt_one_left hqr (hx n).2
    have hpz : (0 : ℤ) < p := by exact_mod_cast hpr
    have hpq : p < (q : ℤ) := by exact_mod_cast hlt
    have hcast : (p.toNat : ℝ) = (p : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpz.le]
    have hpos : 0 < (a n : ℝ) + 1 + x (n+1) :=
      add_pos (by positivity) (hx (n+1)).1
    have hprod : x n * ((a n : ℝ) + 1 + x (n+1)) = 1 := by
      rw [ha n, cfStep, inv_mul_cancel₀ hpos.ne']
    have he : (p : ℝ) * ((a n : ℝ) + 1 + x (n+1)) = q := by
      rw [← hp, mul_right_comm, hprod, one_mul]
    refine ih p.toNat (by omega) (n+1) ((q : ℤ) - p * ((a n : ℤ) + 1)) (by omega) ?_
    rw [hcast]
    push_cast
    linarith only [he]

theorem cf_nonrat_of_chain (x : ℕ → ℝ) (a : ℕ → ℕ)
    (hx : ∀ n : ℕ, x n ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ n : ℕ, x n = cfStep (a n) (x (n+1))) :
    Irrational (x 0) := by
  rintro ⟨r, hr⟩
  apply cf_no_integer_tail x a hx ha r.den 0 r.num r.den_pos
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  rw [← hr, Rat.cast_def, div_mul_cancel₀ _ hden]

/-- Take the integer part once, then retain the fractional part of each
reciprocal. Irrationality keeps every fractional part strictly positive. -/
theorem cf_chain_of_irrational (x : ℝ) (hx : Irrational x) :
    ∃ (m : ℤ) (a : ℕ → ℕ) (u : ℕ → ℝ), x = (m : ℝ) + u 0 ∧
      (∀ n, u n ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n, u n = cfStep (a n) (u (n+1))) := by
  have hfrac (y : ℝ) (hy : Irrational y) :
      Int.fract y ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational (Int.fract y) :=
    ⟨⟨Int.fract_pos.mpr (hy.ne_int ⌊y⌋), Int.fract_lt_one y⟩,
      hy.sub_intCast ⌊y⌋⟩
  let u : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (Int.fract x)
    (fun _ y => Int.fract (y⁻¹))
  have step (n : ℕ) : u (n+1) = Int.fract ((u n)⁻¹) := rfl
  have hu (n : ℕ) : u n ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational (u n) := by
    induction n with
    | zero => exact hfrac x hx
    | succ n ih =>
      rw [step n]
      exact hfrac _ ih.2.inv
  let a : ℕ → ℕ := fun n => (⌊(u n)⁻¹⌋ - 1).toNat
  refine ⟨⌊x⌋, a, u, (Int.floor_add_fract x).symm, fun n => (hu n).1, ?_⟩
  intro n
  have hpos : 0 < ⌊(u n)⁻¹⌋ :=
    Int.floor_pos.mpr ((one_le_inv₀ (hu n).1.1).mpr (hu n).1.2.le)
  have hd : (a n : ℤ) + 1 = ⌊(u n)⁻¹⌋ := by
    unfold a
    omega
  have hc : (a n : ℝ) + 1 = (⌊(u n)⁻¹⌋ : ℝ) := by
    rw [← hd, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [cfStep, hc, step n, Int.floor_add_fract, inv_inv]

end
end FRONTIER10C.DTA
