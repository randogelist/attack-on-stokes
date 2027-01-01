import Mathlib

/-!
BitwiseVisits, sections 5 and 6. A finite derivation uses exact integer
inequalities. The semantic rules are parameters, so no numerical search
or floating-point evaluation is trusted by this implication.
-/
namespace CollatzDeltaOne.BitwiseVisits.Bitwise

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- At the final cut keep five of at most eight motion slots. -/
theorem retire_height {k U : ℕ} (hk : k ≤ 8) (hU : 186 ≤ U) (W : ℕ) :
    (16 * (k - 5) + 5 * U) * W ≤ 6 * U * W :=
  Nat.mul_le_mul_right W (by omega)

/-- The inequalities used by the four-digit comparison, scaled by 10
or 20 where that avoids a decimal constant. -/
structure Prices (x Y Z d a b : ℝ) : Prop where
  lower : 1 ≤ a
  order : a ≤ b
  cap : 20 * b ≤ 37
  weighted : 330 * a + 170 * b ≤ 707
  triangle : b < 2 * a
  ordinary : x - Y ≤ a * d
  exceptional : x - Z ≤ b * d

theorem clipped_prices {x Y Z d : ℝ} (hd : 0 < d) (hz : Z ≤ Y)
    (h₁ : 500 * x ≤ 330 * Y + 170 * Z + 707 * d)
    (h₂ : 20 * x ≤ 20 * Z + 37 * d) :
    Prices x Y Z d (max 1 ((x - Y) / d)) (max 1 ((x - Z) / d)) := by
  have hdiv : (x - Y) / d ≤ (x - Z) / d :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have htop : max 1 ((x - Z) / d) ≤ (37 : ℝ) / 20 := by
    refine max_le (by norm_num) ((div_le_iff₀ hd).mpr ?_)
    linarith
  have hbase : 1 ≤ max 1 ((x - Y) / d) := le_max_left _ _
  refine ⟨hbase, max_le_max le_rfl hdiv, by linarith, ?_, by linarith,
    (div_le_iff₀ hd).mp (le_max_right _ _),
    (div_le_iff₀ hd).mp (le_max_right _ _)⟩
  by_cases hy : 1 ≤ (x - Y) / d
  · rw [max_eq_right hy, max_eq_right (hy.trans hdiv),
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hd]
    linarith
  · rw [max_eq_left (le_of_not_ge hy)]
    linarith

def shift (u n : ℕ) : ℝ := (n : ℝ) / (u : ℝ)

/-- Clearing the denominators of the squared candidate works for both
k = 4 (one bit) and k = 2 (two bits). -/
def Square (u k x d g : ℕ) : Prop :=
  g^2 * (k * u^2) + x^2 * d^2 ≤ x^2 * (k * u^2)

theorem transfer_square {u k x d g : ℕ} (hu : 0 < u) (hk : 0 < k)
    (h : Square u k x d g) :
    shift u g ≤ shift u x * Real.sqrt (1 - (shift u d)^2 / (k : ℝ)) := by
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold Square at h
  have hc : (g : ℝ)^2 * ((k : ℝ) * (u : ℝ)^2) + (x : ℝ)^2 * (d : ℝ)^2 ≤
      (x : ℝ)^2 * ((k : ℝ) * (u : ℝ)^2) := by exact_mod_cast h
  have hsub : (g : ℝ)^2 * ((k : ℝ) * (u : ℝ)^2) ≤
      (x : ℝ)^2 * ((k : ℝ) * (u : ℝ)^2 - (d : ℝ)^2) := by
    rw [mul_sub]
    exact le_sub_iff_add_le.mpr hc
  have hs : (shift u g)^2 ≤ (shift u x)^2 * (1 - (shift u d)^2 / (k : ℝ)) := by
    unfold shift
    calc
      _ = (g : ℝ)^2 * ((k : ℝ) * (u : ℝ)^2) / ((k : ℝ) * (u : ℝ)^2 * (u : ℝ)^2) := by
        field_simp <;> ring
      _ ≤ (x : ℝ)^2 * ((k : ℝ) * (u : ℝ)^2 - (d : ℝ)^2) /
          ((k : ℝ) * (u : ℝ)^2 * (u : ℝ)^2) :=
        div_le_div_of_nonneg_right hsub (by positivity)
      _ = _ := by field_simp <;> ring
  have hg : 0 ≤ shift u g := by unfold shift; positivity
  have hx : 0 ≤ shift u x := by unfold shift; positivity
  have ht := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq hg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx] at ht
  exact ht

variable {σ : Type*}

/-- The relations describe the legal physical changes, including which
successors are supported by the two different digit parities. -/
structure Moves (σ : Type*) where
  terminal : σ → Prop
  cut : σ → σ → Prop
  single : σ → σ → σ → Prop
  double : σ → σ → σ → σ → Prop

/-- 'good s x' means expansion by x at state s. Legal cuts may include
retirements and permutations. Each lift uses one quiet and one or two
marked successors. The two lifts are alternatives. -/
structure Laws (M : Moves σ) (good : σ → ℝ → Prop) : Prop where
  quiet : ∀ s, good s 0
  finalState : ∀ {s : σ}, M.terminal s → good s 10
  cut : ∀ {s t : σ} {x : ℝ}, M.cut s t → good t x → good s x
  lower : ∀ {s : σ} {x y : ℝ}, 0 ≤ x → x ≤ y → good s y → good s x
  single : ∀ {s f y : σ} {x Y d : ℝ}, M.single s f y → good f x → good y Y →
    0 ≤ x → 0 < d → d < 2 → x - Y ≤ d →
    good s (x * Real.sqrt (1 - d^2 / 4))
  double : ∀ {s f y z : σ} {x Y Z d a b : ℝ}, M.double s f y z →
    good f x → good y Y → good z Z → 0 ≤ x → Z ≤ Y → 0 < d → d^2 < 2 →
    Prices x Y Z d a b → good s (x * Real.sqrt (1 - d^2 / 2))

/-- The trial x may be lower than the full quiet value by weakening.
Both integer price comparisons are valid without division or rounding. -/
inductive Ticket (M : Moves σ) (u : ℕ) : σ → ℕ → Prop where
  | quiet (s : σ) : Ticket M u s 0
  | finalState {s : σ} : M.terminal s → Ticket M u s (10 * u)
  | cut {s t : σ} {g : ℕ} : M.cut s t → Ticket M u t g → Ticket M u s g
  | lower {s : σ} {g G : ℕ} : g ≤ G → Ticket M u s G → Ticket M u s g
  | single {s f y : σ} {x Y d g : ℕ} :
      M.single s f y → Ticket M u f x → Ticket M u y Y →
      0 < d → 2 * d ≤ 3 * u → x ≤ Y + d →
      Square u 4 x d g → Ticket M u s g
  | double {s f y z : σ} {x Y Z d g : ℕ} :
      M.double s f y z → Ticket M u f x → Ticket M u y Y → Ticket M u z Z →
      0 < d → 4 * d ≤ 5 * u → Z ≤ Y →
      500 * x ≤ 330 * Y + 170 * Z + 707 * d → 20 * x ≤ 20 * Z + 37 * d →
      Square u 2 x d g → Ticket M u s g

private theorem shift_nonneg (u n : ℕ) : 0 ≤ shift u n := by
  unfold shift
  positivity

private theorem shift_le {u m n : ℕ} (h : m ≤ n) : shift u m ≤ shift u n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem Ticket.sound {M : Moves σ} {good : σ → ℝ → Prop} {u : ℕ}
    (laws : Laws M good) (hu : 0 < u) {s : σ} {g : ℕ}
    (t : Ticket M u s g) : good s (shift u g) := by
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  induction t with
  | quiet s =>
    simpa only [shift, Nat.cast_zero, zero_div] using laws.quiet s
  | @finalState s ht =>
    have he : shift u (10 * u) = 10 := by
      unfold shift
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp <;> ring
    rw [he]
    exact laws.finalState ht
  | cut h _ ih => exact laws.cut h ih
  | lower h _ ih => exact laws.lower (shift_nonneg _ _) (shift_le h) ih
  | @single s f y x Y d g h _ _ hd hc hp hs ihF ihY =>
    have hd' : 0 < shift u d := div_pos (Nat.cast_pos.mpr hd) hu'
    have hc' : shift u d < 2 := by
      apply (div_lt_iff₀ hu').mpr
      exact_mod_cast (show d < 2 * u by omega)
    have hp' : shift u x - shift u Y ≤ shift u d := by
      unfold shift
      rw [sub_le_iff_le_add, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hu'.le
      exact_mod_cast (show x ≤ d + Y by omega)
    have hs' := transfer_square hu (by decide : 0 < (4 : ℕ)) hs
    rw [Nat.cast_ofNat] at hs'
    exact laws.lower (shift_nonneg _ _) hs'
      (laws.single h ihF ihY (shift_nonneg _ _) hd' hc' hp')
  | @double s f y z x Y Z d g h _ _ _ hd hc hz hp hq hs ihF ihY ihZ =>
    have hd' : 0 < shift u d := div_pos (Nat.cast_pos.mpr hd) hu'
    have hcap : shift u d ≤ 5 / 4 := by
      have hh : 4 * (d : ℝ) ≤ 5 * (u : ℝ) := by exact_mod_cast hc
      apply (div_le_iff₀ hu').mpr
      linarith
    have hc' : (shift u d)^2 < 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcap) hd'.le]
    have hp' : 500 * shift u x ≤ 330 * shift u Y + 170 * shift u Z + 707 * shift u d := by
      unfold shift
      simp only [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hu'.le
      exact_mod_cast hp
    have hq' : 20 * shift u x ≤ 20 * shift u Z + 37 * shift u d := by
      unfold shift
      simp only [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hu'.le
      exact_mod_cast hq
    have hz' : shift u Z ≤ shift u Y := shift_le hz
    have hs' := transfer_square hu (by decide : 0 < (2 : ℕ)) hs
    rw [Nat.cast_ofNat] at hs'
    exact laws.lower (shift_nonneg _ _) hs'
      (laws.double h ihF ihY ihZ (shift_nonneg _ _) hz' hd' hc'
        (clipped_prices hd' hz' hp' hq'))

/-- Conversion from the 2^26 storage scale to the published denominator. -/
theorem profile_shift {M : Moves σ} {good : σ → ℝ → Prop}
    (laws : Laws M good) {s : σ} {g n : ℕ} (t : Ticket M (2^26) s g)
    (h : n * 2^17 ≤ g) : good s ((n : ℝ) / 512) := by
  have h' : (n : ℝ) * 2^17 ≤ (g : ℝ) := by exact_mod_cast h
  refine laws.lower (by positivity) ?_ (Ticket.sound laws (by decide) t)
  unfold shift
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  <;> linarith

end
end CollatzDeltaOne.BitwiseVisits.Bitwise
