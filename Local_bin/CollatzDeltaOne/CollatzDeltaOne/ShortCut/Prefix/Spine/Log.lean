import CollatzDeltaOne.Prefix

/-!
A decidable certificate for a rational lower bound on log (4/3).
The floor involving the logarithm is used only to prove existence.
Checking a supplied pair uses natural-number arithmetic alone.
-/
namespace CollatzDeltaOne.ShortCut.Prefix

set_option autoImplicit false

def LogCert (b k : ℕ) : Prop :=
  0 < b ∧ 3 * (b+1)^k ≤ 4 * b^k

instance logCertDecidable (b k : ℕ) : Decidable (LogCert b k) := by
  unfold LogCert
  infer_instance

private theorem log_bracket {x : ℝ} (hx : 0 < x) :
    1 / (x+1) ≤ Real.log ((x+1)/x) ∧ Real.log ((x+1)/x) ≤ 1 / x := by
  have hp : 0 < x+1 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hp)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp hx)
  have e₁ : x / (x+1) - 1 = -(1 / (x+1)) := by
    field_simp
    <;> ring
  have e₂ : (x+1) / x - 1 = 1 / x := by
    field_simp
    <;> ring
  constructor
  · rw [Real.log_div hx.ne' hp.ne', e₁] at h₁
    rw [Real.log_div hp.ne' hx.ne']
    linarith only [h₁]
  · exact h₂.trans_eq e₂

private theorem cert_iff {b k : ℕ} (hb : 0 < b) :
    LogCert b k ↔
      (k : ℝ) * Real.log (((b : ℝ)+1) / (b : ℝ)) ≤ Real.log (4/3) := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hrat : 3 * (b+1)^k ≤ 4 * b^k ↔
      (((b : ℝ)+1) / (b : ℝ))^k ≤ 4/3 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hb' k) (by norm_num : (0 : ℝ) < 3),
      mul_comm (((b : ℝ)+1)^k) 3]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  rw [LogCert, and_iff_right hb, hrat, ← Real.log_pow]
  constructor
  · intro h
    exact Real.log_le_log (by positivity) h
  · intro h
    by_contra! hlt
    exact (not_lt_of_ge h) (Real.log_lt_log (by norm_num : (0:ℝ) < 4/3) hlt)

theorem log_lower {b k : ℕ} (h : LogCert b k) :
    (k : ℝ) / ((b : ℝ)+1) ≤ Real.log (4/3) := by
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr h.1
  calc
    _ = (k : ℝ) * (1 / ((b : ℝ)+1)) := by rw [← mul_div_assoc, mul_one]
    _ ≤ (k : ℝ) * Real.log (((b : ℝ)+1) / (b : ℝ)) :=
      mul_le_mul_of_nonneg_left (log_bracket hb).1 (Nat.cast_nonneg k)
    _ ≤ _ := (cert_iff h.1).mp h

/-- The arithmetic is 3993 ≤ 4000. Keep this certificate shared. -/
theorem log_three_elevenths : (3:ℝ)/11 ≤ Real.log (4/3) := by
  have hc : LogCert 10 3 := by decide
  simpa only [Nat.cast_ofNat,show (10:ℝ)+1 = 11 by norm_num] using log_lower hc

theorem log_dense {z : ℝ} (hz : z < Real.log (4/3)) :
    ∃ b k : ℕ, LogCert b k ∧ z < (k : ℝ) / ((b : ℝ)+1) := by
  let a : ℝ := Real.log (4/3)
  change z < a at hz
  have ha : 0 < a := Real.log_pos (by norm_num : (1 : ℝ) < 4/3)
  obtain ⟨b,hb⟩ := exists_nat_gt (max 0 ((z+1)/(a-z)))
  have hb' : 0 < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb
  have hb₀ : 0 < b := Nat.cast_pos.mp hb'
  have hgap : z+1 < (b : ℝ) * (a-z) :=
    (div_lt_iff₀ (sub_pos.mpr hz)).mp (lt_of_le_of_lt (le_max_right _ _) hb)
  let k : ℕ := ⌊(b : ℝ)*a⌋₊
  have hlo : (k : ℝ) ≤ (b : ℝ)*a := Nat.floor_le (mul_nonneg hb'.le ha.le)
  have hhi : (b : ℝ)*a < (k : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨b, k, (cert_iff hb₀).mpr ?_, ?_⟩
  · calc
      _ ≤ (k : ℝ) * (1 / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_bracket hb').2 (Nat.cast_nonneg k)
      _ = (k : ℝ) / (b : ℝ) := by rw [← mul_div_assoc, mul_one]
      _ ≤ a := (div_le_iff₀ hb').mpr (by rw [mul_comm a]; exact hlo)
  · apply (lt_div_iff₀ (by positivity : 0 < (b : ℝ)+1)).mpr
    linarith only [hgap, hhi]

end CollatzDeltaOne.ShortCut.Prefix
