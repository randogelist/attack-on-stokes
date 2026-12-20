import New.Data.DataExist

/-!
Reuse an auxiliary instance of exists_data to reduce the
thickness loss while leaving the first scale and prime windows intact.
The second selection must precede all uses of the thick-dependent weights.
-/

open Filter Real Data Parameters NumberField

namespace RHRed.ThickTransfer

/-- Interface of exists_data. The comparison supplies the already compressed
    proof, including the prime-power improvement in RHRed.Powers. -/
abbrev Supply : Prop := ∀ (P : Parameters) {ε : ℝ}, 0 < ε / 6 → ε < 1 / 100 →
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧ log D.x₁ = x ^ (ε / 6) ∧
      (1e6 * log x) ^ 2 ≤ log D.x₁ ∧ log (log D.b) = ε * log x ∧
      towerDeg D.s / log D.b ≤ D.thick.card

variable {P : Parameters}

private lemma doubled_pow {a b : ℕ} (h : a < b) :
    2 * (2 : ℕ) ^ (a + 1) ≤ 2 ^ (b + 1) := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega)

private lemma exp_halved_sq (x : ℝ) : (exp (x / 2)) ^ 2 = exp x := by
  rw [sq, ← exp_add, show x / 2 + x / 2 = x by ring]

noncomputable def auxiliary (D : Data P) : ℝ := (3 * (D.m : ℝ) / 4) ^ 2

lemma auxiliary_bounds (D : Data P) :
    D.x / 2 ≤ auxiliary D ∧ auxiliary D ≤ 3 * D.x := by
  have hp := exp_pos (D.logX / 2)
  have hlo := D.m_mem.1
  have hhi := D.m_mem.2
  have hs := exp_halved_sq D.logX
  have hlo' := mul_self_le_mul_self hp.le hlo
  have hhi' := mul_self_le_mul_self (Nat.cast_nonneg D.m : (0 : ℝ) ≤ D.m) hhi
  unfold auxiliary Data.x
  constructor <;> nlinarith [sq_nonneg (D.m : ℝ)]

/-- Strictly between adjacent powers of two, the only possible exponent
is the one from the original datum. This includes boundary choices of m. -/
lemma same_tower (D E : Data P) (h : E.x = auxiliary D) : E.s = D.s := by
  have hm : 0 < (D.m : ℝ) := lt_of_lt_of_le (exp_pos _) D.m_mem.1
  have hsq : exp (E.logX / 2) ^ 2 = (3 * (D.m : ℝ) / 4) ^ 2 :=
    (exp_halved_sq E.logX).trans h
  have he : exp (E.logX / 2) = 3 * (D.m : ℝ) / 4 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hEq
    · exact hEq
    · linarith [exp_pos (E.logX / 2)]
  have he₁ := E.m_mem.1
  have he₂ := E.m_mem.2
  rw [he] at he₁ he₂
  obtain ⟨i, hi, si⟩ := E.m_pow
  obtain ⟨j, hj, sj⟩ := D.m_pow
  rcases lt_trichotomy i j with hij | hij | hij
  · have hnat : 2 * E.m ≤ D.m := by rw [hi, hj]; exact doubled_pow hij
    have hr : 2 * (E.m : ℝ) ≤ D.m := by exact_mod_cast hnat
    linarith
  · rw [si, sj, hij]
  · have hnat : 2 * D.m ≤ E.m := by rw [hi, hj]; exact doubled_pow hij
    have hr : 2 * (D.m : ℝ) ≤ E.m := by exact_mod_cast hnat
    linarith

/-- Only the thick set and its two validity proofs are changed. -/
lemma copy_thick (D E : Data P) (h : E.s = D.s) :
    ∃ F : Data P, F.x = D.x ∧ F.logX₁ = D.logX₁ ∧ F.logB = D.logB ∧
      F.m = D.m ∧ F.s = D.s ∧ F.thick.card = E.thick.card := by
  cases E with
  | mk lx lb lx₁ s m r hs places g piG scale hm hr pm pr hcongr three
      gp gm gd gi gl gn windows =>
    change s = D.s at h
    subst s
    let F : Data P := { D with
      thick := places
      thick_eq_neg_one_mod := @hcongr
      three_term := three }
    exact ⟨F, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The window and the main size are chosen at ε. Only the denominator
in the thickness estimate uses δ. The auxiliary scale is within a factor
three of x. No uniformity as δ tends to zero is assumed. -/
theorem eventually_denser (give : Supply) (P : Parameters) {ε δ : ℝ}
    (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) (d0 : 0 < δ / 6) (d1 : δ < 1 / 100) :
    ∀ᶠ x in atTop, ∃ F : Data P, ∃ y : ℝ,
      F.x = x ∧ log F.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log F.x₁ ∧
      log (log F.b) = ε * log x ∧ x / 2 ≤ y ∧ y ≤ 3 * x ∧
      towerDeg F.s / y ^ δ ≤ F.thick.card := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (give P d0 d1)
  filter_upwards [give P e0 e1, eventually_ge_atTop (2 * Y)] with x hx hxY
  obtain ⟨D, hDx, hscale, hwindow, hb, _⟩ := hx
  obtain ⟨lo, hi⟩ := auxiliary_bounds D
  rw [hDx] at lo hi
  obtain ⟨E, hEy, _, _, hlog, hthick⟩ := hY (auxiliary D) (by linarith)
  have hpos : 0 < auxiliary D := by rw [← hEy]; exact exp_pos _
  have hpow : log E.b = auxiliary D ^ δ := by
    rw [Real.rpow_def_of_pos hpos, mul_comm (log (auxiliary D)) δ, ← hlog]
    have hposB : 0 < log E.b := by
      simpa only [Data.b, Real.log_exp] using (HasLogBound.pos E : 0 < E.logB)
    exact (Real.exp_log hposB).symm
  obtain ⟨F, fx, f₁, fb, _, fs, fc⟩ := copy_thick D E (same_tower D E hEy)
  refine ⟨F, auxiliary D, fx.trans hDx, ?_, ?_, ?_, lo, hi, ?_⟩
  · simpa only [Data.x₁, f₁] using hscale
  · simpa only [Data.x₁, f₁] using hwindow
  · simpa only [Data.b, fb] using hb
  · have hs : towerDeg F.s = towerDeg E.s :=
      congrArg towerDeg (fs.trans (same_tower D E hEy).symm)
    rw [fc, hs, ← hpow]
    exact hthick

/-- Use the denser set with exponent ε/2, then return to the exact interface
    required by the ordinary RH argument. -/
theorem transfer (give : Supply) : Supply := by
  intro P ε e0 e1
  filter_upwards [eventually_denser give P (δ := ε / 2) e0 e1 (by linarith)
    (by linarith), eventually_ge_atTop (3 : ℝ)] with x he hx
  obtain ⟨F, y, fx, hscale, hwindow, hb, lo, hi, hthick⟩ := he
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  have hp : y ^ (ε / 2) ≤ log F.b := by
    calc
      _ ≤ (x ^ (2 : ℝ)) ^ (ε / 2) :=
        Real.rpow_le_rpow ypos.le (by rw [Real.rpow_two]; nlinarith) (by linarith)
      _ = x ^ ε := by
        rw [← Real.rpow_mul xpos.le, show 2 * (ε / 2) = ε by ring]
      _ = log F.b := by
        rw [Real.rpow_def_of_pos xpos, mul_comm (log x) ε, ← hb]
        exact Real.exp_log (by simpa only [Data.b, Real.log_exp] using
          (HasLogBound.pos F : 0 < F.logB))
  exact ⟨F, fx, hscale, hwindow, hb,
    (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ypos _) hp).trans hthick⟩

example : Supply := exists_data

#print axioms RHRed.ThickTransfer.transfer

end RHRed.ThickTransfer
