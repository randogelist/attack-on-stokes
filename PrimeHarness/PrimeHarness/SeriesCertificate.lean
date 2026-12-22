import PrimeHarness.SeriesHarness

/-!
A finite family of power series with a one-prime certificate.
The evaluation point 1/b is fixed before a candidate prime p is supplied.
The coefficient law describes F(Z) = (r + s Z) * ∑ w_i Z^i.
The gate reads only finite parameters. It needs no digit oracle for F(1/b).
-/

set_option autoImplicit false

namespace PrimeHarness.SeriesHarness

open SinglePrimeGeneric PrimeDigits

variable {b : ℕ}

structure LinearSeries (b : ℕ) where
  pattern : Program b
  r : ℤ
  s : ℤ

namespace LinearSeries

variable (F : LinearSeries b)

def coeff : ℕ → ℚ
  | 0 => (F.r : ℚ) * (F.pattern.word 0).val
  | i + 1 => (F.r : ℚ) * (F.pattern.word (i + 1)).val +
      (F.s : ℚ) * (F.pattern.word i).val

def weight : ℕ := F.r.natAbs * b + F.s.natAbs

def input : Input where
  coeff := F.coeff
  point := (b : ℚ)⁻¹
  cutoff T := Nat.clog b (F.weight * T) + 1

def factor : ℤ := F.r * (b : ℤ) + F.s

noncomputable def value : ℝ := (F.factor : ℝ) * F.pattern.value

def Accepts (p : ℕ) : Prop :=
  F.pattern.Valid b ∧ Nat.Prime p ∧ b % p ≠ 0 ∧ F.factor % (p : ℤ) ≠ 0

instance (p : ℕ) : Decidable (F.Accepts p) := by
  unfold Accepts
  infer_instance

def run (p : ℕ) : Bool := decide (F.Accepts p)

theorem halts_iff (p : ℕ) : Halts F.run p ↔ F.Accepts p := by
  rw [halts_iff_true, run, decide_eq_true_eq]

private noncomputable def part (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, Real.ofDigitsTerm F.pattern.word i

private theorem part_error (hb : 1 < b) (N : ℕ) :
    |F.part N - F.pattern.value| ≤ 1 / (b : ℝ) ^ N := by
  have he := (DigitEnclosure.prefix_bounds hb F.pattern.word N).2
  unfold part Program.value
  rw [prefix_eq hb F.pattern.word N, one_div]
  simpa only [Nat.cast_pow] using he

/-- Partial-sum identity before taking any limit. -/
private theorem partial_identity (hb : 1 < b) (N : ℕ) :
    (F.input.partialSum (N + 1) : ℝ) =
      (F.r : ℝ) * b * F.part (N + 1) + (F.s : ℝ) * F.part N := by
  have hp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  induction N with
  | zero =>
    simp [Input.partialSum, input, coeff, part, Real.ofDigitsTerm]
    <;> field_simp <;> ring
  | succ N ih =>
    have step : F.input.partialSum (N + 1 + 1) =
        F.input.partialSum (N + 1) + F.coeff (N + 1) * ((b : ℚ)⁻¹) ^ (N + 1) := by
      unfold Input.partialSum
      rw [Finset.sum_range_succ] <;> rfl
    have grow (n : ℕ) : F.part (n+1) =
        F.part n + Real.ofDigitsTerm F.pattern.word n := Finset.sum_range_succ _ _
    rw [step, Rat.cast_add, ih, grow (N+1), grow N, coeff]
    simp only [Real.ofDigitsTerm, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_pow, Rat.cast_inv, inv_pow, pow_succ]
    field_simp <;> ring

/-- A proof of the analytic input contract, including signed coefficients. -/
theorem evaluates (hb : 1 < b) : F.input.EvaluatesTo F.value := by
  intro T hT N hN
  change Nat.clog b (F.weight * T) + 1 ≤ N at hN
  cases N with
  | zero => omega
  | succ n =>
    have hlarge : F.weight * T ≤ b ^ n :=
      (Nat.le_pow_clog hb _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le_succ hN))
    have hb' : (1 : ℝ) < b := by exact_mod_cast hb
    have hp : (0 : ℝ) < b := by linarith
    have ht : (0 : ℝ) < T := by exact_mod_cast hT
    have hu : (F.weight : ℝ) * T ≤ (b : ℝ) ^ n := by exact_mod_cast hlarge
    have he : |F.part (n+1) - F.pattern.value| ≤ 1 / (b : ℝ) ^ n :=
      (F.part_error hb (n+1)).trans
        (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hb'.le (Nat.le_succ n)))
    have hw : (F.weight : ℝ) = |(F.r : ℝ)| * (b : ℝ) + |(F.s : ℝ)| := by
      simp only [weight, Nat.cast_add, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    rw [F.partial_identity hb]
    have hid : (F.r : ℝ) * b * F.part (n + 1) + (F.s : ℝ) * F.part n - F.value =
        (F.r : ℝ) * b * (F.part (n + 1) - F.pattern.value) +
        (F.s : ℝ) * (F.part n - F.pattern.value) := by
      simp only [value, factor, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (F.r : ℝ), abs_mul (F.s : ℝ), abs_of_pos hp]
    refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_le_mul_of_nonneg_left (F.part_error hb n) (by positivity))).trans ?_
    rw [← add_mul, ← hw, ← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) ht).mpr (by simpa only [one_mul] using hu)

theorem of_accept {p : ℕ} (h : F.Accepts p) : Transcendental ℚ F.value := by
  have hn : F.factor ≠ 0 := by
    intro he
    exact h.2.2.2 (by simp [he])
  have hr : (F.factor : ℝ) ≠ 0 := by exact_mod_cast hn
  intro ha
  apply Program.value_transcendental h.1
  let K := algebraicClosure ℚ ℝ
  have hx : F.value ∈ K := mem_algebraicClosure_iff.mpr ha
  have he : F.pattern.value = F.value / (F.factor : ℝ) :=
    (eq_div_iff hr).mpr (mul_comm _ _)
  rw [he]
  exact mem_algebraicClosure_iff.mp (K.div_mem hx (K.intCast_mem F.factor))

/-- The gate supplies the analysis and all witness levels for its own series. -/
theorem certificate {p : ℕ} (h : Halts F.run p) :
    F.input.EvaluatesTo F.value ∧ Nat.Prime p ∧ Transcendental ℚ F.value ∧
      ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ F.input.check d (p ^ k) = true := by
  have ok := (F.halts_iff p).mp h
  have hx := F.evaluates (Program.base_gt_one ok.1)
  have ht := F.of_accept ok
  exact ⟨hx, ok.2.1, ht, (F.input.fixed_iff hx ok.2.1.two_le).mpr ht⟩

def verifier : Verifier F.input.check where
  run := F.run
  sound := by
    intro p h
    obtain ⟨_, hp, _, levels⟩ := F.certificate h
    exact ⟨hp, fun d => (PrimeHarness.halts_iff _ _ _).mpr (levels d)⟩

/-- The same proof applies to a separately given coefficient stream
once its coefficients and point have been identified. -/
theorem transfer (S : Input) {x : ℝ} (hx : S.EvaluatesTo x)
    (hc : ∀ i, S.coeff i = F.coeff i) (ht : S.point = (b : ℚ)⁻¹)
    {p : ℕ} (h : Halts F.run p) :
    Transcendental ℚ x ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ S.check d (p ^ k) = true := by
  obtain ⟨hs, hp, htr, _⟩ := F.certificate h
  have he (N : ℕ) : S.partialSum N = F.input.partialSum N := by
    simp only [Input.partialSum, hc, ht, input]
  have hl := S.tendsTo hx
  simp only [he] at hl
  have heq : x = F.value := tendsto_nhds_unique hl (F.input.tendsTo hs)
  have hh : Transcendental ℚ x := by rw [heq]; exact htr
  exact ⟨hh, (S.fixed_iff hx hp.two_le).mpr hh⟩

end LinearSeries

/-- Fixed power series, fixed point 1/3. Only the test prime varies. -/
def exampleSeries : LinearSeries 3 := ⟨ternary, 1, 2⟩

example : exampleSeries.run 5 = false := by decide
example : exampleSeries.run 7 = true := by decide

theorem example_seven :
    exampleSeries.input.EvaluatesTo exampleSeries.value ∧
      Nat.Prime 7 ∧ Transcendental ℚ exampleSeries.value ∧
      ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ exampleSeries.input.check d (7 ^ k) = true :=
  exampleSeries.certificate ((exampleSeries.halts_iff 7).mpr (by decide))

end PrimeHarness.SeriesHarness
