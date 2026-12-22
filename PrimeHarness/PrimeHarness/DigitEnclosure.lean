import PrimeHarness.PrimeDigits

/-!
# A finite digit implementation of the mass-code test

For level d and modulus M, read n digits with p^n > 4 M d².
The same integer prefix and denominator serve every code at this level.
The stream may use either expansion at a radix boundary.
Only the proof uses real numbers. Executing the test requires a digit provider.
-/

set_option autoImplicit false

namespace PrimeHarness.DigitEnclosure

open UnitIntervalStar PrimeDigits

variable {p d : ℕ}

-- The three local mass-code identities are from PrimeOrbit.
def digit (a : MassCode d) (i : Fin d) : ℕ := (a.val i).val - d

lemma sum_digits (a : MassCode d) : (∑ i, digit a i) ≤ d := a.property.2

lemma mass_formula (x : ℝ) (a : MassCode d) :
    massValue x d a = ∑ i : Fin d, (digit a i : ℝ) * x ^ (i.val + 1) := by
  unfold massValue polyValue polyBody
  rw [map_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have he : ((a.val i).val : ℤ) - (d : ℤ) = (digit a i : ℤ) := by
    have ha := a.property.1 i
    unfold digit
    omega
  rw [he, Polynomial.aeval_X, Polynomial.aeval_monomial]
  simp [pow_succ] <;> ring

def precision (p d M : ℕ) : ℕ := Nat.clog p (4 * M * d * d + 1)

/-- The numerator of M times the mass polynomial at A/Q, over Q^d. -/
def numerator (A Q M : ℕ) (a : MassCode d) : ℕ :=
  M * ∑ i : Fin d, digit a i * A ^ (i.val + 1) * Q ^ (d - (i.val + 1))

def check (s : ℕ → Fin p) : Test := fun d M =>
  let n := precision p d M
  let A := pack s n
  let Q := p ^ n
  gapCheck M (fun a : MassCode d => roundRatio ((Q ^ d : ℕ) : ℤ)
    (numerator A Q M a : ℤ))

theorem pack_congr {s t : ℕ → Fin p} (n : ℕ) (h : ∀ i < n, s i = t i) :
    pack s n = pack t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem check_congr {s t : ℕ → Fin p} {M : ℕ}
    (h : ∀ i < precision p d M, s i = t i) :
    check s d M = check t d M := by
  simp only [check, pack_congr _ h]

theorem prefix_bounds (hp : 1 < p) (s : ℕ → Fin p) (n : ℕ) :
    let z := (pack s n : ℝ) / ((p ^ n : ℕ) : ℝ)
    z ≤ Real.ofDigits s ∧ |z - Real.ofDigits s| ≤ ((p ^ n : ℕ) : ℝ)⁻¹ := by
  have he : (pack s n : ℝ) / ((p ^ n : ℕ) : ℝ) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm s i := by
    rw [Nat.cast_pow, prefix_eq hp s n]
  dsimp only
  rw [he, Real.ofDigits_eq_sum_add_ofDigits s n, Nat.cast_pow]
  have h₀ := Real.ofDigits_nonneg (fun i => s (i + n))
  have h₁ := Real.ofDigits_le_one (fun i => s (i + n))
  have ht := mul_nonneg (show 0 ≤ ((p : ℝ) ^ n)⁻¹ by positivity) h₀
  constructor
  · exact le_add_of_nonneg_right ht
  · rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg ht]
    exact mul_le_of_le_one_right (by positivity) h₁

private theorem power_error {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (n : ℕ) :
    |u ^ n - v ^ n| ≤ (n : ℝ) * |u - v| := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = |(u ^ n - v ^ n) * u + v ^ n * (u - v)| := by
        rw [pow_succ, pow_succ]
        congr 1
        ring
      _ ≤ |(u ^ n - v ^ n) * u| + |v ^ n * (u - v)| := abs_add_le _ _
      _ ≤ (n : ℝ) * |u - v| + |u - v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (pow_nonneg hv n)]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu').trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hv hv'))
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

theorem mass_error {u v ε : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (he : |u - v| ≤ ε) (a : MassCode d) :
    |massValue u d a - massValue v d a| ≤ (d : ℝ) * ((d : ℝ) * ε) := by
  have hε := (abs_nonneg _).trans he
  have hm : (∑ i : Fin d, (digit a i : ℝ)) ≤ (d : ℝ) := by
    exact_mod_cast sum_digits a
  rw [mass_formula, mass_formula, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin d, (digit a i : ℝ) * ((d : ℝ) * ε) := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (digit a i))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (power_error hu hu' hv hv' (i.val + 1)).trans ?_
      exact mul_le_mul (Nat.cast_le.mpr i.isLt) he (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (∑ i : Fin d, (digit a i : ℝ)) * ((d : ℝ) * ε) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg _) hε)

theorem numerator_eq (A Q M : ℕ) (hQ : 0 < Q) (a : MassCode d) :
    (numerator A Q M a : ℝ) = (Q : ℝ) ^ d *
      ((M : ℝ) * massValue ((A : ℝ) / (Q : ℝ)) d a) := by
  rw [numerator, Nat.cast_mul, Nat.cast_sum, mass_formula, mul_left_comm ((Q : ℝ) ^ d)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Nat.cast_mul, Nat.cast_pow, div_pow]
  have hpow : (Q : ℝ) ^ d = (Q : ℝ) ^ (d - (i.val + 1)) * (Q : ℝ) ^ (i.val + 1) := by
    rw [← pow_add, Nat.sub_add_cancel i.isLt]
  rw [hpow]
  field_simp <;> ring

private theorem scaled_error {A Q M : ℕ} (a : MassCode d) {y : ℝ}
    (hQ : 4 * M * d * d < Q)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : (A : ℝ) / Q ≤ y)
    (he : |(A : ℝ) / Q - y| ≤ (Q : ℝ)⁻¹) :
    |(numerator A Q M a : ℝ) - (Q : ℝ) ^ d * ((M : ℝ) * massValue y d a)| <
      (Q : ℝ) ^ d / 4 := by
  have hpos : 0 < Q := by omega
  have hqr : (0 : ℝ) < Q := by exact_mod_cast hpos
  have hbound : 4 * (M : ℝ) * d * d < (Q : ℝ) := by exact_mod_cast hQ
  have hsmall : (M : ℝ) * ((d : ℝ) * ((d : ℝ) * (Q : ℝ)⁻¹)) < 1 / 4 := by
    field_simp <;> linarith only [hbound]
  have herr := mass_error (by positivity) (hz.trans hy.2.le) hy.1.le hy.2.le he a
  rw [numerator_eq A Q M hpos, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hqr.le d), abs_of_nonneg (Nat.cast_nonneg M)]
  have hm := (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg M)).trans_lt hsmall
  simpa only [div_eq_mul_inv, one_mul] using mul_lt_mul_of_pos_left hm (pow_pos hqr d)

/-- Certify any supplied stream by its value, including non-canonical expansions. -/
def enclosure {x : ℝ} (hp : 1 < p) (s : ℕ → Fin p)
    (hs : Real.ofDigits s = starValue x) : Enclosure (massValue (starValue x)) where
  scale d M := (((p ^ precision p d M) ^ d : ℕ) : ℤ)
  num d M a := (numerator (pack s (precision p d M)) (p ^ precision p d M) M a : ℤ)
  pos := by
    intro d M _
    have : 0 < p := by omega
    positivity
  error := by
    intro d M _ a
    obtain ⟨hl, he⟩ := prefix_bounds hp s (precision p d M)
    rw [hs] at hl he
    have hQ : 4 * M * d * d < p ^ precision p d M :=
      Nat.le_pow_clog hp (4 * M * d * d + 1)
    simp only [Int.cast_natCast, Nat.cast_pow]
    simpa only [Nat.cast_pow] using scaled_error a hQ (star_mem_open x) hl he

/-- One base fixed before all levels. Each accepted exponent uses a finite prefix. -/
theorem fixed_iff {x : ℝ} (hp : 1 < p) (s : ℕ → Fin p)
    (hs : Real.ofDigits s = starValue x) :
    (∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ check s d (p ^ k) = true) ↔ Transcendental ℚ x := by
  let R := (enclosure hp s hs).rounding
  have hc : check s = R.test := rfl
  rw [hc]
  refine Iff.trans (forall_congr' fun d => (halts_iff R.test p d).symm) ?_
  exact ((mass_characterizes R).fixed_base_iff hp).trans
    ((not_congr (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ (x := starValue x))).trans
      (UnitIntervalStar.transcendental_iff ℚ x))

abbrev Provider := (p : ℕ) → Nat.Prime p → ℕ → Fin p

def test (S : Provider) (p : ℕ) : Test :=
  if hp : Nat.Prime p then check (S p hp) else fun _ _ => false

theorem one_prime_iff {x : ℝ} (S : Provider)
    (hs : ∀ p hp, Real.ofDigits (S p hp) = starValue x) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ,
      ∃ k : ℕ, 0 < k ∧ test S p d (p ^ k) = true) ↔ Transcendental ℚ x := by
  constructor
  · rintro ⟨p, hp, hall⟩
    rw [test, dif_pos hp] at hall
    exact (fixed_iff hp.one_lt (S p hp) (hs p hp)).mp hall
  · intro ht
    refine ⟨2, Nat.prime_two, ?_⟩
    rw [test, dif_pos Nat.prime_two]
    exact (fixed_iff Nat.prime_two.one_lt (S 2 Nat.prime_two) (hs 2 Nat.prime_two)).mpr ht

/-- A mathematical reference for the provider. Computing digits is a separate task. -/
noncomputable def canonical (x : ℝ) : Provider := fun p hp =>
  letI : NeZero p := ⟨hp.ne_zero⟩
  Real.digits (starValue x) p

theorem canonical_correct (x : ℝ) (p : ℕ) (hp : Nat.Prime p) :
    Real.ofDigits (canonical x p hp) = starValue x := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact Real.ofDigits_digits hp.one_lt ⟨(star_mem_open x).1.le, (star_mem_open x).2⟩

end PrimeHarness.DigitEnclosure
