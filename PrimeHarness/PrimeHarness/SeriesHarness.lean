import PrimeHarness.DigitEnclosure

/-!
The input is a rational coefficient stream, a rational evaluation point and
an effective rate for the partial sums. The target x occurs only in proofs.
No choice of base, digits of x, or polynomial separation bound is required.
-/

set_option autoImplicit false

namespace PrimeHarness.SeriesHarness

open UnitIntervalStar SinglePrimeGeneric
open Filter Topology

structure Input where
  coeff : ℕ → ℚ
  point : ℚ
  cutoff : ℕ → ℕ

namespace Input

variable (S : Input)

/-- Mathlib frontend. Use the coefficient field of Input directly for execution. -/
noncomputable def ofPowerSeries (F : PowerSeries ℚ) (t : ℚ) (cut : ℕ → ℕ) : Input :=
  ⟨fun i => PowerSeries.coeff i F, t, cut⟩

theorem of_mk (a : ℕ → ℚ) (t : ℚ) (cut : ℕ → ℕ) :
    ofPowerSeries (PowerSeries.mk a) t cut = (⟨a, t, cut⟩ : Input) := by
  simp only [ofPowerSeries, PowerSeries.coeff_mk]

def partialSum (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, S.coeff i * S.point ^ i

/-- An analytic obligation on the series. This also allows conditional convergence. -/
def EvaluatesTo (x : ℝ) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ N : ℕ, S.cutoff T ≤ N →
    |(S.partialSum N : ℝ) - x| ≤ 1 / (T : ℝ)

theorem tendsTo {x : ℝ} (hx : S.EvaluatesTo x) :
    Tendsto (fun N => (S.partialSum N : ℝ)) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
  have ht : (0 : ℝ) < T := lt_trans (by positivity) hT
  have ht' : 0 < T := by exact_mod_cast ht
  refine ⟨S.cutoff T, fun N hN => ?_⟩
  rw [Real.dist_eq]
  exact (hx T ht' N hN).trans_lt ((div_lt_iff₀ ht).mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hT))

theorem unique {x y : ℝ} (hx : S.EvaluatesTo x) (hy : S.EvaluatesTo y) : x = y :=
  tendsto_nhds_unique (S.tendsTo hx) (S.tendsTo hy)

private theorem shrink_ordered {x y : ℝ} (h : x ≤ y) :
    0 ≤ y / (1 + |y|) - x / (1 + |x|) ∧
    y / (1 + |y|) - x / (1 + |x|) ≤ y - x := by
  have hp : 0 < 1 + |x| := by positivity
  have hq : 0 < 1 + |y| := by positivity
  have hd : 1 ≤ (1 + |x|) * (1 + |y|) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have same (e : y / (1 + |y|) - x / (1 + |x|) =
      (y - x) / ((1 + |x|) * (1 + |y|))) :
      0 ≤ y / (1 + |y|) - x / (1 + |x|) ∧
      y / (1 + |y|) - x / (1 + |x|) ≤ y - x := by
    rw [e]
    exact ⟨div_nonneg (sub_nonneg.mpr h) (mul_pos hp hq).le,
      div_le_self (sub_nonneg.mpr h) hd⟩
  rcases le_total 0 x with hx | hx
  · apply same
    field_simp
    rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)]
    ring
  rcases le_total y 0 with hy | hy
  · apply same
    field_simp
    rw [abs_of_nonpos hx, abs_of_nonpos hy]
    ring
  · have hy' := div_le_self hy (show 1 ≤ 1 + |y| by simp)
    have hx' := div_le_self (neg_nonneg.mpr hx) (show 1 ≤ 1 + |x| by simp)
    rw [neg_div] at hx'
    exact ⟨sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hx hp.le).trans
      (div_nonneg hy hq.le)), by linarith⟩

private theorem star_ordered {x y : ℝ} (h : x ≤ y) :
    |starValue y - starValue x| ≤ |y - x| / 2 := by
  obtain ⟨hn, hu⟩ := shrink_ordered h
  unfold starValue
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem star_error (x y : ℝ) :
    |starValue x - starValue y| ≤ |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact star_ordered h
  · exact star_ordered h

def normalize (u : ℚ) : ℚ := (1 + u / (1 + |u|)) / 2

theorem cast_normalize (u : ℚ) : (normalize u : ℝ) = starValue u := by
  unfold normalize starValue
  push_cast
  <;> rfl

/-- The extra one handles level zero as well as equality at a rounding threshold. -/
def precision (d M : ℕ) : ℕ := 2 * M * d * d + 1

def sample (d M : ℕ) : ℚ :=
  normalize (S.partialSum (S.cutoff (precision d M)))

def code {d : ℕ} (u : ℚ) (a : MassCode d) : ℚ :=
  ∑ i : Fin d, (DigitEnclosure.digit a i : ℚ) * u ^ (i.val + 1)

theorem cast_code {d : ℕ} (u : ℚ) (a : MassCode d) :
    (code u a : ℝ) = massValue (u : ℝ) d a := by
  rw [DigitEnclosure.mass_formula]
  change (Rat.castHom ℝ) (code u a) = _
  rw [code, map_sum]
  simp only [Rat.coe_castHom, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]

def row (d M : ℕ) (a : MassCode d) : ℤ :=
  ⌊(M : ℚ) * code (S.sample d M) a + 1 / 2⌋

def check : Test := fun d M => gapCheck M (S.row d M)

private theorem floor_error (u : ℚ) : |((⌊u + 1 / 2⌋ : ℤ) : ℝ) - u| ≤ 1 / 2 := by
  let z : ℤ := ⌊u + 1 / 2⌋
  have hl : (z : ℚ) ≤ u + 1 / 2 := Int.floor_le _
  have hu : u + 1 / 2 < (z : ℚ) + 1 := Int.lt_floor_add_one _
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_lt (K := ℝ)).mpr hu
  push_cast at hl' hu'
  change |(z : ℝ) - (u : ℝ)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem row_close {x : ℝ} (hx : S.EvaluatesTo x) (d M : ℕ) (a : MassCode d) :
    |(S.row d M a : ℝ) - (M : ℝ) * massValue (starValue x) d a| < 3 / 4 := by
  let T := precision d M
  let z := S.partialSum (S.cutoff T)
  have ht : 0 < T := Nat.succ_pos _
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have hraw : |(z : ℝ) - x| ≤ 1 / (T : ℝ) := hx T ht _ le_rfl
  have hs : (S.sample d M : ℝ) = starValue z := cast_normalize z
  have herr : |(S.sample d M : ℝ) - starValue x| ≤ 1 / (T : ℝ) / 2 := by
    rw [hs]
    exact (star_error _ _).trans (by gcongr)
  have hz : (S.sample d M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hs]
    exact star_mem_open z
  have hy := star_mem_open x
  have hmass := DigitEnclosure.mass_error hz.1.le hz.2.le hy.1.le hy.2.le herr a
  have hT : 2 * (M : ℝ) * d * d < (T : ℝ) := by
    exact_mod_cast (show 2 * M * d * d < T from Nat.lt_succ_self _)
  have hsmall : (M : ℝ) * ((d : ℝ) * (d * (1 / (T : ℝ) / 2))) < 1 / 4 := by
    field_simp <;> linarith only [hT]
  have hscaled :
      |(M : ℝ) * massValue (S.sample d M : ℝ) d a -
        (M : ℝ) * massValue (starValue x) d a| < 1 / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    exact (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)).trans_lt hsmall
  have hr := floor_error ((M : ℚ) * code (S.sample d M) a)
  rw [Rat.cast_mul, Rat.cast_natCast, cast_code] at hr
  change |(S.row d M a : ℝ) - (M : ℝ) * massValue (S.sample d M : ℝ) d a| ≤ 1 / 2 at hr
  refine (abs_sub_le _ ((M : ℝ) * massValue (S.sample d M : ℝ) d a) _).trans_lt ?_
  linarith only [hr, hscaled]

def rounding {x : ℝ} (hx : S.EvaluatesTo x) : Rounding (massValue (starValue x)) where
  row := S.row
  close d M _ a := S.row_close hx d M a

theorem fixed_iff {x : ℝ} (hx : S.EvaluatesTo x) {p : ℕ} (hp : 2 ≤ p) :
    (∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ S.check d (p ^ k) = true) ↔ Transcendental ℚ x := by
  let R := S.rounding hx
  have he : S.check = R.test := rfl
  rw [he]
  refine Iff.trans (forall_congr' fun d => (PrimeHarness.halts_iff R.test p d).symm) ?_
  exact ((mass_characterizes R).fixed_base_iff hp).trans
    ((not_congr (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ (x := starValue x))).trans
      (UnitIntervalStar.transcendental_iff ℚ x))

theorem one_prime_iff {x : ℝ} (hx : S.EvaluatesTo x) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ,
      0 < k ∧ S.check d (p ^ k) = true) ↔ Transcendental ℚ x := by
  constructor
  · rintro ⟨p, hp, hall⟩
    exact (S.fixed_iff hx hp.two_le).mp hall
  · intro ht
    exact ⟨2, Nat.prime_two, (S.fixed_iff hx le_rfl).mpr ht⟩

/-- Pointwise evaluation. A formal series alone need not converge at t. -/
theorem powerSeries_iff (F : PowerSeries ℚ) (t : ℚ) (cut : ℕ → ℕ) {x : ℝ}
    (hx : (ofPowerSeries F t cut).EvaluatesTo x) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧
      (ofPowerSeries F t cut).check d (p ^ k) = true) ↔ Transcendental ℚ x :=
  (ofPowerSeries F t cut).one_prime_iff hx

theorem of_halt {x : ℝ} (hx : S.EvaluatesTo x) (V : Verifier S.check) {p : ℕ}
    (h : Halts V.run p) :
    Nat.Prime p ∧ Transcendental ℚ x ∧
      ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ S.check d (p ^ k) = true := by
  obtain ⟨hp, hall⟩ := powers_of_halt V h
  exact ⟨hp, (S.fixed_iff hx hp.two_le).mp hall, hall⟩

end Input
end PrimeHarness.SeriesHarness
