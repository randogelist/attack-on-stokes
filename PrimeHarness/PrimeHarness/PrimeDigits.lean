import PrimeHarness.UnitIntervalStar
import PrimeHarness.SinglePrimeGeneric

/-!
A finite rule on the base-p expansion of the normalized input.
The only dynamic argument of Program.run is a candidate prime.
No transcendence, search-success or unbounded-gap hypothesis
is a field of Program. The rule generates long gaps by induction.
An external input needs a proof that this is its digit rule.
-/

set_option autoImplicit false

namespace PrimeHarness.PrimeDigits

open UnitIntervalStar SinglePrimeGeneric

variable {b : ℕ}

/-- The integer encoded by the first n digits. Index zero is place one. -/
def pack (w : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack w n * b + (w n).val

theorem prefix_eq (hb : 1 < b) (w : ℕ → Fin b) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.ofDigitsTerm w i) =
      (pack w n : ℝ) / (b : ℝ) ^ n := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pack]
    simp only [Nat.cast_add, Nat.cast_mul, Real.ofDigitsTerm, pow_succ]
    field_simp <;> ring

/-- A positive later digit is essential. An eventually zero expansion
does not satisfy this condition for every exponent. -/
def Gap (w : ℕ → Fin b) (m : ℕ) : Prop :=
  ∃ n l : ℕ, 0 < n ∧ n ≤ l ∧ n * m < l ∧
    (∀ i : ℕ, n ≤ i → i < l → (w i).val = 0) ∧ 0 < (w l).val

theorem gap_approximation (hb : 1 < b) (w : ℕ → Fin b) {m : ℕ} (h : Gap w m) :
    ∃ n : ℕ, 0 < n ∧
      0 < Real.ofDigits w - (pack w n : ℝ) / (b : ℝ) ^ n ∧
      Real.ofDigits w - (pack w n : ℝ) / (b : ℝ) ^ n <
        1 / ((b : ℝ) ^ n) ^ m := by
  obtain ⟨n, l, hn, hnl, hit, hz, hmark⟩ := h
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hp : (0 : ℝ) < b := by linarith
  let tail : ℕ → Fin b := fun i => w (i + l)
  have he : (∑ i ∈ Finset.range l, Real.ofDigitsTerm w i) =
      (pack w n : ℝ) / (b : ℝ) ^ n := by
    rw [← prefix_eq hb w n]
    symm
    apply Finset.sum_subset (Finset.range_mono hnl)
    intro i hi hnot
    have hl := Finset.mem_range.mp hi
    have hi' : n ≤ i := le_of_not_gt (fun hlt => hnot (Finset.mem_range.mpr hlt))
    simp [Real.ofDigitsTerm, hz i hi' hl]
  have hpos : 0 < Real.ofDigits tail := by
    rw [Real.ofDigits_eq_sum_add_ofDigits tail 1, Finset.range_one,
      Finset.sum_singleton]
    have hfirst : 0 < Real.ofDigitsTerm tail 0 := by
      have ht : 0 < (tail 0).val := by simpa [tail] using hmark
      unfold Real.ofDigitsTerm
      positivity
    exact add_pos_of_pos_of_nonneg hfirst
      (mul_nonneg (by positivity) (Real.ofDigits_nonneg _))
  have hid : Real.ofDigits w - (pack w n : ℝ) / (b : ℝ) ^ n =
      ((b : ℝ) ^ l)⁻¹ * Real.ofDigits tail := by
    rw [Real.ofDigits_eq_sum_add_ofDigits w l, he, add_sub_cancel_left]
  refine ⟨n, hn, ?_, ?_⟩
  · rw [hid]
    exact mul_pos (by positivity) hpos
  · rw [hid, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
      (Real.ofDigits_le_one tail)) ?_
    rw [← one_div ((b : ℝ) ^ l)]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ hb' hit)

theorem liouville_of_gaps (hb : 1 < b) (w : ℕ → Fin b)
    (blocks : ∀ m : ℕ, Gap w m) : Liouville (Real.ofDigits w) := by
  intro m
  obtain ⟨n, hn, hpos, hu⟩ := gap_approximation hb w (blocks m)
  have hb' : (1 : ℤ) < b := by exact_mod_cast hb
  refine ⟨(pack w n : ℤ), (b : ℤ) ^ n, one_lt_pow₀ hb' hn.ne', ?_⟩
  push_cast
  refine ⟨(sub_pos.mp hpos).ne', ?_⟩
  rw [abs_of_pos hpos]
  exact hu

/-- Direct use on the canonical digits of an arbitrary input. -/
theorem of_canonical_gaps (x : ℝ) {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (blocks : ∀ m : ℕ, Gap (Real.digits (starValue x) p) m) :
    Transcendental ℚ x := by
  have hy : starValue x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(star_mem_open x).1.le, (star_mem_open x).2⟩
  have h := liouville_of_gaps hp.one_lt _ blocks
  rw [Real.ofDigits_digits hp.one_lt hy] at h
  exact (xStar_transcendental_iff x).mp (over_rat h.transcendental)

/-- The digits are low everywhere except at recursively generated positions.
All fields are finite. A positive slope forces unbounded relative gaps. -/
structure Program (b : ℕ) where
  start : ℕ
  slope : ℕ
  offset : ℕ
  low : Fin b
  high : Fin b

namespace Program

variable (P : Program b)

def Valid (p : ℕ) : Prop :=
  Nat.Prime p ∧ p = b ∧ 0 < P.start ∧ 0 < P.slope ∧ 0 < P.offset ∧
    P.low.val < P.high.val

instance (p : ℕ) : Decidable (P.Valid p) := by
  unfold Valid
  infer_instance

def run (p : ℕ) : Bool := decide (P.Valid p)

theorem halts_iff_valid (p : ℕ) : Halts P.run p ↔ P.Valid p := by
  rw [halts_iff_true, run, decide_eq_true_eq]

/-- Positions are numbered starting with 1 after the radix point. -/
def pos : ℕ → ℕ
  | 0 => P.start
  | j + 1 => pos j * (P.slope * j + P.offset) + 1

/-- Finite lookup. The j-th marker occurs at or after position j+1. -/
def Mark (i : ℕ) : Prop := ∃ j : Fin (i + 1), P.pos j.val = i + 1

instance (i : ℕ) : Decidable (P.Mark i) := by
  unfold Mark
  infer_instance

def word (i : ℕ) : Fin b := if P.Mark i then P.high else P.low

def delta (i : ℕ) : Fin b :=
  ⟨(P.word i).val - P.low.val, lt_of_le_of_lt (Nat.sub_le _ _) (P.word i).isLt⟩

noncomputable def value : ℝ := Real.ofDigits P.word

noncomputable def target : ℝ := unstar P.value

variable {P} {p : ℕ}

theorem pos_strict (h : P.Valid p) : StrictMono P.pos := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hoff := h.2.2.2.2.1
  have hfac : 0 < P.slope * j + P.offset := by omega
  change P.pos j < P.pos j * (P.slope * j + P.offset) + 1
  exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hfac)

theorem pos_lower (h : P.Valid p) (j : ℕ) : j + 1 ≤ P.pos j := by
  induction j with
  | zero => exact h.2.2.1
  | succ j ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (pos_strict h (Nat.lt_succ_self j)))

theorem gaps (h : P.Valid p) (m : ℕ) : Gap P.delta m := by
  let n := P.pos m
  let l := n * (P.slope * m + P.offset)
  have hpos := pos_lower h m
  have hn : 0 < n := by dsimp [n]; omega
  have hs := h.2.2.2.1
  have ho := h.2.2.2.2.1
  have hrate : m < P.slope * m + P.offset := by
    have := Nat.le_mul_of_pos_left m hs
    omega
  have he : P.pos (m + 1) = l + 1 := rfl
  have hl : n * m < l := Nat.mul_lt_mul_of_pos_left hrate hn
  have hnl : n ≤ l := Nat.le_mul_of_pos_right n (show 0 < P.slope * m + P.offset by omega)
  refine ⟨n, l, hn, hnl, hl, ?_, ?_⟩
  · intro i hni hil
    have hnone : ¬ P.Mark i := by
      rintro ⟨j, hj⟩
      rcases le_or_gt j.val m with hjm | hjm
      · have ht : P.pos j.val ≤ n := (pos_strict h).monotone hjm
        omega
      · have ht := (pos_strict h).monotone (show m + 1 ≤ j.val from hjm)
        omega
    simp [delta, word, hnone]
  · have hh := pos_lower h (m+1)
    have hmark : P.Mark l := ⟨⟨m+1, by omega⟩, he⟩
    have hdiff := Nat.sub_pos_of_lt h.2.2.2.2.2
    simpa [delta, word, hmark] using hdiff

theorem base_gt_one (h : P.Valid p) : 1 < b := by
  rw [← h.2.1]
  exact h.1.one_lt

theorem split_digits (h : P.Valid p) :
    P.value = Real.ofDigits (fun _ => P.low) + Real.ofDigits P.delta := by
  unfold value Real.ofDigits
  have h₁ : Summable (Real.ofDigitsTerm (fun _ : ℕ => P.low)) := Real.summable_ofDigitsTerm
  have h₂ : Summable (Real.ofDigitsTerm P.delta) := Real.summable_ofDigitsTerm
  rw [← h₁.tsum_add h₂]
  refine tsum_congr fun i => ?_
  have hle : P.low.val ≤ (P.word i).val := by
    unfold word
    split
    · exact h.2.2.2.2.2.le
    · exact le_rfl
  have he : (P.word i).val = P.low.val + (P.delta i).val := by
    change (P.word i).val = P.low.val + ((P.word i).val - P.low.val)
    omega
  have her : ((P.word i).val : ℝ) = (P.low.val : ℝ) + ((P.delta i).val : ℝ) := by
    exact_mod_cast he
  simp only [Real.ofDigitsTerm, her, add_mul]

theorem constant_value (hb : 1 < b) (a : Fin b) :
    Real.ofDigits (fun _ : ℕ => a) = (a.val : ℝ) / ((b : ℝ) - 1) := by
  let w : ℕ → Fin b := fun _ => a
  have he := Real.ofDigits_eq_sum_add_ofDigits w 1
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hp : (0 : ℝ) < b := by linarith
  change Real.ofDigits w = (a.val : ℝ) / ((b : ℝ) - 1)
  have hid : Real.ofDigits w = (a.val : ℝ) * (b : ℝ)⁻¹ +
      (b : ℝ)⁻¹ * Real.ofDigits w := by
    simpa only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm,
      zero_add, pow_one, w] using he
  have hm : Real.ofDigits w * (b : ℝ) = (a.val : ℝ) + Real.ofDigits w := by
    calc
      _ = ((a.val : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * Real.ofDigits w) * (b : ℝ) :=
        congrArg (fun z : ℝ => z * (b : ℝ)) hid
      _ = _ := by field_simp [hp.ne'] <;> ring
  apply (eq_div_iff (sub_pos.mpr hb').ne').mpr
  linarith only [hm]

theorem value_transcendental (h : P.Valid p) : Transcendental ℚ P.value := by
  have hδ := (liouville_of_gaps (base_gt_one h) P.delta (gaps h)).transcendental
  have hq : IsAlgebraic ℚ (Real.ofDigits (fun _ : ℕ => P.low)) := by
    rw [constant_value (base_gt_one h)]
    let L := algebraicClosure ℚ ℝ
    exact mem_algebraicClosure_iff.mp
      (L.div_mem (L.natCast_mem P.low.val) (L.sub_mem (L.natCast_mem b) L.one_mem))
  intro ha
  have had := ha.sub hq
  rw [split_digits h, add_sub_cancel_left] at had
  exact over_rat hδ had

theorem value_mem (h : P.Valid p) : P.value ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht := value_transcendental h
  have hn : P.value ≠ 0 := by
    intro he
    apply ht
    rw [he]
    exact mem_algebraicClosure_iff.mp (algebraicClosure ℚ ℝ).zero_mem
  have ho : P.value ≠ 1 := by
    intro he
    apply ht
    rw [he]
    exact mem_algebraicClosure_iff.mp (algebraicClosure ℚ ℝ).one_mem
  exact ⟨lt_of_le_of_ne (Real.ofDigits_nonneg P.word) hn.symm,
    lt_of_le_of_ne (Real.ofDigits_le_one P.word) ho⟩

theorem realizes (h : Halts P.run p) : starValue P.target = P.value :=
  star_unstar (value_mem ((P.halts_iff_valid p).mp h))

/-- The finite gate suffices for the real generated by the installed program. -/
theorem target_of_halt (h : Halts P.run p) : Transcendental ℚ P.target := by
  apply (UnitIntervalStar.transcendental_iff ℚ P.target).mp
  rw [realizes h]
  exact value_transcendental ((P.halts_iff_valid p).mp h)

/-- An externally specified x needs a proof of equality to the digit stream. -/
theorem of_halt {x : ℝ} (repr : starValue x = P.value) (h : Halts P.run p) :
    Transcendental ℚ x := by
  apply (UnitIntervalStar.transcendental_iff ℚ x).mp
  rw [repr]
  exact value_transcendental ((P.halts_iff_valid p).mp h)

/-- One external prime gives all levels of the existing test at the original x. -/
def verifier {x : ℝ} (P : Program b) (repr : starValue x = P.value)
    (R : Rounding (massValue x)) : Verifier R.test where
  run := P.run
  sound := by
    intro p h
    have ht := of_halt repr (show Halts P.run p from h)
    have hp := ((P.halts_iff_valid p).mp h).1
    have hz : Transcendental ℤ x := by
      intro ha
      exact ht ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ (x := x)).mp ha)
    exact ⟨hp, ((mass_characterizes R).fixed_base_iff hp.two_le).mpr hz⟩

end Program

/-- Base 3. Digits are 1 except for a 2 at positions 1, 3, 10, 41, ... -/
def ternary : Program 3 := ⟨1, 1, 2, 1, 2⟩

example : ternary.run 3 = true := by decide
example : ternary.run 2 = false := by decide

theorem ternary_halts : Halts ternary.run 3 :=
  (ternary.halts_iff_valid 3).mpr (by decide)

theorem ternary_target : Transcendental ℚ ternary.target :=
  Program.target_of_halt ternary_halts

end PrimeHarness.PrimeDigits
