import CollatzReciprocalSummability20Bridge

/-!
Static draft of finite record estimates.
The selection of the marked set and the bound on its mass are separate.
-/
set_option autoImplicit false
noncomputable section
namespace ConditionalClosure.Reciprocal20
open CollatzAP
open scoped BigOperators

/-- Count odd inputs in the first t shortcut steps. -/
def recordOdds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => recordOdds t (H n) + (if n % 2 = 0 then 0 else 1)

theorem recordOdds_le (t n : ℕ) : recordOdds t n ≤ t := by
  induction t generalizing n with
  | zero => simp [recordOdds]
  | succ t ih =>
    rw [recordOdds]
    have hi := ih (H n)
    split_ifs <;> omega

/-- The linear coefficient of a shortcut word. -/
def recordSlope (t h : ℕ) : ℝ := (3 : ℝ) ^ h * ((2 : ℝ)⁻¹) ^ t

theorem recordSlope_eq (t h : ℕ) : recordSlope t h = (3 : ℝ) ^ h / 2 ^ t := by
  rw [recordSlope, inv_pow, div_eq_mul_inv]

/-- At a record y every additive odd-step term contributes at most 1/3. -/
theorem record_interval (t n y : ℕ) (hy : y = orbit t n)
    (hrec : ∀ i ≤ t, y ≤ orbit i n) :
    (y : ℝ) - (t : ℝ) / 3 ≤ recordSlope t (recordOdds t n) * n ∧
    recordSlope t (recordOdds t n) * n ≤ (y : ℝ) := by
  induction t generalizing n with
  | zero =>
    have he : y = n := hy
    rw [he]
    simp [recordOdds, recordSlope]
  | succ t ih =>
    rw [orbit_succ_first] at hy
    have htail : ∀ i ≤ t, y ≤ orbit i (H n) := by
      intro i hi
      rw [← orbit_succ_first]
      exact hrec (i + 1) (Nat.succ_le_succ hi)
    obtain ⟨hl, hu⟩ := ih (H n) hy htail
    let r : ℝ := recordSlope t (recordOdds t (H n))
    change (y : ℝ) - (t : ℝ) / 3 ≤ r * (H n : ℝ) at hl
    change r * (H n : ℝ) ≤ (y : ℝ) at hu
    by_cases hn : n % 2 = 0
    · have hnat : 2 * H n = n := by
        simp only [H, hn, ite_true]
        omega
      have hreal : 2 * (H n : ℝ) = (n : ℝ) := by exact_mod_cast hnat
      have he : recordSlope (t + 1) (recordOdds (t + 1) n) * n =
          r * (H n : ℝ) := by
        rw [recordOdds, if_pos hn, Nat.add_zero]
        dsimp only [r, recordSlope]
        rw [pow_succ, ← hreal]
        ring
      rw [he, Nat.cast_succ]
      exact ⟨by linarith only [hl], hu⟩
    · have hnat : 2 * H n = 3 * n + 1 := by
        rw [H, if_neg hn]
        omega
      have hreal : 2 * (H n : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast hnat
      have hodd : (H n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by linarith only [hreal]
      have hstart : y ≤ n := hrec 0 (Nat.zero_le _)
      have hr : 0 < r := by
        dsimp only [r, recordSlope]
        positivity
      have hcost : r ≤ 2 / 3 := by
        have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul := hu.trans (Nat.cast_le.mpr hstart : (y : ℝ) ≤ n)
        rw [hodd] at hmul
        refine le_of_mul_le_mul_right ?_ hpos
        nlinarith only [hmul, hr]
      have he : recordSlope (t + 1) (recordOdds (t + 1) n) * n =
          r * (H n : ℝ) - r / 2 := by
        rw [recordOdds, if_neg hn]
        dsimp only [r, recordSlope]
        rw [pow_succ, pow_succ, hodd]
        ring
      rw [he, Nat.cast_succ]
      constructor <;> linarith only [hl, hu, hr, hcost]

/-- Uniform multiplicity at fixed time, odd count and final record. -/
theorem record_fiber_card {X y t h : ℕ} (S : Finset ℕ)
    (hy : 0 < y) (ht : t ≤ y)
    (hs : ∀ n ∈ S, n ≤ X ∧ recordOdds t n = h ∧ y = orbit t n ∧
      ∀ i ≤ t, y ≤ orbit i n) :
    (S.card : ℝ) ≤ 1 + (t : ℝ) * X / (2 * y) := by
  by_cases hS : S.Nonempty
  · let u := S.min' hS
    let v := S.max' hS
    have hu : u ∈ S := S.min'_mem hS
    have hv : v ∈ S := S.max'_mem hS
    have huv : u ≤ v := S.min'_le v hv
    have hsub : S ⊆ Finset.Icc u v := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcard : (S.card : ℝ) + u ≤ v + 1 := by
      exact_mod_cast (show S.card + u ≤ v + 1 by omega)
    obtain ⟨huX, hud, huy, hur⟩ := hs u hu
    obtain ⟨_, hvd, hvy, hvr⟩ := hs v hv
    have hl := (record_interval t u y huy hur).1
    have hh := (record_interval t v y hvy hvr).2
    rw [hud] at hl
    rw [hvd] at hh
    have hr : 0 ≤ recordSlope t h := by unfold recordSlope; positivity
    have hbase : 2 * (y : ℝ) / 3 ≤ recordSlope t h * X := by
      have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huX : (u : ℝ) ≤ X) hr
      have he' : (t : ℝ) ≤ y := Nat.cast_le.mpr ht
      linarith only [he, he', hl]
    have hdiff : recordSlope t h * ((v : ℝ) - u) ≤ (t : ℝ) / 3 := by
      rw [mul_sub]
      linarith only [hh, hl]
    have hd : (v : ℝ) - u ≤ (t : ℝ) * X / (2 * y) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have h1 := mul_le_mul_of_nonneg_left hbase
        (sub_nonneg.mpr (Nat.cast_le.mpr huv : (u : ℝ) ≤ v))
      have h2 := mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
      linear_combination 3 * h1 + 3 * h2
    linarith only [hcard, hd]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem finite_record_cover (S I : Finset ℕ) (p : ℕ → ℕ → Prop) (b : ℕ → ℝ)
    (hcov : ∀ n ∈ S, ∃ i ∈ I, p i n)
    (hb : ∀ i ∈ I, ∀ U : Finset ℕ, U ⊆ S → (∀ n ∈ U, p i n) → (U.card : ℝ) ≤ b i) :
    (S.card : ℝ) ≤ ∑ i ∈ I, b i := by
  classical
  let F : ℕ → Finset ℕ := fun i => S.filter (p i)
  have hsub : S ⊆ I.biUnion F := by
    intro n hn
    obtain ⟨i, hi, hni⟩ := hcov n hn
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hn, hni⟩⟩
  have hc : S.card ≤ ∑ i ∈ I, (F i).card :=
    (Finset.card_le_card hsub).trans (by apply Finset.card_biUnion_le)
  calc
    (S.card : ℝ) ≤ ∑ i ∈ I, ((F i).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ i ∈ I, b i := by
      apply Finset.sum_le_sum
      intro i hi
      apply hb i hi (F i)
      · exact fun _ hn => (Finset.mem_filter.mp hn).1
      · exact fun _ hn => (Finset.mem_filter.mp hn).2

private theorem indexed_record_cover (S : Finset ℕ) (T : ℕ)
    (p : ℕ → ℕ → Prop) (b : ℝ)
    (hcov : ∀ n ∈ S, ∃ i ≤ T, p i n)
    (hb : ∀ i ≤ T, ∀ U : Finset ℕ, U ⊆ S → (∀ n ∈ U, p i n) → (U.card : ℝ) ≤ b) :
    (S.card : ℝ) ≤ ((T : ℝ) + 1) * b := by
  have h : (S.card : ℝ) ≤ ∑ _i ∈ Finset.range (T + 1), b := by
    refine finite_record_cover S (Finset.range (T + 1)) p (fun _ => b) ?_ ?_
    · intro n hn
      obtain ⟨i, hi, hin⟩ := hcov n hn
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hin⟩
    · intro i hi
      exact hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] using h

/-- Count a cover by marked records. Records need not be unique. -/
theorem record_cover_count {X T : ℕ} (S B : Finset ℕ)
    (hB : ∀ y ∈ B, 0 < y ∧ T ≤ y ∧ y ≤ X)
    (cover : ∀ n ∈ S, n ≤ X ∧ ∃ y ∈ B, ∃ t ≤ T, y = CollatzAP.orbit t n ∧
      ∀ i ≤ t, y ≤ CollatzAP.orbit i n) :
    (S.card : ℝ) ≤ ((T : ℝ) + 1)^3 * X * ∑ y ∈ B, (y : ℝ)⁻¹ := by
  let M := (T : ℝ) + 1
  let R : ℕ → ℕ → ℕ → Prop := fun y t n => y = orbit t n ∧ ∀ i ≤ t, y ≤ orbit i n
  rw [Finset.mul_sum]
  refine finite_record_cover S B (fun y n => ∃ t ≤ T, R y t n)
    (fun y => M^3 * X * (y : ℝ)⁻¹) (fun n hn => (cover n hn).2) ?_
  intro y hy U hUS hU
  obtain ⟨hy0, hTy, hyX⟩ := hB y hy
  have he : M^3 * X * (y : ℝ)⁻¹ = M * (M * (M * X / (y : ℝ))) := by
    rw [div_eq_mul_inv]
    ring
  rw [he]
  refine indexed_record_cover U T (R y) (M * (M * X / (y : ℝ))) hU ?_
  intro t ht V hVU hV
  refine indexed_record_cover V T (fun h n => recordOdds t n = h)
    (M * X / (y : ℝ)) ?_ ?_
  · intro n _
    exact ⟨recordOdds t n, (recordOdds_le t n).trans ht, rfl⟩
  intro h _ W hWV hW
  have hw : (W.card : ℝ) ≤ 1 + (t : ℝ) * X / (2 * y) := by
    apply record_fiber_card (h := h) W hy0 (ht.trans hTy)
    intro n hn
    exact ⟨(cover n (hUS (hVU (hWV hn)))).1, hW n hn, hV n (hWV hn)⟩
  refine hw.trans ?_
  have hpos : 0 < (y : ℝ) := Nat.cast_pos.mpr hy0
  have h1 : (y : ℝ) ≤ X := Nat.cast_le.mpr hyX
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t : ℝ) ≤ T)
    (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  have h3 : 0 ≤ (T : ℝ) * X := by positivity
  dsimp only [M]
  field_simp
  nlinarith only [h1, h2, h3]

end ConditionalClosure.Reciprocal20
end
