import AlgebraicNormality.Spine.Deviation
import AlgebraicNormality.Spine.Words

/-! A mean-one product over all words, with two signs to detect absolute bias. -/
noncomputable section
namespace AlgebraicNormality.Analytic
open Finset Filter Topology
set_option autoImplicit false

def testProd {α : Type} {m : ℕ} (g : α → ℝ) (t : ℝ) (v : Fin m → α) : ℝ :=
  ∏ j, (1 + t * g (v j))

def detector {α : Type} {m : ℕ} (g : α → ℝ) (t : ℝ) (v : Fin m → α) : ℝ :=
  testProd g t v + testProd (fun a => -g a) t v

private lemma prod_nonneg' {α : Type} {m : ℕ} {g : α → ℝ}
    (hg : ∀ a, |g a| ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1) (v : Fin m → α) :
    0 ≤ testProd g t v := by
  apply Finset.prod_nonneg
  intro j _
  have hu := (abs_le.mp (hg (v j))).1
  linarith [mul_le_mul_of_nonneg_left hu ht.le]

lemma detector_nonneg {α : Type} {m : ℕ} {g : α → ℝ}
    (hg : ∀ a, |g a| ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1) (v : Fin m → α) :
    0 ≤ detector g t v :=
  add_nonneg (prod_nonneg' hg ht ht' v)
    (prod_nonneg' (g := fun a => -g a) (fun a => by simpa using hg a) ht ht' v)

theorem detector_mass {b r : ℕ} {g : Word b r → ℝ} (hzero : ∑ a, g a = 0)
    (t : ℝ) (m : ℕ) :
    ∑ v : Fin m → Word b r, detector g t v = 2 * (horizon b r m : ℝ) := by
  have one (u : Word b r → ℝ) (hu : ∑ a, u a = 0) :
      ∑ v : Fin m → Word b r, testProd u t v = (horizon b r m : ℝ) := by
    have hmass : ∑ a, (1 + t * u a) = ((b ^ r : ℕ) : ℝ) := by
      rw [sum_add_distrib, ← mul_sum, hu, mul_zero, add_zero]
      simp [Word, Fintype.card_fun]
    unfold testProd
    rw [← Fintype.sum_pow (fun a => 1 + t * u a) m, hmass]
    simp only [horizon, Nat.cast_pow]
  unfold detector
  rw [sum_add_distrib, one g hzero,
    one (fun a => -g a) (by rw [sum_neg_distrib, hzero, neg_zero]), two_mul]

theorem sum_under_cap {α : Type} [Fintype α] [DecidableEq α] (U : Finset ℕ)
    (v : ℕ → α) (F : α → ℝ) (hF : ∀ a, 0 ≤ F a) {L : ℕ}
    (hc : ∀ a, (U.filter (fun i => v i = a)).card ≤ L) :
    ∑ i ∈ U, F (v i) ≤ (L : ℝ) * ∑ a, F a := by
  rw [← Finset.sum_fiberwise' U v F, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc a) (hF a)

private lemma avg_abs_bound {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ)
    (hu : ∀ j, |u j| ≤ 1) :
    |(∑ j, u j) / (m : ℝ)| ≤ 1 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (1 : ℝ) := sum_le_sum (fun j _ => hu j)
    _ = _ := by simp

/-- Only one choice of parameters is needed for all lengths and all words. -/
theorem detector_bound {α : Type} {g : α → ℝ} (hg : ∀ a, |g a| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t c : ℝ, 0 < t ∧ t < 1 ∧ 0 < c ∧
      ∀ (m : ℕ), 0 < m → ∀ v : Fin m → α,
        |(∑ j, g (v j)) / (m : ℝ)| ≤ ε + detector g t v / Real.exp (c * m) := by
  obtain ⟨t,c,ht,ht',hc,hdet⟩ := exponential_detector he
  refine ⟨t,c,ht,ht',hc,?_⟩
  intro m hm v
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos := Real.exp_pos (c * (m : ℝ))
  have hle := avg_abs_bound hm (fun j => g (v j)) (fun j => hg (v j))
  by_cases h : |(∑ j, g (v j)) / (m : ℝ)| ≤ ε
  · exact h.trans (le_add_of_nonneg_right
      (div_nonneg (detector_nonneg hg ht ht' v) hpos.le))
  have hbig : ε * (m : ℝ) ≤ |∑ j, g (v j)| := by
    rw [abs_div, abs_of_pos hp] at h
    exact ((lt_div_iff₀ hp).mp (lt_of_not_ge h)).le
  have hge : Real.exp (c * m) ≤ detector g t v := by
    have hg' : ∀ a, |-g a| ≤ 1 := fun a => by simpa using hg a
    unfold detector
    rw [abs_eq_max_neg] at hbig
    rcases le_max_iff.mp hbig with hs | hs
    · exact le_add_of_le_of_nonneg
        (hdet m (fun j => g (v j)) (fun j => hg (v j)) hs)
        (prod_nonneg' (g := fun a => -g a) hg' ht ht' v)
    · apply le_add_of_nonneg_of_le (prod_nonneg' hg ht ht' v)
      apply hdet m (fun j => -g (v j)) (fun j => hg' (v j))
      rw [sum_neg_distrib]
      exact hs
  exact hle.trans (le_add_of_nonneg_of_le he.le ((one_le_div hpos).mpr hge))

/-- The finite estimate keeps the loss from the discarded positions separate. -/
theorem finite_bias {b r : ℕ} (hb : 2 ≤ b) (x : ℝ) (hr : 0 < r)
    (g : Word b r → ℝ) (hg : ∀ a, |g a| ≤ 1) (hz : ∑ a, g a = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m L : ℕ), 0 < m → ∀ U : Finset ℕ,
      U ⊆ range (horizon b r m) →
      (∀ w : Word b (r*m), (U.filter (fun i => digits hb x (r*m) i = w)).card ≤ L) →
      mean (horizon b r m) (fun i =>
        |blockAvg r m (fun n => g (digits hb x r n)) i|) ≤
          ε + (((range (horizon b r m) \ U).card : ℝ) / ↑(horizon b r m) +
            2 * (L : ℝ) / Real.exp (c * m)) := by
  obtain ⟨t,c,ht,ht',hc,hd⟩ := detector_bound hg he
  refine ⟨c, hc, ?_⟩
  intro m L hm U hu hcap
  let N := horizon b r m
  let v := blocks hb x r m
  let a := fun i => |blockAvg r m (fun n => g (digits hb x r n)) i|
  have hN : (0 : ℝ) < N := by
    have hb' : 0 < b := by omega
    unfold N horizon
    positivity
  have ha (i : ℕ) : a i = |(∑ j, g (v i j)) / (m : ℝ)| := by
    unfold a blockAvg mean
    rw [← Fin.sum_univ_eq_sum_range] <;> rfl
  have hsmall : (∑ i ∈ range N \ U, a i) ≤ ((range N \ U).card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range N \ U, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [ha]
        exact avg_abs_bound hm (fun j => g (v i j)) (fun j => hg _)
      _ = _ := by simp
  have hdet := sum_under_cap U v (detector g t) (detector_nonneg hg ht ht')
    (blocks_cap hr hcap)
  rw [detector_mass hz] at hdet
  have hu' : (U.card : ℝ) ≤ N := by
    have hcard : U.card ≤ N := by simpa only [card_range] using card_le_card hu
    exact_mod_cast hcard
  have hkept : (∑ i ∈ U, a i) ≤
      (N : ℝ) * ε + (L : ℝ) * (2 * (N : ℝ)) / Real.exp (c * m) := by
    calc
      _ ≤ ∑ i ∈ U, (ε + detector g t (v i) / Real.exp (c * m)) := by
        exact sum_le_sum fun i _ => (ha i).le.trans (hd m hm (v i))
      _ = U.card * ε + (∑ i ∈ U, detector g t (v i)) / Real.exp (c * m) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_div]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hu' he.le)
        (div_le_div_of_nonneg_right hdet (Real.exp_pos _).le)
  change (∑ i ∈ range N, a i) / (N : ℝ) ≤ ε + (((range N \ U).card : ℝ) / ↑N +
    2 * (L : ℝ) / Real.exp (c * m))
  rw [← Finset.sum_sdiff hu, div_le_iff₀ hN]
  refine (add_le_add hsmall hkept).trans ?_
  exact le_of_eq (by field_simp <;> ring)

end AlgebraicNormality.Analytic
end
