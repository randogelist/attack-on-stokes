import FRONTIER10A.Spine.Prefix
import FRONTIER10A.Spine.Limiting
import FRONTIER10A.Spine.Dual
import FRONTIER10A.Spine.Negative

/-! C07 and C10 use the very same signed rational form.
Only a genuine failed grid, not rejection on a partial dictionary,
can be fed into the project's size descent here. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A.C10

open S01Core

theorem main {c : Code} {m : ℕ} {xs : List Atom} (h : check c m xs = true) :
    Pass c m ∧ ∀ v : Fin m → ℚ,
      7 / (11 * (m : ℚ)^2) * (∑ i : Fin m, (v i)^2) ≤ form c m v :=
  ⟨pass_of_check h, fit_margin ((check_iff c m xs).mp h)⟩

/-- Use ordinary Fit with the two scalar rounding estimates of the paper.
The rational TightFit theorem in Prefix needs neither estimate. -/
theorem ordinary_prefix_margin (x : Registry.Row) {m n : ℕ} {xs : List Atom}
    (hn : 0 < n) (hnm : n ≤ m) (rn : Rounding x n) (rm : Rounding x m)
    (hf : Fit x.code m xs) (v : Fin n → ℚ) :
    2 / (11 * (n : ℚ)^2) * (∑ i, (v i)^2) ≤ form x.code n v := by
  let f : ℕ → ℝ := fun i => signal xs i
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hi : 1 / (m : ℝ)^3 ≤ 1 / (n : ℝ)^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ np.le hle 3)
  have he (i : Fin n) : |(sample x.code n i.val : ℝ) - f i.val| ≤
      (9/2 : ℝ) / (n : ℝ)^3 := by
    let j : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
    have r₁ := rn i
    have r₂ : |(sample x.code m i.val : ℝ) - limiting x i.val| ≤
        (5/4 : ℝ) / (m : ℝ)^3 := rm j
    have r₃ : |(sample x.code m i.val : ℝ) - f i.val| ≤ 2 / (m : ℝ)^3 := by
      have hh : |sample x.code m i.val - signal xs i.val| ≤ 2 / (m : ℚ)^3 :=
        hf.2.2.2 j
      dsimp only [f]
      exact_mod_cast hh
    rw [abs_sub_comm] at r₂
    calc
      _ ≤ |(sample x.code n i.val : ℝ) - (sample x.code m i.val : ℝ)| +
          |(sample x.code m i.val : ℝ) - f i.val| := abs_sub_le _ _ _
      _ ≤ (5/4 : ℝ) / (n : ℝ)^3 + (5/4 : ℝ) / (m : ℝ)^3 + 2 / (m : ℝ)^3 :=
        add_le_add ((abs_sub_le _ (limiting x i.val) _).trans (add_le_add r₁ r₂)) r₃
      _ = 5/4 * (1 / (n : ℝ)^3) + 13/4 * (1 / (m : ℝ)^3) := by ring
      _ ≤ 5/4 * (1 / (n : ℝ)^3) + 13/4 * (1 / (n : ℝ)^3) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num))
      _ = _ := by ring
  -- Return to rational arithmetic before summing the quadratic form.
  have hq (i : Fin n) : |sample x.code n i.val - signal xs i.val| ≤
      (9/2 : ℚ) / (n : ℚ)^3 := by
    have h := he i
    dsimp only [f] at h
    exact_mod_cast h
  have hb := form_margin_at x.code n hn (signal xs) (9/2) (by norm_num) hq v
  rw [show (11 : ℚ) - 2 * (9/2) = 2 by norm_num] at hb
  exact le_trans (le_add_of_nonneg_left (energy_nonneg v xs hf.2.2.1)) hb

/-- A negative direction contradicts all later ordinary fits after
doubling. The tight prefix estimate removes the doubling for tight fits. -/
theorem excludes_fits (x : Registry.Row) (hs : StageOne.Size x) {m : ℕ}
    (hm : x.cutoff ≤ m) (bad : ¬ Pass x.code m) :
    (∀ n : ℕ, 2*m ≤ n → ∀ xs : List Atom, ¬ Fit x.code n xs) ∧
    (∀ n : ℕ, m ≤ n → ∀ xs : List Atom, ¬ TightFit x.code n xs) := by
  constructor
  · intro n hn xs hf
    exact StageOne.excludes_late x hs m hm bad n hn (pass_of_fit hf)
  · intro n hn xs ht
    exact bad (pass_through x hs hm hn ht)

theorem excludes_of_hit (x : Registry.Row) (hs : StageOne.Size x) {m k : ℕ}
    (hm : x.cutoff ≤ m) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hh : (C07.hits x.code h p v).Nonempty) :
    (∀ n : ℕ, 2*m ≤ n → ∀ xs : List Atom, ¬ Fit x.code n xs) ∧
    (∀ n : ℕ, m ≤ n → ∀ xs : List Atom, ¬ TightFit x.code n xs) :=
  excludes_fits x hs hm (C07.firstVector_spec x.code h p v hh).2

/-- This conclusion uses the fixed zeta anchor. It does not assert a hit. -/
theorem zeta_hit_excludes_stageOne {F : TheEndOfRH.RHFamilyData}
    (P : Registry.Providers F) {m k : ℕ} (hm : Registry.zeta.cutoff ≤ m)
    (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hh : (C07.hits Registry.zeta.code h p v).Nonempty) :
    ¬ StageOne.Goal P := by
  intro hgoal
  exact (C07.firstVector_spec _ h p v hh).2
    (StageOne.test_to_pass _ StageOne.zeta_admissible
      (StageOne.zeta_test_necessary P hgoal) m hm)

end URHConditional.FRONTIER10A.C10
