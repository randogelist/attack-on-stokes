import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Prefix

/-!
# WX-06. Split the real prefix at zero

The index n represents the whole cell [n,n+1). The shift to n+1
in the prefix is essential. The factor two matches the reflected product.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Topology ComplexConjugate ComplexOrder

variable {E : ℕ → ℂ}

def prefixMass (E : ℕ → ℂ) (n : ℕ) : ℝ := 2 * prefixReal E (n+1)

def prefixPlus (E : ℕ → ℂ) (n : ℕ) : ℂ := ↑(max (prefixMass E n) 0)

def prefixMinus (E : ℕ → ℂ) (n : ℕ) : ℂ := ↑(max (-prefixMass E n) 0)

theorem prefixPlus_nonneg (E : ℕ → ℂ) : 0 ≤ prefixPlus E := by
  intro n
  exact Complex.zero_le_real.mpr (le_max_right (prefixMass E n) 0)

theorem prefixPlus_zero (E : ℕ → ℂ) : prefixPlus E 0 = 0 := by
  simp [prefixPlus, prefixMass, prefixReal]

theorem prefixMinus_zero (E : ℕ → ℂ) : prefixMinus E 0 = 0 := by
  simp [prefixMinus, prefixMass, prefixReal]

theorem prefix_split (E : ℕ → ℂ) (n : ℕ) :
    (prefixPlus E - prefixMinus E) n = (prefixMass E n : ℂ) := by
  rw [Pi.sub_apply, prefixPlus, prefixMinus, ← Complex.ofReal_sub]
  congr 1
  rcases le_total 0 (prefixMass E n) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

theorem prefix_step (E : ℕ → ℂ) (n : ℕ) :
    (prefixPlus E - prefixMinus E) (n+1) - (prefixPlus E - prefixMinus E) n =
      twiceReal E (n+1) := by
  rw [prefix_split, prefix_split, prefixMass, prefixMass, prefixReal, prefixReal,
    Finset.sum_range_succ, if_neg (Nat.succ_ne_zero n)]
  apply Complex.ext
  · simp [twiceReal]
    ring
  · simp [twiceReal]

/-- The lower estimate is used only here. No control of positive spikes is needed. -/
theorem Lower.minus_abscissa (h : Lower E) :
    LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  let ε := (y-5/2)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hy)
  obtain ⟨C, hC, hc⟩ := h ε he
  let a := (1:ℝ)/2 + ε
  have ha : 0 < a := add_pos (by norm_num) he
  apply LSeriesSummable_of_isBigO_rpow (x := a+1+1)
  · rw [Complex.ofReal_re]
    dsimp [a, ε]
    linarith
  rw [add_sub_cancel_right, Asymptotics.isBigO_iff]
  refine ⟨2*C * (2:ℝ)^(a+1), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hc, eventually_ge_atTop 1]
    with n hn hn1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
  have low : -(C * (↑(n+1 : ℕ) : ℝ)^a) * ↑(n+1 : ℕ) ≤ prefixReal E (n+1) :=
    (le_div_iff₀ hp).mp hn
  rw [prefixMinus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(a+1))]
  calc
    _ ≤ 2*C * (↑(n+1 : ℕ) : ℝ)^(a+1) := by
      refine max_le ?_ (by positivity)
      rw [prefixMass, Real.rpow_add hp, Real.rpow_one]
      linarith only [low]
    _ ≤ 2*C * (2*(n:ℝ))^(a+1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow hp.le (by push_cast; linarith) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)]
      ring

/-- Weight every summand before taking the prefix. This saves one full power of n. -/
theorem prefix_growth {x : ℝ} (hx : 0 < x) (h : LSeriesSummable E x) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → |prefixMass E n| ≤ C * (n:ℝ)^x := by
  let u := fun k => ‖LSeries.term E x k‖
  have hu : Summable u := (show Summable (LSeries.term E x) from h).norm
  refine ⟨2 * ∑' k, u k, ?_⟩
  intro n _
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      |if k = 0 then (0:ℝ) else (E k).re| ≤ u k * (n:ℝ)^x := by
    by_cases hz : k = 0
    · simp [hz, u]
    rw [if_neg hz]
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc
      _ ≤ ‖E k‖ := Complex.abs_re_le_norm _
      _ = u k * (k:ℝ)^x := by
        dsimp only [u]
        rw [LSeries.norm_term_eq, if_neg hz, Complex.ofReal_re,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp x).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hkn hx.le) (norm_nonneg _)
  rw [prefixMass, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold prefixReal
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (hu.sum_le_tsum _ (fun k _ => norm_nonneg _)) (by positivity)

theorem prefixPlus_abscissa {x : ℝ} (hx : 0 < x) (h : LSeriesSummable E x) :
    LSeries.abscissaOfAbsConv (prefixPlus E) ≤ ((x+1 : ℝ) : EReal) := by
  obtain ⟨C, hc⟩ := prefix_growth hx h
  have hb : ∃ D, ∀ n ≠ 0, ‖prefixPlus E n‖ ≤ D * (n:ℝ)^x := by
    refine ⟨C, fun n hn => ?_⟩
    rw [prefixPlus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hc n hn)
  simpa only [EReal.coe_add, EReal.coe_one] using
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hb

end Secondgen.Admission.OddURH.WX06

end
