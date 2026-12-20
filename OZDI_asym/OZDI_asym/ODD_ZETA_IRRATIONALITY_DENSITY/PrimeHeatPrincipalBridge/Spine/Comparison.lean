import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Infimum
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Calibration
import Mathlib.Data.Fintype.BigOperators

/-! A comparison of finite cutoffs via the same polynomial.
For the two-size result only the two row realizations are required. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

variable {d n m : ℕ}

def extendCoeff (q : Fin d → ℝ) (i : ℕ) : ℝ :=
  if hi : i < d then q ⟨i,hi⟩ else 0

def pad (q : Fin d → ℝ) (n : ℕ) (i : Fin n) : ℝ := extendCoeff q i.val

def coeffMass (q : Fin d → ℝ) : ℝ := ∑ i, (q i)^2

theorem coeffMass_nonneg (q : Fin d → ℝ) : 0 ≤ coeffMass q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem padded_sum {A : Type*} [AddCommMonoid A]
    (q : Fin d → ℝ) (hd : d ≤ n) (f : ℕ → ℝ → A) (hf : ∀ i, f i 0 = 0) :
    (∑ i : Fin n, f i.val (pad q n i)) = ∑ i : Fin d, f i.val (q i) := by
  let g (i : ℕ) := f i (extendCoeff q i)
  have he : (∑ i : Fin d, g i.val) = ∑ i : Fin d, f i.val (q i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [g, extendCoeff, i.isLt]
  change (∑ i : Fin n, g i.val) = _
  rw [← he, Fin.sum_univ_eq_sum_range g n, Fin.sum_univ_eq_sum_range g d]
  symm
  apply Finset.sum_subset (Finset.range_mono hd)
  intro i _ hi
  have hn : ¬ i < d := fun h => hi (Finset.mem_range.mpr h)
  simp only [g, extendCoeff, dif_neg hn, hf]

theorem polynomial_pad (q : Fin d → ℝ) (hd : d ≤ n) (z : ℂ) :
    polynomial (pad q n) z = polynomial q z :=
  padded_sum q hd (fun i a => (a : ℂ) * z^i) (by intro i; simp)

theorem coeffMass_pad (q : Fin d → ℝ) (hd : d ≤ n) :
    coeffMass (pad q n) = coeffMass q :=
  padded_sum q hd (fun _ a => a^2) (by intro i; simp)

theorem Residual.padded {q : Fin d → ℝ} {E : ℝ} (h : Residual q E)
    (hd : d ≤ n) : Residual (pad q n) E := by
  obtain ⟨c, he, hv⟩ := h
  refine ⟨c, he, ?_⟩
  intro s hs
  rw [polynomial_pad q hd]
  exact hv s hs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {hn : 0 < n} {hm : 0 < m} {U V : Fin n → H} {U' V' : Fin m → K}

/-- The constants use 8 < (99/35)^2. The original penalty remains 3/n. -/
theorem Rows.trial_bounds (h : Rows hn U V) {q : Fin n → ℝ} {E : ℝ}
    (hr : Residual q E) :
    E + (6/35) * (coeffMass q / (n:ℝ)) ≤ trialValue hn q ∧
    trialValue hn q ≤ E + (204/35) * (coeffMass q / (n:ℝ)) := by
  obtain ⟨c, hc, he, hv⟩ := h.coeff q
  have hE := hr.unique (residual_of_product hn q hc he hv)
  have herr : |‖combine U q‖^2 - gramForm (finiteGramX n) q q| ≤
      (99/35) / (n:ℝ) * coeffMass q := by
    rw [← h.gram q]
    simpa only [combine, coeffMass, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using
      row_norm_error hn (fun i => (q i : ℂ)) U V h.full h.finite h.tail
  have scale (r : ℝ) : r / (n:ℝ) * coeffMass q = r * (coeffMass q / (n:ℝ)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [scale] at herr
  have ht : trialValue hn q =
      1 - 2*q ⟨0,hn⟩ + gramForm (finiteGramX n) q q + 3*(coeffMass q/(n:ℝ)) := by
    rw [← scale 3] <;> rfl
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  constructor <;> linarith only [ht, hE, hlo, hhi]

/-- Every residual is a trial at each larger cutoff, with an explicit error. -/
theorem Rows.compare_residual (h : Rows hn U V) {q : Fin d → ℝ} {E : ℝ}
    (hr : Residual q E) (hd : d ≤ n) :
    defect n ≤ E + (204/35) * (coeffMass q / (n:ℝ)) := by
  have hb := (h.trial_bounds (hr.padded hd)).2
  rw [coeffMass_pad q hd] at hb
  exact (h.defect_le_trial _).trans hb

theorem Rows.hardyDefect_le (h : Rows hn U V) : hardyDefect ≤ defect n := by
  obtain ⟨q, E, hr, hq⟩ := h.optimal
  exact hr.defect_le.trans hq

/-- The first coordinate of the optimizer is 1 minus the defect.
Keeping just this one coordinate in the mass gives a smaller certificate. -/
def correctedDefect (k : ℕ) : ℝ :=
  defect k - (6/35) * ((1-defect k)^2 / (k:ℝ))

theorem Rows.corrected_upper (h : Rows hn U V) : hardyDefect ≤ correctedDefect n := by
  have hr : 0 < 3 / (n:ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  let o : Fin n := ⟨0,hn⟩
  let q := gramOptimizer (finiteGramX n) (3 / (n:ℝ)) o
  have hq : trialValue hn q = defect n := by
    rw [defect, dif_pos hn]
    exact (gram_optimizer (finiteGramX_symm n) h.lower hr).1
  have h0 : 1 - defect n = q o := by
    rw [defect, dif_pos hn, sub_sub_cancel] <;> rfl
  have hm : (1 - defect n)^2 ≤ coeffMass q := by
    rw [h0]
    exact Finset.single_le_sum (f := fun i => (q i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ o)
  obtain ⟨E, he, _⟩ := h.trial q
  rw [correctedDefect, le_sub_iff_add_le]
  exact (add_le_add he.defect_le
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Nat.cast_nonneg n))
      (by norm_num : (0:ℝ) ≤ 6/35))).trans ((h.trial_bounds he).1.trans_eq hq)

theorem corrected_le (k : ℕ) : correctedDefect k ≤ defect k :=
  sub_le_self _ (mul_nonneg (by norm_num)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)))

theorem corrected_lt (hn : 0 < n) (hs : defect n < 1) : correctedDefect n < defect n :=
  sub_lt_self _ (mul_pos (by norm_num)
    (div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (Nat.cast_pos.mpr hn)))

private theorem ratio_transfer {B : ℝ} (hb : 0 ≤ B)
    (hn : 0 < n) (hm : 0 < m) (hsize : 34*n ≤ m) :
    (204/35) * (B / (m:ℝ)) ≤ (6/35) * (B / (n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hs : 34 * (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hsize
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hm' hn']
  nlinarith only [mul_le_mul_of_nonneg_left hs hb]

/-- Different normed spaces are allowed at the two cutoffs. The only
shared analytic object is the polynomial residual. -/
theorem trial_transfer_34 (h : Rows hn U V) (h' : Rows hm U' V')
    (hsize : 34*n ≤ m) (q : Fin n → ℝ) :
    trialValue hm (pad q m) ≤ trialValue hn q := by
  have hnm : n ≤ m := by omega
  obtain ⟨E, hr, _⟩ := h.trial q
  have hup := (h'.trial_bounds (hr.padded hnm)).2
  rw [coeffMass_pad q hnm] at hup
  exact hup.trans ((add_le_add (le_refl E)
    (ratio_transfer (coeffMass_nonneg q) hn hm hsize)).trans (h.trial_bounds hr).1)

theorem defect_transfer_34 (h : Rows hn U V) (h' : Rows hm U' V')
    (hsize : 34*n ≤ m) : defect m ≤ defect n := by
  have hr : 0 < 3 / (n:ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  let q := gramOptimizer (finiteGramX n) (3 / (n:ℝ)) ⟨0,hn⟩
  have hq : trialValue hn q = defect n := by
    rw [defect, dif_pos hn]
    exact (gram_optimizer (finiteGramX_symm n) h.lower hr).1
  exact (h'.defect_le_trial (pad q m)).trans
    ((trial_transfer_34 h h' hsize q).trans_eq hq)

end PrimeRadialHeatIsometry.PrincipalBridge

end
