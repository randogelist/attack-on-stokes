import ValuationBound

noncomputable section
open scoped BigOperators
namespace CollatzAV

def qfactor (u : ℕ) : ℝ := (3 * (u : ℝ) + 1) / (4 * (u : ℝ))
def Qseq : ℕ → ℕ → ℝ
  | 0, n => oddPart n
  | T + 1, n => Qseq T n * qfactor (orbit T n)
def Pseq (T n : ℕ) : ℝ := (oddPart n : ℝ) - Qseq T n

theorem qfactor_pos {u : ℕ} (hu : 0 < u) : 0 < qfactor u := by
  have h : (0 : ℝ) < u := by exact_mod_cast hu
  unfold qfactor
  positivity

theorem qfactor_le_one {u : ℕ} (hu : 0 < u) : qfactor u ≤ 1 := by
  have h : (1 : ℝ) ≤ u := by exact_mod_cast hu
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (u : ℝ))).mpr
  linarith

theorem qfactor_nonterminal_bound {u : ℕ} (hu : 3 ≤ u) : qfactor u ≤ 5 / 6 := by
  have h : (3 : ℝ) ≤ u := by exact_mod_cast hu
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (u : ℝ))).mpr
  linarith

theorem Qseq_pos {n : ℕ} (hn : 0 < n) (T : ℕ) : 0 < Qseq T n := by
  induction T with
  | zero =>
    change (0 : ℝ) < (oddPart n : ℝ)
    exact_mod_cast oddPart_pos hn
  | succ T ih => exact mul_pos ih (qfactor_pos (orbit_pos hn T))

theorem Q_PRODUCT_IDENTITY (T n : ℕ) :
    Qseq T n = (oddPart n : ℝ) * ∏ t ∈ Finset.range T, qfactor (orbit t n) := by
  induction T with
  | zero => simp [Qseq]
  | succ T ih => simp [Qseq, ih, Finset.prod_range_succ, mul_assoc]

theorem QP_CONSERVATION (T n : ℕ) : Qseq T n + Pseq T n = oddPart n := by
  unfold Pseq
  ring

theorem P_STEP_TRANSFER (T n : ℕ) :
    Pseq (T + 1) n - Pseq T n = Qseq T n - Qseq (T + 1) n := by
  unfold Pseq
  ring

theorem Q_VALUATION_IDENTITY {n : ℕ} (hn : 0 < n) (T : ℕ) :
    (4 : ℝ) ^ T * Qseq T n = (2 : ℝ) ^ cumulativeValuation T n * (orbit T n : ℝ) := by
  induction T with
  | zero => simp [Qseq, cumulativeValuation]
  | succ T ih =>
    have hu : (0 : ℝ) < orbit T n := by exact_mod_cast orbit_pos hn T
    have hs : (2 : ℝ) ^ valuation (orbit T n) * (syracuse (orbit T n) : ℝ) =
        3 * (orbit T n : ℝ) + 1 := by exact_mod_cast valuation_seam (orbit T n)
    have hcum : cumulativeValuation (T + 1) n =
        cumulativeValuation T n + valuation (orbit T n) := by
      simp [cumulativeValuation, Finset.sum_range_succ]
    calc
      (4 : ℝ) ^ (T + 1) * Qseq (T + 1) n =
          ((4 : ℝ) ^ T * Qseq T n) * (4 * qfactor (orbit T n)) := by
        simp only [Qseq, pow_succ]
        ring
      _ = ((2 : ℝ) ^ cumulativeValuation T n * (orbit T n : ℝ)) *
          (4 * qfactor (orbit T n)) := by rw [ih]
      _ = (2 : ℝ) ^ cumulativeValuation T n * (3 * (orbit T n : ℝ) + 1) := by
        unfold qfactor
        field_simp
      _ = (2 : ℝ) ^ cumulativeValuation T n *
          ((2 : ℝ) ^ valuation (orbit T n) * (syracuse (orbit T n) : ℝ)) := by rw [hs]
      _ = (2 : ℝ) ^ cumulativeValuation (T + 1) n * (orbit (T + 1) n : ℝ) := by
        rw [hcum, pow_add, orbit_succ]
        ring

theorem stepLoss_eq_neg_log_q {u : ℕ} (hu : 0 < u) :
    stepLoss u = -Real.log (qfactor u) := by
  have h : (0 : ℝ) < u := by exact_mod_cast hu
  unfold stepLoss qfactor
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
  ring

theorem Q_LOG_IDENTITY {n : ℕ} (hn : 0 < n) (T : ℕ) :
    Real.log (Qseq T n) = Real.log (oddPart n : ℝ) - totalLoss T n := by
  induction T with
  | zero => simp [Qseq, totalLoss]
  | succ T ih =>
    rw [Qseq, Real.log_mul (ne_of_gt (Qseq_pos hn T))
      (ne_of_gt (qfactor_pos (orbit_pos hn T))), ih]
    simp only [totalLoss, Finset.sum_range_succ]
    rw [stepLoss_eq_neg_log_q (orbit_pos hn T)]
    ring

theorem Q_CONTRACTION_ON_BAD {n : ℕ} (hb : Bad n) (T : ℕ) :
    Qseq T n ≤ (oddPart n : ℝ) * (5 / 6 : ℝ) ^ T := by
  induction T with
  | zero => simp [Qseq]
  | succ T ih =>
    have hu : 3 ≤ orbit T n := orbit_nonterminal_ge_three hb.1 (fun h => hb.2 ⟨T, h⟩)
    calc
      Qseq (T + 1) n = Qseq T n * qfactor (orbit T n) := rfl
      _ ≤ ((oddPart n : ℝ) * (5 / 6 : ℝ) ^ T) * (5 / 6 : ℝ) :=
        mul_le_mul ih (qfactor_nonterminal_bound hu)
          (le_of_lt (qfactor_pos (orbit_pos hb.1 T))) (by positivity)
      _ = (oddPart n : ℝ) * (5 / 6 : ℝ) ^ (T + 1) := by rw [pow_succ, mul_assoc]

end CollatzAV
