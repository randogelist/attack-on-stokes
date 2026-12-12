import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Mass

/-!
The coefficient formula is an explicit input only when relating the
finite prime averages to the continuation. The two series evaluations
below depend just on the specified coefficients and the half-plane.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Classical Topology

/-- The expected values of the ordered limits, in zero-based indexing. -/
def evaluatedRows (k n : ℕ) : ℝ :=
  if Irrational (oddValue k) then 1 / ((n : ℝ) + 1) else 1

/-- Remaining prime analysis. The constant kernel n = 0 is handled separately. -/
def PrimeLimitEvaluation : Prop :=
  ∀ k n : ℕ, ∃ row : ℕ → ℝ,
    (∀ j, Tendsto (pairAverage k (n + 1) j) atTop (𝓝 (row j))) ∧
    Tendsto row atTop (𝓝 (evaluatedRows k (n + 1)))

theorem evaluated_pairLaw (hp : PrimeLimitEvaluation) : PairLaw evaluatedRows := by
  apply pairLaw_of_limits
  intro k n
  cases n with
  | zero =>
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [pairMass_eventually_pos k j] with X hX
      exact (pairAverage_first k j X hX).symm
    · simpa [evaluatedRows] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | succ n => exact hp k n

/-- Original inner series with paper index n+1. -/
def rowTerm (c : ℕ → ℕ → ℝ) (s : ℂ) (k n : ℕ) : ℂ :=
  ((n : ℂ) + 1) ^ (1 - s) * (c k n : ℂ)

/-- Both levels of convergence are part of the definition. -/
def HasBKSeries (c : ℕ → ℕ → ℝ) (s b : ℂ) : Prop :=
  ∃ values : ℕ → ℂ, (∀ k, HasSum (rowTerm c s k) (values k)) ∧
    HasSum (fun k => (weight k : ℂ) * values k) b

theorem series_unique {c : ℕ → ℕ → ℝ} {s a b : ℂ}
    (ha : HasBKSeries c s a) (hb : HasBKSeries c s b) : a = b := by
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  have he : x = y := funext fun k => (hx k).unique (hy k)
  rw [he] at hxa
  exact hxa.unique hyb

private theorem shifted_zeta_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  have ht := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ) ^ s) 1).mpr h
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simpa only [Nat.cast_add, Nat.cast_one] using ht.hasSum

private def rowValue (s : ℂ) (k : ℕ) : ℂ :=
  if Irrational (oddValue k) then riemannZeta s else riemannZeta (s - 1)

private theorem inner_sum (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (rowTerm evaluatedRows s k) (rowValue s k) := by
  by_cases hk : Irrational (oddValue k)
  · have hrow : rowTerm evaluatedRows s k =
        fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
      funext n
      have hx : (n : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (show n + 1 ≠ 0 by omega)
      have hp := Complex.natCast_add_one_cpow_ne_zero n s
      simp only [rowTerm, evaluatedRows, if_pos hk, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
      rw [Complex.cpow_sub 1 s hx, Complex.cpow_one]
      field_simp <;> ring
    rw [hrow, rowValue, if_pos hk]
    exact shifted_zeta_sum (by linarith)
  · have hrow : rowTerm evaluatedRows s k =
        fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s - 1) := by
      funext n
      simp only [rowTerm, evaluatedRows, if_neg hk, Complex.ofReal_one, mul_one]
      rw [show (1 : ℂ) - s = -(s - 1) by ring, Complex.cpow_neg, one_div]
    rw [hrow, rowValue, if_neg hk]
    apply shifted_zeta_sum
    rw [Complex.sub_re, Complex.one_re]
    linarith

/-- Explicit continuation derived from the evaluated coefficients. -/
def mixture (s : ℂ) : ℂ := blend parameter s / 4

theorem mixture_eq (s : ℂ) :
    mixture s = (1 / 4 - (rho : ℂ)) * riemannZeta s +
      (rho : ℂ) * riemannZeta (s - 1) := by
  unfold mixture blend parameter
  push_cast
  ring

theorem evaluated_series {s : ℂ} (hs : 2 < s.re) :
    HasBKSeries evaluatedRows s (mixture s) := by
  refine ⟨rowValue s, fun k => inner_sum k hs, ?_⟩
  have hw : HasSum (fun k => (weight k : ℂ)) ((1 / 4 : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr weight_total
  have hr : HasSum (fun k => (exceptionWeight k : ℂ)) (rho : ℂ) :=
    Complex.hasSum_ofReal.mpr exception_summable.hasSum
  have hsum := (hw.mul_right (riemannZeta s)).add
    (hr.mul_right (riemannZeta (s - 1) - riemannZeta s))
  have hterms : (fun k => (weight k : ℂ) * rowValue s k) =
      fun k => (weight k : ℂ) * riemannZeta s +
        (exceptionWeight k : ℂ) * (riemannZeta (s - 1) - riemannZeta s) := by
    funext k
    by_cases hk : Irrational (oddValue k)
    · simp [rowValue, exceptionWeight, hk]
    · simp only [rowValue, exceptionWeight, if_neg hk]
      ring
  have hvalue : mixture s = ((1 / 4 : ℝ) : ℂ) * riemannZeta s +
      (rho : ℂ) * (riemannZeta (s - 1) - riemannZeta s) := by
    rw [mixture_eq]
    push_cast
    ring
  rw [hterms, hvalue]
  exact hsum

end BKQ
end
