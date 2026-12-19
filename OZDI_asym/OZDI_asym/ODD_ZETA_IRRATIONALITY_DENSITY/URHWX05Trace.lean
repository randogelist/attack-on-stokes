import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Strip
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCompactTest
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# WX-05. From finite full sums to the off-axis integral

Finite sets may depend on the object, anchor, initial set and tolerance.
Positivity upgrades cofinal approximation to unconditional summation.
The compact tests then tend to the axis part at each fixed anchor.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter MeasureTheory TheEndOfRH LanglandsAssembly LanglandsAssembly.PLSIAxiomatic
open scoped Topology ENNReal

/-- A disk estimate can supply T by taking a sufficiently large admissible
radius. One need not choose nested disks or enumerate tied zeros. -/
def Exhausts {ι : Type*} (w : ι → ℝ) (r : ℝ) : Prop :=
  ∀ S : Finset ι, ∀ ε : ℝ, 0 < ε →
    ∃ T : Finset ι, S ⊆ T ∧ |(∑ i ∈ T, w i) - r| < ε

theorem exhausts_iff {ι : Type*} {w : ι → ℝ} {r : ℝ} (hw : ∀ i, 0 ≤ w i) :
    Exhausts w r ↔ HasSum w r := by
  classical
  change Exhausts w r ↔
    Tendsto (fun S : Finset ι => ∑ i ∈ S, w i) atTop (𝓝 r)
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    have upper (S : Finset ι) : ∑ i ∈ S, w i ≤ r := by
      by_contra! hlt
      obtain ⟨T, hST, ht⟩ := h S _ (sub_pos.mpr hlt)
      have hl : ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => hw i)
      exact (abs_lt.mp ht).2.not_ge (sub_le_sub hl le_rfl)
    obtain ⟨T, _, ht⟩ := h ∅ ε he
    filter_upwards [eventually_ge_atTop T] with S hTS
    have hl : ∑ i ∈ T, w i ≤ ∑ i ∈ S, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS (fun i _ _ => hw i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨(abs_lt.mp ht).1.trans_le (sub_le_sub hl le_rfl),
      lt_of_le_of_lt (sub_nonpos.mpr (upper S)) he⟩
  · intro h S ε he
    obtain ⟨T, hT, hST⟩ := ((h ε he).and (eventually_ge_atTop S)).exists
    exact ⟨T, hST, by simpa only [Real.dist_eq] using hT⟩

variable (H : StripLFamily) (m : H.Object)

def fullTerm (j : ℕ) (s : Mark H m) : ℝ :=
  (multiplicity H m s : ℝ) * ((oddAnchor j - (point s.val).1) /
    ((oddAnchor j - (point s.val).1)^2 + (point s.val).2^2))

def offTerm (j : ℕ) (s : Mark H m) : ℝ :=
  (multiplicity H m s : ℝ) * axisKernel (oddAnchor j) (point s.val)

def lineTerm (j : ℕ) (s : Mark H m) : ℝ :=
  if (point s.val).1 = 0 then
    (multiplicity H m s : ℝ) * criticalResolventWeight (oddAnchor j) (point s.val).2
  else 0

def testTerm (j N : ℕ) (s : Mark H m) : ℝ :=
  if (point s.val).1 = 0 then
    (multiplicity H m s : ℝ) * oddTest j N (point s.val).2
  else 0

theorem abscissa_lt (j : ℕ) (s : Mark H m) : (point s.val).1 < oddAnchor j := by
  have ht : s.val.re < 1 := s.property.1.2
  change s.val.re - 1/2 < 5/2 + 2 * (j : ℝ)
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem fullTerm_nonneg (j : ℕ) (s : Mark H m) : 0 ≤ fullTerm H m j s :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr (abscissa_lt H m j s).le)
    (by positivity))

theorem term_sub (j : ℕ) (s : Mark H m) :
    fullTerm H m j s - lineTerm H m j s = offTerm H m j s := by
  by_cases hx : (point s.val).1 = 0
  · simp [fullTerm, lineTerm, offTerm, axisKernel, hx, criticalResolventWeight]
  · simp [fullTerm, lineTerm, offTerm, axisKernel, hx, abscissa_lt H m j s]

theorem testTerm_bounds (j N : ℕ) (s : Mark H m) :
    0 ≤ testTerm H m j N s ∧ testTerm H m j N s ≤ lineTerm H m j s := by
  by_cases hx : (point s.val).1 = 0
  · rw [testTerm, lineTerm, if_pos hx, if_pos hx]
    have hb := oddTest_bounds j N (point s.val).2
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hb.1,
      mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)⟩
  · simp [testTerm, lineTerm, hx]

theorem summable_line {j : ℕ} (h : Summable (fullTerm H m j)) :
    Summable (lineTerm H m j) := by
  apply h.of_norm_bounded
  intro s
  have hb := testTerm_bounds H m j 0 s
  rw [Real.norm_of_nonneg (hb.1.trans hb.2)]
  apply sub_nonneg.mp
  rw [term_sub]
  exact mul_nonneg (Nat.cast_nonneg _) (axisKernel_nonneg _ _)

theorem test_limit {j : ℕ} (h : Summable (fullTerm H m j)) :
    Tendsto (fun N => ∑' s, testTerm H m j N s) atTop (𝓝 (∑' s, lineTerm H m j s)) := by
  refine tendsto_tsum_of_dominated_convergence (f := testTerm H m j)
    (g := lineTerm H m j) (summable_line H m h) ?_ (Eventually.of_forall ?_)
  · intro s
    by_cases hx : (point s.val).1 = 0
    · simpa only [testTerm, lineTerm, if_pos hx] using
        (oddTest_tendsto j (point s.val).2).const_mul (multiplicity H m s : ℝ)
    · simp only [testTerm, lineTerm, if_neg hx]
      exact tendsto_const_nhds
  · intro N s
    have hb := testTerm_bounds H m j N s
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2

theorem off_sum {j : ℕ} {r : ℝ} (h : HasSum (fullTerm H m j) r) :
    HasSum (offTerm H m j) (r - ∑' s, lineTerm H m j s) := by
  have he : offTerm H m j = fun s => fullTerm H m j s - lineTerm H m j s :=
    funext fun s => (term_sub H m j s).symm
  rw [he]
  exact h.sub (summable_line H m h.summable).hasSum

theorem integral_gap {j : ℕ} {r : ℝ} (h : Exhausts (fullTerm H m j) r) :
    Integrable (axisKernel (oddAnchor j)) (divisor H m) ∧
    r - (∑' s, lineTerm H m j s) =
      ∫ p, axisKernel (oddAnchor j) p ∂divisor H m := by
  let _ : Countable (Mark H m) := mark_countable H m
  have ho := off_sum H m ((exhausts_iff (fullTerm_nonneg H m j)).mp h)
  let c : Mark H m → ℝ≥0∞ := fun s => multiplicity H m s
  let x : Mark H m → ℝ × ℝ := fun s => point s.val
  have hc : ∀ s, c s ≠ ∞ := fun s => ENNReal.natCast_ne_top _
  have hnorm (p : ℝ × ℝ) : ‖axisKernel (oddAnchor j) p‖ = axisKernel (oddAnchor j) p :=
    Real.norm_of_nonneg (axisKernel_nonneg _ _)
  have hn : Summable (fun s => (c s).toReal * ‖axisKernel (oddAnchor j) (x s)‖) := by
    simpa only [c, x, ENNReal.toReal_natCast, hnorm, offTerm] using ho.summable
  refine ⟨integrable_sum_dirac (x := x) (f := axisKernel (oddAnchor j)) hc hn, ?_⟩
  have hi := integral_sum_dirac (x := x) (f := axisKernel (oddAnchor j)) hc
  refine ho.tsum_eq.symm.trans ?_
  simpa only [divisor, c, x, ENNReal.toReal_natCast, smul_eq_mul, offTerm] using hi.symm

end Secondgen.Admission.OddURH.WX05

end
