import Frontdoor.NativeTopology
import Frontdoor.FiniteCoverEdge
import Frontdoor.CountingEdge
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# FRONTDOOR: the uniform product measure on actual digit codes

Each finite digit alphabet carries its uniform probability law. Their
countable product is pushed through the convergent series that defines
`H`. Every finite prefix cylinder has mass exactly `1 / prefixCount`.

This edge does not use prefix injectivity, the grid estimate, or a
Hausdorff measure theorem. Those enter only in the subsequent bridge.
No research axiom is imported. Native verification is separate.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NumberTheory.Frontdoor

/-- Zero-based finite digits, with one coordinate for every series term. -/
abbrev DigitCode (b : ℕ) (s : ℝ) :=
  ∀ n : ℕ, Fin (alphabet b s n)

def codeDigits (b : ℕ) (s : ℝ) (u : DigitCode b s) : ℕ → ℕ :=
  fun n ↦ (u n).val + 1

def codeValue (b : ℕ) (s : ℝ) (u : DigitCode b s) : ℝ :=
  value b (codeDigits b s u)

def codePrefix (b : ℕ) (s : ℝ) (n : ℕ) (u : DigitCode b s) :
    PrefixDigits b s n :=
  fun j ↦ u j

def codeCylinder (b : ℕ) (s : ℝ) (n : ℕ) (d : PrefixDigits b s n) :
    Set (DigitCode b s) :=
  {u | ∀ j : Fin n, u j = d j}

theorem codeDigits_admissible (b : ℕ) (s : ℝ) (u : DigitCode b s) :
    Admissible b s (codeDigits b s u) := by
  intro n
  constructor
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact Nat.succ_le_iff.2 (u n).isLt

theorem codeValue_mem_H (b : ℕ) (s : ℝ) (u : DigitCode b s) :
    codeValue b s u ∈ H b s :=
  ⟨codeDigits b s u, codeDigits_admissible b s u, rfl⟩

theorem continuous_codeValue (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    Continuous (codeValue b s) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (denom b n : ℝ)) := by
    simpa only [Real.rpow_neg_one, one_div] using
      summable_denom_rpow_neg b hb 1 (by norm_num)
  have hterm : ∀ n : ℕ,
      Continuous (fun u : DigitCode b s ↦ variableTerm b (codeDigits b s u) n) := by
    intro n
    change Continuous (fun u : DigitCode b s ↦
      (((u n).val + 1 : ℕ) : ℝ) / (denom b (n + 1) : ℝ))
    exact (continuous_of_discreteTopology :
      Continuous (fun d : Fin (alphabet b s n) ↦
        ((d.val + 1 : ℕ) : ℝ) / (denom b (n + 1) : ℝ))).comp
          (continuous_apply n)
  have hseries : Continuous
      (fun u : DigitCode b s ↦ ∑' n : ℕ, variableTerm b (codeDigits b s u) n) := by
    apply continuous_tsum hterm hsum
    intro n u
    rw [Real.norm_eq_abs,
      abs_of_nonneg (variableTerm_nonneg b (codeDigits b s u) n)]
    exact variableTerm_le_inv_denom b s (codeDigits b s u)
      (codeDigits_admissible b s u) n
  change Continuous (fun u : DigitCode b s ↦
    (seed b : ℝ) / (denom b 0 : ℝ) +
      ∑' n : ℕ, variableTerm b (codeDigits b s u) n)
  exact continuous_const.add hseries

theorem measurable_codeValue (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    Measurable (codeValue b s) :=
  (continuous_codeValue b hb s).measurable

/-- The coordinate law is uniform on the finite alphabet. -/
def digitLaw (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Measure (Fin (alphabet b s n)) := by
  letI : Nonempty (Fin (alphabet b s n)) :=
    ⟨⟨0, by
      have h := alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n)
      omega⟩⟩
  exact (PMF.uniformOfFintype (Fin (alphabet b s n))).toMeasure

instance digitLaw_isProbabilityMeasure (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    IsProbabilityMeasure (digitLaw b hb s n) := by
  unfold digitLaw
  infer_instance

theorem digitLaw_singleton (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ)
    (d : Fin (alphabet b s n)) :
    digitLaw b hb s n {d} = (alphabet b s n : ENNReal)⁻¹ := by
  unfold digitLaw
  rw [PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- The independent product law on all digits. -/
def codeLaw (b : ℕ) (hb : 2 ≤ b) (s : ℝ) : Measure (DigitCode b s) :=
  Measure.infinitePi (digitLaw b hb s)

instance codeLaw_isProbabilityMeasure (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    IsProbabilityMeasure (codeLaw b hb s) := by
  unfold codeLaw
  infer_instance

/-- The actual series coding pushes the product law onto the real family. -/
def codingMeasure (b : ℕ) (hb : 2 ≤ b) (s : ℝ) : Measure ℝ :=
  (codeLaw b hb s).map (codeValue b s)

instance codingMeasure_isProbabilityMeasure (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    IsProbabilityMeasure (codingMeasure b hb s) := by
  constructor
  rw [codingMeasure, Measure.map_apply (measurable_codeValue b hb s) MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ]

theorem codingMeasure_H (b : ℕ) (hb : 2 ≤ b) (s : ℝ) :
    codingMeasure b hb s (H b s) = 1 := by
  have hpre : codeValue b s ⁻¹' H b s = Set.univ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact codeValue_mem_H b s u
  rw [codingMeasure,
    Measure.map_apply (measurable_codeValue b hb s)
      (compact_H_of_variable_tail b hb s).isClosed.measurableSet,
    hpre, measure_univ]

private theorem codeCylinder_eq_pi (b : ℕ) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) :
    codeCylinder b s n d =
      Set.pi (Finset.range n)
        (fun j : ℕ ↦ if hj : j < n then
          ({d ⟨j, hj⟩} : Set (Fin (alphabet b s j)))
        else (Set.univ : Set (Fin (alphabet b s j)))) := by
  ext u
  change (∀ j : Fin n, u j = d j) ↔
    ∀ j : ℕ, j ∈ Finset.range n →
      u j ∈ (if hj : j < n then
        ({d ⟨j, hj⟩} : Set (Fin (alphabet b s j)))
      else (Set.univ : Set (Fin (alphabet b s j))))
  constructor
  · intro hu j hj
    have hlt : j < n := Finset.mem_range.mp hj
    simpa only [dif_pos hlt, Set.mem_singleton_iff] using hu ⟨j, hlt⟩
  · intro hu j
    have hj := hu j (Finset.mem_range.mpr j.isLt)
    simpa only [dif_pos j.isLt, Set.mem_singleton_iff] using hj

/-- An exact cylinder mass; infinite coding injectivity is not needed. -/
theorem codeCylinder_mass (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) :
    codeLaw b hb s (codeCylinder b s n d) =
      (prefixCount b s n : ENNReal)⁻¹ := by
  classical
  rw [codeCylinder_eq_pi, codeLaw,
    Measure.infinitePi_pi (digitLaw b hb s)
      (s := Finset.range n)
      (t := fun j : ℕ ↦ if hj : j < n then
        ({d ⟨j, hj⟩} : Set (Fin (alphabet b s j)))
      else (Set.univ : Set (Fin (alphabet b s j)))) (by
      intro j hj
      rw [dif_pos (Finset.mem_range.mp hj)]
      exact measurableSet_singleton _)]
  calc
    (∏ j ∈ Finset.range n,
      digitLaw b hb s j (if hj : j < n then
        ({d ⟨j, hj⟩} : Set (Fin (alphabet b s j)))
      else (Set.univ : Set (Fin (alphabet b s j))))) =
        ∏ j ∈ Finset.range n, (alphabet b s j : ENNReal)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [dif_pos (Finset.mem_range.mp hj), digitLaw_singleton]
    _ = (∏ j ∈ Finset.range n, (alphabet b s j : ENNReal))⁻¹ :=
      (ENNReal.prod_inv_distrib
        (fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _))).symm
    _ = (prefixCount b s n : ENNReal)⁻¹ := by
      simp only [prefixCount, Nat.cast_prod]

theorem codeCylinder_mass_real (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) :
    codeLaw b hb s (codeCylinder b s n d) =
      ENNReal.ofReal (1 / (prefixCount b s n : ℝ)) := by
  rw [codeCylinder_mass,
    ENNReal.ofReal_div_of_pos (prefixCount_cast_positive b hb s n),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]

/-- A union of at most `D.card` level-`n` cylinders has this mass bound. -/
theorem codeLaw_prefix_union_le (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ)
    (D : Finset (PrefixDigits b s n)) :
    codeLaw b hb s (⋃ d ∈ D, codeCylinder b s n d) ≤
      ENNReal.ofReal ((D.card : ℝ) / (prefixCount b s n : ℝ)) := by
  classical
  calc
    codeLaw b hb s (⋃ d ∈ D, codeCylinder b s n d) ≤
        ∑ d ∈ D, codeLaw b hb s (codeCylinder b s n d) :=
      measure_biUnion_finset_le D _
    _ = (D.card : ENNReal) / (prefixCount b s n : ENNReal) := by
      simp only [codeCylinder_mass, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = ENNReal.ofReal ((D.card : ℝ) / (prefixCount b s n : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (prefixCount_cast_positive b hb s n),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end NumberTheory.Frontdoor
