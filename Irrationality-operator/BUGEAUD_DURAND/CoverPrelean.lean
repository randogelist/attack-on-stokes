import BUGEAUD_DURAND.PrefixPrelean
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Native-target prelean: exact ternary cylinder geometry plus a countable
geometric-tail Hausdorff-cover receiver. Nothing in this file asserts
the arithmetic remainder or local collision estimate. Not submitted.
-/
namespace BugeaudDurand.Cover

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
open BugeaudDurand.Prefix

noncomputable section

def wordOfDigits (d : ℕ → Fin 3) (m : ℕ) : Word m :=
  fun i => decide ((d i.val).val = 2)

def cylinderRadius (m : ℕ) : ℝ := ((3 : ℝ)^m)⁻¹

def cylinderAnchor {m : ℕ} (a : Word m) : ℝ :=
  (ternaryNumerator a : ℝ) / (3 : ℝ)^m

def cylinderInterval {m : ℕ} (a : Word m) : Set ℝ :=
  Set.Icc (cylinderAnchor a) (cylinderAnchor a + cylinderRadius m)

theorem BD_cylinderRadius_pos (m : ℕ) : 0 < cylinderRadius m := by
  unfold cylinderRadius
  positivity

theorem BD_digit_prefix_sum (d : ℕ → Fin 3) (hd : ∀ i, d i ≠ 1) (m : ℕ) :
    (∑ i ∈ Finset.range m, Real.ofDigitsTerm d i) =
      cylinderAnchor (wordOfDigits d m) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold cylinderAnchor ternaryNumerator
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hn : (d i.val).val ≠ 1 := by
    intro he
    exact hd i.val (Fin.ext he)
  have he : m - 1 - i.val + (i.val + 1) = m := by omega
  have hp : (3 : ℝ)^(m - 1 - i.val) * (3 : ℝ)^(i.val + 1) = (3 : ℝ)^m := by
    rw [← pow_add, he]
  by_cases htwo : (d i.val).val = 2
  · simp only [Real.ofDigitsTerm, wordOfDigits, htwo, decide_true, if_true]
    rw [← hp]
    field_simp <;> norm_num <;> ring
  · have hzero : (d i.val).val = 0 := by
      have hlt := (d i.val).isLt
      omega
    simp [Real.ofDigitsTerm, wordOfDigits, htwo, hzero]

/-- Every point of the exact Mathlib middle-third Cantor set belongs to
a cylinder indexed by one of the arithmetic words. -/
theorem BD_cantor_prefix_cover (m : ℕ) :
    cantorSet ⊆ ⋃ a : Word m, cylinderInterval a := by
  intro x hx
  rw [cantorSet_eq_zero_two_ofDigits] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  apply Set.mem_iUnion.mpr
  refine ⟨wordOfDigits d m, ?_⟩
  rw [Real.ofDigits_eq_sum_add_ofDigits d m, BD_digit_prefix_sum d hd m]
  have hr := BD_cylinderRadius_pos m
  have h0 := Real.ofDigits_nonneg (fun i : ℕ => d (i + m))
  have h1 := Real.ofDigits_le_one (fun i : ℕ => d (i + m))
  change cylinderAnchor (wordOfDigits d m) ≤
      cylinderAnchor (wordOfDigits d m) + cylinderRadius m * Real.ofDigits (fun i => d (i+m)) ∧ _
  constructor
  · linarith [mul_nonneg hr.le h0]
  · change cylinderAnchor (wordOfDigits d m) +
        cylinderRadius m * Real.ofDigits (fun i => d (i+m)) ≤
      cylinderAnchor (wordOfDigits d m) + cylinderRadius m
    linarith [mul_le_mul_of_nonneg_left h1 hr.le]

theorem BD_cylinder_distance {m : ℕ} (a : Word m) {x : ℝ}
    (hx : x ∈ cylinderInterval a) :
    |x - cylinderAnchor a| ≤ cylinderRadius m := by
  have h0 := hx.1
  have h1 := hx.2
  rw [abs_of_nonneg (sub_nonneg.mpr h0)]
  linarith

/-- Cylinder arithmetic is expressed by the exact scaled integer residual. -/
theorem BD_scaled_residual (q p a M : ℝ) (hq : 0 < q) (hM : 0 < M) :
    |q*a-M*p| = (q*M) * |a/M-p/q| := by
  have he : q*a-M*p = (q*M)*(a/M-p/q) := by
    field_simp
    <;> ring
  rw [he, abs_mul, abs_of_pos (mul_pos hq hM)]

/-- A near-endpoint hit approximates every point of the cylinder. -/
theorem BD_cylinder_hit_forward {m : ℕ} (a : Word m) (x y c : ℝ)
    (hx : x ∈ cylinderInterval a)
    (hy : |cylinderAnchor a-y| ≤ c*cylinderRadius m) :
    |x-y| ≤ (c+1)*cylinderRadius m := by
  calc
    |x-y| = |(x-cylinderAnchor a)+(cylinderAnchor a-y)| := by
      congr 1
      ring
    _ ≤ |x-cylinderAnchor a|+|cylinderAnchor a-y| := abs_add_le _ _
    _ ≤ cylinderRadius m + c*cylinderRadius m :=
      add_le_add (BD_cylinder_distance a hx) hy
    _ = _ := by ring

/-- An approximant close to a cylinder point is a controlled endpoint hit. -/
theorem BD_cylinder_hit_reverse {m : ℕ} (a : Word m) (x y r : ℝ)
    (hx : x ∈ cylinderInterval a) (hy : |x-y| < r) :
    |cylinderAnchor a-y| ≤ cylinderRadius m + r := by
  calc
    |cylinderAnchor a-y| =
        |(cylinderAnchor a-x)+(x-y)| := by congr 1; ring
    _ ≤ |cylinderAnchor a-x|+|x-y| := abs_add_le _ _
    _ ≤ cylinderRadius m+r := by
      rw [abs_sub_comm (cylinderAnchor a) x]
      exact add_le_add (BD_cylinder_distance a hx) hy.le

/-- General countable-tail covering argument. The cover and geometric
shell-cost input are explicit, not a dimension bound in disguise.
These are the two geometric quantities obtained from arithmetic hit counts. -/
theorem BD_geometric_tail_hausdorff_zero
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (d : ℝ) (S : Set ℝ) (B : ∀ n, ι n → Set ℝ)
    (r : ℕ → ENNReal) (hr : Tendsto r atTop (𝓝 0)) (hrAnti : Antitone r)
    (hediam : ∀ n i, Metric.ediam (B n i) ≤ r n)
    (hcover : ∀ N, S ⊆ ⋃ i : Σ j : ℕ, ι (N+j), B (N+i.1) i.2)
    (A ρ : ENNReal) (hA : A ≠ ⊤) (hρ : ρ < 1)
    (hcost : ∀ n, (∑ i : ι n, Metric.ediam (B n i)^d) ≤ A*ρ^n) :
    Measure.hausdorffMeasure d S = 0 := by
  classical
  let T (N : ℕ) (i : Σ j : ℕ, ι (N+j)) : Set ℝ := B (N+i.1) i.2
  let tail : ℕ → ENNReal := fun N => ∑' i : Σ j : ℕ, ι (N+j),
    Metric.ediam (T N i)^d
  have htail : ∀ N, tail N ≤ (A*(1-ρ)⁻¹)*ρ^N := by
    intro N
    calc
      tail N = ∑' j : ℕ, ∑ i : ι (N+j), Metric.ediam (B (N+j) i)^d := by
        simp [tail, T, ENNReal.tsum_sigma', tsum_fintype]
      _ ≤ ∑' j : ℕ, A * ρ^(N+j) :=
        ENNReal.tsum_le_tsum (fun j => hcost (N+j))
      _ = (A*(1-ρ)⁻¹)*ρ^N := by
        simp_rw [pow_add, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        ac_rfl
  have hfinite : A*(1-ρ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hA (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hρ)))
  have hlimMajor : Tendsto (fun N : ℕ => (A*(1-ρ)⁻¹)*ρ^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
        (Or.inr hfinite)
  have htailLim : Tendsto tail atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact False.elim (not_lt_of_ge zero_le ha)
    · intro a ha
      exact ((tendsto_order.1 hlimMajor).2 a ha).mono
        (fun N hN => (htail N).trans_lt hN)
  have hupper := Measure.hausdorffMeasure_le_liminf_tsum d S r hr T
    (Filter.Eventually.of_forall fun N i =>
      (hediam (N+i.1) i.2).trans (hrAnti (Nat.le_add_right N i.1)))
    (Filter.Eventually.of_forall hcover)
  change Measure.hausdorffMeasure d S ≤ liminf tail atTop at hupper
  rw [htailLim.liminf_eq] at hupper
  exact le_antisymm hupper zero_le

/-- The upper dimension receiver derived from a zero-cost tail cover. -/
theorem BD_dimH_le_from_null (S : Set ℝ) (d : NNReal)
    (h : Measure.hausdorffMeasure (d : ℝ) S = 0) : dimH S ≤ d := by
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [h]; simp)

end
end BugeaudDurand.Cover
