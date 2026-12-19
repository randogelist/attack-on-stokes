import OZDI_asym.DensityOne.Envelope
import OZDI_asym.DensityOne.PatternGrowth
import OZDI_asym.DensityOne.Monomials
import OZDI_asym.DensityOne.ShellScale
import OZDI_asym.DensityOne.ExponentialZeros
import OZDI_asym.DensityOne.RowSpace
import OZDI_asym.DensityOne.MinorBound
import OZDI_asym.DensityOne.CramerCost
import OZDI_asym.DensityOne.WeightRows
import OZDI_asym.DensityOne.SmallPrimes
import OZDI_asym.DensityOne.MonoDegree
import OZDI_asym.DensityOne.Assemble
import OZDI_asym.DensityOne.QLeibniz
import OZDI_asym.DensityOne.DegreeBound
import OZDI_asym.DensityOne.ShellLoss
import OZDI_asym.DensityOne.Detection
import OZDI_asym.DensityOne.PrimeSamples
import OZDI_asym.DensityOne.Lagrange
import OZDI_asym.DensityOne.ReverseStep
import OZDI_asym.DensityOne.ExpRecover
import OZDI_asym.DensityOne.JetProjection
import OZDI_asym.DensityOne.PrimeInverse
import OZDI_asym.DensityOne.Gap
import OZDI_asym.DensityOne.Separation
import OZDI_asym.DensityOne.HeightFree

/-!
# Density one for growing polynomial tests on translated odd-zeta jets

Optional target +OZDI_asym.DensityOne:leanArts.
See DAI/OZDI_Density_One.md, equations (1), (2), (9) and (10).
The moving box uses the explicit shell cost and prime interpolation.
The interval variant retains its separate block hypothesis.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter
open scoped Topology

/-- Dyadic block data and the cost of the full shells through the prefix.
There is no premise about the number of zeros or small evaluations. -/
def ShellInputs : Prop :=
  ∃ (cost depth : ℕ → ℕ),
    (∀ i : ℕ, HasBlocks movingBox (2 ^ i - 1) (2 ^ i) (cost i)) ∧
    (∀ N : ℕ, N < 2 ^ depth N) ∧
    Subpower (fun N => ∑ i ∈ Finset.range (depth N), cost i)

/-- The explicit block length and threshold in §4 suffice after any finite
initial range. The cost is computed before choosing any polynomial. -/
theorem ShellInputs.of_rows (first : ℕ) (T q : ℕ → ℕ)
    (late : ∀ i ≥ first, 0 < q i ∧ RowsAt movingBox (2 ^ i - 1) (2 ^ i) (T i) (q i))
    (budget : ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop,
      (shellCost first T q i : ℝ) ≤ ((2 : ℝ) ^ a) ^ i) :
    ShellInputs :=
  ⟨shellCost first T q, fun N => Nat.log 2 N + 1, shell_blocks first T q late,
    Nat.lt_pow_succ_log_self (by decide : 1 < 2), subpower_dyadic_budget _ budget⟩

/-- The same cost works for every start u. The exponent is 1/2 + ε
for each ε > 0. The polynomial box depends only on the length N. -/
def IntervalInputs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ cost : ℕ,
    (cost : ℝ) ≤ (N : ℝ) ^ ((1 / 2 : ℝ) + ε) ∧
    ∀ u : ℕ, HasBlocks (intervalBox N) u N cost

def badCount (N : ℕ) := windowCount (Fails movingBox) 0 N

def goodSites : Set ℕ := {r | ¬ Fails movingBox r}

def goodCount (N : ℕ) := windowCount (fun r => r ∈ goodSites) 0 N

theorem goodCount_eq (N : ℕ) : goodCount N = N - badCount N := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range N)
    (fun j => Fails movingBox (0 + j + 1))
  rw [Finset.card_range] at hc
  have hg : goodCount N =
      ((Finset.range N).filter (fun j => ¬ Fails movingBox (0 + j + 1))).card := by
    unfold goodCount windowCount
    apply congrArg Finset.card
    ext j
    constructor
    · intro hj
      obtain ⟨hr, hg⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hr, hg⟩
    · intro hj
      obtain ⟨hr, hg⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hr, hg⟩
  have h : badCount N + goodCount N = N := by
    rw [hg]
    exact hc
  omega

theorem subpower_badCount (inputs : ShellInputs) : Subpower badCount := by
  obtain ⟨cost, depth, blocks, hdepth, small⟩ := inputs
  intro ε hε
  filter_upwards [small ε hε] with N hN
  have h := windowCount_prefix (Fails movingBox) cost (fun i => (blocks i).count)
    (hdepth N)
  exact (Nat.cast_le.mpr h).trans hN

/-- The good set is chosen once. P can be chosen after the shift. -/
def Statement : Prop :=
  Subpower badCount ∧
  Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) atTop (𝓝 1) ∧
  ∀ r ∈ goodSites, ∀ P : IntTest, Admissible movingBox r P →
    margin movingBox r P < ‖value (liftTest P) r‖ ∧ value (liftTest P) r ≠ 0

def intervalCount (u N : ℕ) := windowCount (Fails (intervalBox N)) u N

theorem interval_count_bound (inputs : IntervalInputs) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ,
      (intervalCount u N : ℝ) ≤ (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  filter_upwards [inputs ε hε] with N hN
  obtain ⟨cost, hcost, blocks⟩ := hN
  intro u
  exact (Nat.cast_le.mpr (blocks u).count).trans hcost

/-- The fixed-family native theorem and the moving-window statement count
different failures. This specialization uses the native count definition. -/
theorem fixed_failure_density (S : Finset Test) :
    Tendsto (fun N : ℕ => ⨆ u : ℕ,
      (windowCount (fun r => ¬ Clears S r) u N : ℝ) / N) atTop (𝓝 0) := by
  simp only [windowCount_fixed]
  exact uniform_failure_density S

end Secondgen.Admission.OZDIAsym.DensityOne

namespace Secondgen.Admission

open Filter OZDIAsym OZDIAsym.DensityOne
open scoped Topology

/-- Equations (1) and (2) conditional on the quantitative shell inputs. -/
theorem OZDI_Density_One (inputs : ShellInputs) : Statement := by
  have h := subpower_badCount inputs
  refine ⟨h, ?_, ?_⟩
  · simp only [goodCount_eq]
    exact h.density_one (fun N => windowCount_le (Fails movingBox) 0 N)
  · intro r hr P hp
    exact ⟨(clears_iff movingBox r).mp hr P hp, nonzero_at_good_shift hr hp⟩

/-- The two remaining inputs for the moving box can be stated on single
shells. Neither refers to any count of failed evaluations. -/
theorem OZDI_Density_One_of_rows (first : ℕ) (T q : ℕ → ℕ)
    (late : ∀ i ≥ first, 0 < q i ∧ RowsAt movingBox (2 ^ i - 1) (2 ^ i) (T i) (q i))
    (budget : ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop,
      (shellCost first T q i : ℝ) ≤ ((2 : ℝ) ^ a) ^ i) :
    Statement :=
  OZDI_Density_One (ShellInputs.of_rows first T q late budget)

/-- Integer denominator version of §4. The thresholds are K^m and the
block diameter is floor(2^i / D). The logarithmic condition is on the
parameters alone, before choosing a polynomial array. -/
theorem OZDI_Density_One_of_log_cost (first : ℕ) (D K m : ℕ → ℕ)
    (late : ∀ i ≥ first, 0 < D i ∧ 0 < K i ∧
      RowsAt movingBox (2 ^ i - 1) (2 ^ i) (2 ^ i / D i) (K i ^ m i))
    (cost : ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop,
      Real.log (D i) + (m i : ℝ) * Real.log (K i) ≤ (i : ℝ) * (a * Real.log 2)) :
    Statement := by
  refine OZDI_Density_One_of_rows first (fun i => 2 ^ i / D i) (fun i => K i ^ m i)
    ?_ (budget_of_log_cost first D K m ?_ ?_ cost)
  · intro i hi
    exact ⟨pow_pos (late i hi).2.1 _, (late i hi).2.2⟩
  · exact (eventually_ge_atTop first).mono fun i hi => (late i hi).1
  · exact (eventually_ge_atTop first).mono fun i hi => (late i hi).2.1

/-- The shell cost is unconditional at this explicit scale.  The remaining
input concerns only bounded rows on individual late shells. -/
theorem OZDI_Density_One_of_envelope
    (rows : ∀ᶠ i : ℕ in atTop, RowsAt movingBox (2 ^ i - 1) (2 ^ i)
      (2 ^ i / shellSize i ^ 6) (shellSize i ^ shellSize i)) : Statement := by
  obtain ⟨first, h⟩ := eventually_atTop.1
    ((shellSize_tendsto.eventually (eventually_gt_atTop 0)).and rows)
  exact OZDI_Density_One_of_log_cost first (fun i => shellSize i ^ 6)
    shellSize shellSize (fun i hi => ⟨pow_pos (h i hi).1 _, (h i hi).1, (h i hi).2⟩)
    envelope_cost

/-- Only the quantitative nondegeneracy of a finite matrix of Dirichlet
coefficients remains. All row estimates and the cost are derived here. -/
theorem OZDI_Density_One_of_detection
    (h : ∀ᶠ i : ℕ in atTop, Detect i) : Statement :=
  OZDI_Density_One_of_envelope (eventual_rows h)

/-- Simultaneous density one for the full growing integer test box.
Both the quantitative coefficient estimate and the shell cost are internal. -/
theorem OZDI_Density_One_unconditional : Statement :=
  OZDI_Density_One_of_detection (detect_of_prime_bound eventual_prime_bound)

/-- The same good sites work for every positive tolerance. -/
theorem OZDI_Density_One_one_sub_delta (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 - δ) * (N : ℝ) < (goodCount N : ℝ) := by
  have h := OZDI_Density_One_unconditional.2.1
  filter_upwards [h.eventually (lt_mem_nhds (show (1 : ℝ) - δ < 1 by linarith)),
    eventually_gt_atTop (0 : ℕ)] with N hp hN
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mp hp

#print axioms OZDI_Density_One_unconditional

/-- Equation (9) uses the interval length to fix the tests for every start. -/
theorem OZDI_Density_One_uniform (inputs : IntervalInputs) :
    Tendsto (fun N : ℕ => ⨆ u : ℕ, (intervalCount u N : ℝ) / N) atTop (𝓝 0) :=
  uniform_density_zero_of_power (f := intervalCount) (a := 1 / 2 + 1 / 4)
    (by norm_num) (interval_count_bound inputs (1 / 4) (by norm_num))

end Secondgen.Admission

end
