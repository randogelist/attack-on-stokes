import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Abel
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Primes

/-! BX07. The two other normalizations use finite Abel sums.
The remainder estimate concerns only weights and does not mention x or y. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement.Places
open Filter
open scoped Topology Classical
variable {V α : Type*} (R : Places V)

def harmonicWeight (X : ℝ) (i : V × ℕ) : ℝ :=
  if R.keep true i ∧ X < (R.q i.1 : ℝ) ∧ (R.q i.1 : ℝ) ≤ X^2
  then 1 / ((R.q i.1 : ℝ) * Real.log 2) else 0

def dirichletWeight (s : ℝ) (i : V × ℕ) : ℝ :=
  if i.2 = 0 then 1 / ((R.q i.1 : ℝ)^s * Real.log (1/(s-1))) else 0

def weighted (w : α → V × ℕ → ℝ) (f : V × ℕ → ℝ) (z : α) : ℝ :=
  ∑' i, w z i * f i

def coeff (n : ℕ) (i : V × ℕ) : ℝ :=
  if i ∈ R.cut n then R.weight i / (n:ℝ) else 0

theorem coeff_sum (n : ℕ) (f : V × ℕ → ℝ) :
    HasSum (fun i => R.coeff n i * f i) (R.mean n f) := by
  have hh : HasSum (fun i => R.coeff n i * f i)
      (∑ i ∈ R.cut n, R.coeff n i * f i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp [coeff, hi]
  have e : (∑ i ∈ R.cut n, R.coeff n i * f i) = R.mean n f := by
    change _ = (∑ i ∈ R.cut n, R.weight i * f i) / (n:ℝ)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff, if_pos hi, div_mul_eq_mul_div₀]
  rwa [e] at hh

/-- A finite approximating operator. The normalization, decay and absolute
weight error are scalar estimates. In particular the Dirichlet truncation
must account for the entire infinite tail. -/
structure SummationInputs (l : Filter α) (w : α → V × ℕ → ℝ) where
  kernel : AbelKernel l
  nodes : α → Finset ℕ
  coeffs : α → ℕ → ℝ
  formula : ∀ z g, kernel.K z g = ∑ n ∈ nodes z, coeffs z n * g n
  loss : α → ℝ
  remainder : ∀ᶠ z in l,
    HasSum (fun i => |w z i - ∑ n ∈ nodes z, coeffs z n * R.coeff n i|) (loss z)
  small : Tendsto loss l (𝓝 0)

namespace SummationInputs
variable {R : Places V} {l : Filter α} {w : α → V × ℕ → ℝ} (B : R.SummationInputs l w)

def proxy (z : α) (i : V × ℕ) := ∑ n ∈ B.nodes z, B.coeffs z n * R.coeff n i

theorem expansion (z : α) (f : V × ℕ → ℝ) :
    HasSum (fun i => B.proxy z i * f i) (B.kernel.applyTo (fun X => R.mean X f) z) := by
  have hs := hasSum_sum (s := B.nodes z)
    (f := fun n i => B.coeffs z n * (R.coeff n i * f i))
    (a := fun n => B.coeffs z n * R.mean n f)
    (fun n _ => (R.coeff_sum n f).mul_left (B.coeffs z n))
  simpa only [AbelKernel.applyTo, B.formula, proxy, Finset.sum_mul, mul_assoc] using hs

theorem error (f : V × ℕ → ℝ) (hf : InUnit f) :
    Tendsto (fun z => weighted w f z - B.kernel.applyTo (fun X => R.mean X f) z)
      l (𝓝 0) := by
  have bounds : ∀ᶠ z in l,
      |weighted w f z - B.kernel.applyTo (fun X => R.mean X f) z| ≤ B.loss z := by
    filter_upwards [B.remainder] with z hz
    let d := fun i => (w z i - B.proxy z i) * f i
    have hm (i : V × ℕ) : ‖d i‖ ≤ |w z i - B.proxy z i| := by
      rw [Real.norm_eq_abs]
      dsimp only [d]
      rw [abs_mul, abs_of_nonneg (hf i).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf i).2
    have hd : Summable d := Summable.of_norm_bounded hz.summable hm
    have eq : (fun i => w z i * f i) = fun i => d i + B.proxy z i * f i := by
      funext i
      dsimp only [d]
      ring
    have he := hd.hasSum.add (B.expansion z f)
    rw [weighted, eq, he.tsum_eq, add_sub_cancel_right, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hz hm
  have hn : Tendsto (fun z => -B.loss z) l (𝓝 0) := by
    simpa only [neg_zero] using B.small.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn B.small
    (bounds.mono fun _ h => (abs_le.mp h).1) (bounds.mono fun _ h => (abs_le.mp h).2)

include B in
theorem transfer [l.NeBot] (h1 : Moment R.mean (fun _ => 1) 1) :
    Transfer l R.mean (weighted w) :=
  transport R.positive h1 B.kernel.regular B.error

end SummationInputs
end GL2Improvement.Places
end
