import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Spine.Bridges.M4_1
import Spine.Bridges.M4_3
import Spine.Bridges.M6_7

/-! # EH03 · GGH_ARITHMETIC_ESCAPE_EQUIVALENCE

Scope. Use actual finite-energy unforced graph hits in dimension n≥2, s=n/2−1, the inhomogeneous
Stokes norm and physical λ=4π²|ξ|². Along the admitted data approaching a nonzero endpoint a*,
assume strong L² convergence and the ordinary energy inequality from the initial trace.

Registered identity. Near a nonzero strong-L² endpoint, c/‖u‖²_X≤q_W≤C/‖u‖²_X; thus q_W→0 ⇔
‖u‖_X→∞.

Proof status in the dossier. Derived on the registered inputs. The upper bound uses the unforced
physical energy inequality on the same trajectory, and the positive lower bound uses the nonzero
initial trace. Local lattice, projection and energy anchors are periodic 3D inputs.

Dossier: endpoints/subspines/EH03.md
-/

namespace AttackOnStokes.Bridges.EH03

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  seq : ℕ → X
  negativeForcing : X → ℝ
  energyBound : X → ℝ
  observable : X → X

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (ctx : Context X)

def Context.numerator (u : X) : ℝ := ⟪u, ctx.observable u⟫_ℝ

def Context.charge (u : X) : ℝ := ctx.numerator u / ‖u‖ ^ 2

/-- An energy solution controls the negative-order forcing numerator. Inputs:
summable_frequencyLatticePoint_inv_four. -/
def step1 : Prop :=
  ∀ n, ctx.negativeForcing (ctx.seq n) ≤ ctx.energyBound (ctx.seq n)

/-- Bound the full numerator on a bounded set of finite-energy inputs. Inputs: S1,
coefficientLeray_energy_le, CRITICAL_SMOOTH_NSE_ENERGY_IDENTITY. -/
def step2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ctx.numerator (ctx.seq n) ≤ C

/-- A nonzero endpoint forces a lower bound from the initial trace. Inputs: S2,
datumFourierCoeff_tendsto_of_L2, criticalInitialPhysicalL2_norm_sq. -/
def step3 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in Filter.atTop, c₀ ≤ ctx.numerator (ctx.seq n)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ n in Filter.atTop, lo / ‖ctx.seq n‖ ^ 2 ≤ ctx.charge (ctx.seq n) ∧
    ctx.charge (ctx.seq n) ≤ hi / ‖ctx.seq n‖ ^ 2) ∧ (Filter.Tendsto (fun n => ctx.charge (ctx.seq
    n)) Filter.atTop (nhds 0) ↔ Filter.Tendsto (fun n => ‖ctx.seq n‖) Filter.atTop Filter.atTop)

theorem eventualComparison (upper : step2 ctx) (lower : step3 ctx) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ n in Filter.atTop,
      lo / ‖ctx.seq n‖ ^ 2 ≤ ctx.charge (ctx.seq n) ∧
      ctx.charge (ctx.seq n) ≤ hi / ‖ctx.seq n‖ ^ 2 := by
  obtain ⟨hi, hhi, hu⟩ := upper
  obtain ⟨lo, hlo, hl⟩ := lower
  refine ⟨lo, hi, hlo, hhi, ?_⟩
  filter_upwards [hl] with n hn
  exact ⟨div_le_div_of_nonneg_right hn (sq_nonneg _),
    div_le_div_of_nonneg_right (hu n) (sq_nonneg _)⟩

/-- A uniform positive numerator near the endpoint is essential for the reverse implication. -/
theorem escape_iff (upper : step2 ctx) (lower : step3 ctx) :
    Filter.Tendsto (fun n => ctx.charge (ctx.seq n)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n => ‖ctx.seq n‖) Filter.atTop Filter.atTop := by
  obtain ⟨lo, hlo, hl⟩ := lower
  obtain ⟨hi, hhi, hu⟩ := upper
  have posNorm (n : ℕ) (hn : lo ≤ ctx.numerator (ctx.seq n)) : 0 < ‖ctx.seq n‖ := by
    apply norm_pos_iff.mpr
    intro heq
    have := hlo.trans_le hn
    simpa [Context.numerator, heq] using this
  constructor
  · intro chargeZero
    apply Filter.tendsto_atTop.mpr
    intro b
    let K := max 1 b
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsq : 0 < K ^ 2 := sq_pos_of_pos hK
    have small : ∀ᶠ n in Filter.atTop, ctx.charge (ctx.seq n) < lo / K ^ 2 :=
      chargeZero.eventually (gt_mem_nhds (div_pos hlo hsq))
    filter_upwards [small, hl] with n hn hnum
    by_contra! hsmall
    have hle : ‖ctx.seq n‖ ≤ K := hsmall.le.trans (le_max_right _ _)
    have hleSq : ‖ctx.seq n‖ ^ 2 ≤ K ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hK.le (norm_nonneg (ctx.seq n)))]
    have h1 := (div_lt_iff₀ (sq_pos_of_pos (posNorm n hnum))).mp hn
    have h2 := mul_le_mul_of_nonneg_left hleSq (div_pos hlo hsq).le
    rw [div_mul_cancel₀ lo hsq.ne'] at h2
    linarith only [h1, h2, hnum]
  · intro escape
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have large := Filter.tendsto_atTop.mp escape (max 1 (hi / ε + 1))
    filter_upwards [large, hl] with n hn hnum
    have hone : 1 ≤ ‖ctx.seq n‖ := (le_max_left _ _).trans hn
    have hthreshold : hi / ε + 1 ≤ ‖ctx.seq n‖ := (le_max_right _ _).trans hn
    have h1 := (div_lt_iff₀ hε).mp (show hi / ε < ‖ctx.seq n‖ by linarith)
    have h2 : ‖ctx.seq n‖ ≤ ‖ctx.seq n‖ ^ 2 := by
      nlinarith only [mul_nonneg (norm_nonneg (ctx.seq n)) (sub_nonneg.mpr hone)]
    have h3 := mul_le_mul_of_nonneg_right h2 hε.le
    have hq : ctx.charge (ctx.seq n) < ε := by
      apply (div_lt_iff₀ (sq_pos_of_pos (posNorm n hnum))).mpr
      calc
        ctx.numerator (ctx.seq n) ≤ hi := hu n
        _ < ‖ctx.seq n‖ * ε := h1
        _ ≤ ‖ctx.seq n‖ ^ 2 * ε := h3
        _ = ε * ‖ctx.seq n‖ ^ 2 := mul_comm _ _
    have nonneg : 0 ≤ ctx.charge (ctx.seq n) := div_nonneg (hlo.le.trans hnum) (sq_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg nonneg] using hq

theorem ofNumeratorBounds (upper : step2 ctx) (lower : step3 ctx) : conclusion ctx := by
  obtain ⟨lo, hi, hlo, _, bounds⟩ := eventualComparison ctx upper lower
  exact ⟨⟨lo, hi, hlo, bounds⟩, escape_iff ctx upper lower⟩

end

end AttackOnStokes.Bridges.EH03
