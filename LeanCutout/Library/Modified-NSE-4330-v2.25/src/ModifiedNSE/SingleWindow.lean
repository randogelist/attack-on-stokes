import ModifiedNSE.AllDimensions
import QuasiFeffermanB.GoodTime

/-! One observation window from an accumulated cost and a small-data restart. -/

set_option autoImplicit false

namespace ModifiedNSE.SingleWindow

open MeasureTheory
open scoped ENNReal

/-- On each preterminal interval the cost has budget B. Almost every time is
eligible for restart; at an eligible time, cost below r forces infinite lifespan. -/
structure RestartBudget (τ : ℝ≥0∞) (cost : ℝ → ℝ) (eligible : ℝ → Prop)
    (B r : ℝ) : Prop where
  budget_nonneg : 0 ≤ B
  threshold_pos : 0 < r
  integrable : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
    Integrable cost (QuasiFeffermanB.criticalTimeMeasure T)
  bound : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
    (∫ t, cost t ∂QuasiFeffermanB.criticalTimeMeasure T) ≤ B
  eligible_ae : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
    ∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure T, eligible t
  restart : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ → eligible t → cost t < r → τ = ⊤

variable {τ : ℝ≥0∞} {cost : ℝ → ℝ} {eligible : ℝ → Prop} {B r : ℝ}

/-- A dissipation inequality and domination of the restart cost yield
an explicit budget on every preterminal time interval. -/
theorem restartBudget_of_dissipation {D : ℝ → ℝ} {ν A K : ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hK : 0 ≤ K) (hr : 0 < r)
    (hcost : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      Integrable cost (QuasiFeffermanB.criticalTimeMeasure T))
    (hD : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      Integrable D (QuasiFeffermanB.criticalTimeMeasure T))
    (hdiss : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      (∫ t, D t ∂QuasiFeffermanB.criticalTimeMeasure T) ≤ A / (2 * ν))
    (hdom : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      ∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure T, cost t ≤ K * D t)
    (heligible : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      ∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure T, eligible t)
    (hrestart : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ →
      eligible t → cost t < r → τ = ⊤) :
    RestartBudget τ cost eligible (K * (A / (2 * ν))) r where
  budget_nonneg := mul_nonneg hK (div_nonneg hA (mul_nonneg (by norm_num) hν.le))
  threshold_pos := hr
  integrable := hcost
  bound := by
    intro T hT hTτ
    calc
      (∫ t, cost t ∂QuasiFeffermanB.criticalTimeMeasure T)
          ≤ ∫ t, K * D t ∂QuasiFeffermanB.criticalTimeMeasure T :=
        integral_mono_ae (hcost T hT hTτ) ((hD T hT hTτ).const_mul K) (hdom T hT hTτ)
      _ = K * (∫ t, D t ∂QuasiFeffermanB.criticalTimeMeasure T) := integral_const_mul K D
      _ ≤ K * (A / (2 * ν)) := mul_le_mul_of_nonneg_left (hdiss T hT hTτ) hK
  eligible_ae := heligible
  restart := hrestart

/-- Survival strictly past B/r gives a preterminal interval long enough
to contain an eligible time with cost strictly below r. -/
theorem lifetime_top_iff_budget_cutoff (b : RestartBudget τ cost eligible B r) :
    τ = ⊤ ↔ ENNReal.ofReal (B / r) < τ := by
  constructor
  · intro h
    rw [h]
    exact ENNReal.ofReal_lt_top
  · intro h
    obtain ⟨T, _, hcut, hTτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hnonneg : 0 ≤ B / r := div_nonneg b.budget_nonneg b.threshold_pos.le
    have hlt : B / r < T := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp hcut
    have hT : 0 < T := hnonneg.trans_lt hlt
    have hscaled : B < r * T := by
      simpa only [mul_comm T r] using (div_lt_iff₀ b.threshold_pos).mp hlt
    obtain ⟨t, ht, htT, heligible, hsmall⟩ :=
      QuasiFeffermanB.exists_good_time_of_integral_lt hT b.threshold_pos.le
        (b.integrable T hT hTτ) (b.eligible_ae T hT hTτ)
        ((b.bound T hT hTτ).trans_lt hscaled)
    exact b.restart t ht ((ENNReal.ofReal_le_ofReal htT.le).trans_lt hTτ) heligible hsmall

/-- The theorem also allows any observation horizon above the computed cutoff. -/
theorem lifetime_top_iff_peak {q : ℕ → ℝ → ℝ≥0∞} {charge : ℝ → ℝ≥0∞}
    (w : WindowComparison.Inputs q charge τ) (b : RestartBudget τ cost eligible B r)
    {H : ℝ} (hH : B / r ≤ H) :
    τ = ⊤ ↔ WindowComparison.peakLimit q H < ⊤ := by
  have hH0 : 0 ≤ H := (div_nonneg b.budget_nonneg b.threshold_pos.le).trans hH
  have hw := WindowComparison.peak_lt_top_iff_before w H hH0
  constructor
  · intro h
    apply hw.mpr
    rw [h]
    exact ENNReal.ofReal_lt_top
  · intro h
    exact (lifetime_top_iff_budget_cutoff b).mpr
      ((ENNReal.ofReal_le_ofReal hH).trans_lt (hw.mp h))

/-- On the torus the charge is the weighted Fourier sum of the Galerkin tower. -/
theorem periodic_regular_iff_peak {d : ℕ} {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) (b : RestartBudget p.lifetime cost eligible B r)
    {H : ℝ} (hH : B / r ≤ H) :
    Periodic.Regular ν a.val ↔ WindowComparison.peakLimit (Periodic.cutoffCharge p.tower) H < ⊤ :=
  (Periodic.regular_iff_lifetime_top p.front).trans
    (lifetime_top_iff_peak (Periodic.comparisonInputs p.tower p.estimates p.approximation) b hH)

/-- On Euclidean space the charge is the weighted integral of the Friedrichs coefficients. -/
theorem euclidean_regular_iff_peak {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    (p : AllDimensions.WholeSpaceInputs ν a) (b : RestartBudget p.lifetime cost eligible B r)
    {H : ℝ} (hH : B / r ≤ H) :
    Euclidean.Regular ν a ↔ Euclidean.peakLimit p.family H < ⊤ :=
  (Euclidean.regular_iff_top p.front).trans
    (lifetime_top_iff_peak (p.estimates.comparison p.front.toEvolution) b hH)

/-- A finite observation window in terms of squared initial energy, the cost
weight W, and a critical-norm restart threshold θ. -/
noncomputable def weightedEnergyCutoff (E W ν θ : ℝ) (p : ℕ) : ℝ :=
  E * W / (2 * ν * θ ^ p)

/-- Good-time extraction on one window. The gradient-energy budget and the
pointwise Sobolev interpolation are inputs; the small slice is a conclusion. -/
theorem subcritical_time_of_weighted_energy {E W ν H θ : ℝ} {p : ℕ}
    {crit diss : ℝ → ℝ} {good : ℝ → Prop}
    (hν : 0 < ν) (hθ : 0 < θ) (hW : 0 ≤ W) (hH : 0 < H)
    (hi : Integrable diss (QuasiFeffermanB.criticalTimeMeasure H))
    (he : 2 * ν * (∫ t, diss t ∂QuasiFeffermanB.criticalTimeMeasure H) ≤ E)
    (hg : ∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure H, good t)
    (hs : ∀ t : ℝ, 0 < t → t < H → good t → crit t ^ p ≤ diss t * W)
    (hcut : weightedEnergyCutoff E W ν θ p < H) :
    ∃ t : ℝ, 0 < t ∧ t < H ∧ good t ∧ crit t < θ := by
  have hν2 : 0 < 2 * ν := mul_pos (by norm_num) hν
  have hp : 0 < θ ^ p := pow_pos hθ p
  have hscaled : E * W < H * (2 * ν * θ ^ p) :=
    (div_lt_iff₀ (mul_pos hν2 hp)).mp hcut
  have hb : (∫ t, diss t * W ∂QuasiFeffermanB.criticalTimeMeasure H) < θ ^ p * H := by
    rw [integral_mul_const W diss]
    apply (mul_lt_mul_iff_right₀ hν2).mp
    calc
      _ = (2 * ν * (∫ t, diss t ∂QuasiFeffermanB.criticalTimeMeasure H)) * W := by ring
      _ ≤ E * W := mul_le_mul_of_nonneg_right he hW
      _ < H * (2 * ν * θ ^ p) := hscaled
      _ = _ := by ring
  obtain ⟨t, ht0, htH, hgood, ht⟩ :=
    QuasiFeffermanB.exists_good_time_of_integral_lt hH hp.le (hi.mul_const W) hg hb
  exact ⟨t, ht0, htH, hgood, lt_of_pow_lt_pow_left₀ p hθ.le ((hs t ht0 htH hgood).trans_lt ht)⟩

/-- Energy interpolation in three dimensions uses W = E and p = 4. -/
theorem energyCutoff_three (E ν ε : ℝ) :
    weightedEnergyCutoff E E ν (ε * ν) 4 = E ^ 2 / (2 * ν * (ε * ν) ^ 4) := by
  simp only [weightedEnergyCutoff, pow_two]

/-- The four-dimensional critical norm is the dissipation norm. -/
theorem energyCutoff_four (E ν ε : ℝ) :
    weightedEnergyCutoff E 1 ν (ε * ν) 2 = E / (2 * ν * (ε * ν) ^ 2) := by
  simp only [weightedEnergyCutoff, mul_one]

/-- In dimension 4 + m the squared Fourier multiplier bound is B, so
interpolation uses W = B^m and p = 2*(m+1). -/
theorem subcritical_time_of_multiplier {m : ℕ} {E B ν H ε : ℝ}
    {crit diss : ℝ → ℝ} {good : ℝ → Prop}
    (hν : 0 < ν) (hε : 0 < ε) (hB : 0 ≤ B) (hH : 0 < H)
    (hi : Integrable diss (QuasiFeffermanB.criticalTimeMeasure H))
    (he : 2 * ν * (∫ t, diss t ∂QuasiFeffermanB.criticalTimeMeasure H) ≤ E)
    (hg : ∀ᵐ t ∂QuasiFeffermanB.criticalTimeMeasure H, good t)
    (hs : ∀ t : ℝ, 0 < t → t < H → good t →
      crit t ^ (2 * (m + 1)) ≤ diss t * B ^ m)
    (hwindow : E * B ^ m < 2 * ν * H * (ε * ν) ^ (2 * (m + 1))) :
    ∃ t : ℝ, 0 < t ∧ t < H ∧ good t ∧ crit t < ε * ν := by
  refine subcritical_time_of_weighted_energy (p := 2 * (m + 1)) (E := E) (W := B ^ m)
    (crit := crit) (diss := diss) (good := good) hν (mul_pos hε hν)
    (pow_nonneg hB m) hH hi he hg hs ?_
  unfold weightedEnergyCutoff
  apply (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hν)
    (pow_pos (mul_pos hε hν) (2 * (m + 1))))).mpr
  calc
    _ < 2 * ν * H * (ε * ν) ^ (2 * (m + 1)) := hwindow
    _ = _ := by ring

end ModifiedNSE.SingleWindow
