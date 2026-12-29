import CanonicalURH.M149FixedLag.Spine.LagCost

/-! BX235. The forward fixed-lag argument uses one reference series. No tightness
or strong convergence of the minimizing predictors is assumed in this proof. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag
open Filter

namespace Packet
variable {n : ℕ} (d : Packet n)

theorem shift_bound (hc : 0 < d.penalty) (x : Fin n → ℝ) :
    d.cost + dotProduct (x - d.predictor) (x - d.predictor) ≤
      objective d.penalty d.Treal d.wreal x := by
  have he := d.solve hc
  rw [d.cast_K] at he
  have hc' : (0 : ℝ) < d.penalty := by exact_mod_cast hc
  have hs := objective_shift _ _ _ _ (x - d.predictor) hc' he
  have hu : x - d.predictor - d.Treal.transpose.mulVec d.y = x := by
    rw [d.predictor_eq, sub_neg_eq_add, add_sub_cancel_right]
  rw [hu, ← (d.normal_min hc).1] at hs
  rw [hs]
  refine add_le_add le_rfl ?_
  unfold objective
  refine le_add_of_nonneg_right (div_nonneg ?_ hc'.le)
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem residual_nonneg (hc : 0 < d.penalty) : 0 ≤ d.residual := by
  have hc' : (0 : ℝ) ≤ d.penalty := by exact_mod_cast hc.le
  unfold residual
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hc'

end Packet

def sectionCost (a : ArrayRow) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  let d := pack (a n) n
  objective d.penalty d.Treal d.wreal (fun i => q i.val)

def prefixEnergy (q : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (q i)^2

/-- Total residual square sum before division by n, in the units of (607). -/
def sectionResidual (a : ArrayRow) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  let d := pack (a n) n
  let L := (d.scale : ℝ)⁻¹ • d.Treal
  let v := (d.scale : ℝ)⁻¹ • d.wreal
  let r := v + L.mulVec (fun i => q i.val)
  dotProduct r r

theorem section_decomp (a : ArrayRow) (q : ℕ → ℝ) {n : ℕ} (hv : valid a n) :
    sectionCost a q n = prefixEnergy q n + sectionResidual a q n / (n : ℝ) := by
  let d := pack (a n) n
  let x : Fin n → ℝ := fun i => q i.val
  have hs : 0 < d.scale := pow_pos hv.2 n
  have hx : prefixEnergy q n = dotProduct x x := by
    unfold prefixEnergy dotProduct
    rw [Finset.sum_range]
    simp only [x, pow_two]
  rw [hx]
  exact d.cost_scale hv.1 hs x

/-- A fixed comparison sequence with convergent squared norms and vanishing
normalized residual. Both limits concern the reference, not the minimizer. -/
def ReferenceFilter (a : ArrayRow) (q : ℕ → ℝ) : Prop :=
  ∃ S : ℝ, Tendsto (prefixEnergy q) atTop (nhds S) ∧
    Tendsto (sectionCost a q) atTop (nhds S)

theorem reference_of_residual (a : ArrayRow) (q : ℕ → ℝ) (S : ℝ)
    (hs : Tendsto (prefixEnergy q) atTop (nhds S))
    (hr : Tendsto (fun n => sectionCost a q n - prefixEnergy q n) atTop (nhds 0)) :
    ReferenceFilter a q := by
  refine ⟨S, hs, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hr.add hs

/-- This is the form supplied by a bounded total residual as in (609). -/
theorem reference_of_bounded (a : ArrayRow) (q : ℕ → ℝ) (S B : ℝ)
    (hv : ∀ᶠ n in atTop, valid a n)
    (hs : Tendsto (prefixEnergy q) atTop (nhds S))
    (hb : ∀ᶠ n in atTop, sectionResidual a q n ≤ B) :
    ReferenceFilter a q := by
  apply reference_of_residual a q S hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (B / ε)
  filter_upwards [hv, hb, eventually_ge_atTop m] with n hn hB hmn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn.1
  have hr : 0 ≤ sectionResidual a q n := by
    unfold sectionResidual
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [Real.dist_eq, sub_zero, section_decomp a q hn, add_sub_cancel_left,
    abs_of_nonneg (div_nonneg hr hn'.le)]
  apply (div_lt_iff₀ hn').mpr
  have hl : B / ε < (n : ℝ) := hm.trans_le (by exact_mod_cast hmn)
  rw [mul_comm ε]
  exact hB.trans_lt ((div_lt_iff₀ hε).mp hl)

theorem energy_nonneg (a : ArrayRow) {n : ℕ} (hv : valid a n) : 0 ≤ energy a n :=
  (pack (a n) n).cost_nonneg (penalty_pos hv)

theorem point_le_energy (a : ArrayRow) {n k : ℕ} (hv : valid a n) (hk : k < n) :
    (lags a n k)^2 ≤ energy a n := by
  have h : 0 ≤ remainder a n := (pack (a n) n).residual_nonneg (penalty_pos hv)
  rw [energy_eq_lagCost]
  unfold lagCost
  exact le_add_of_le_of_nonneg
    (Finset.single_le_sum (f := fun i => (lags a n i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk)) h

theorem prefix_comparison (a : ArrayRow) (q : ℕ → ℝ) {k n : ℕ}
    (hv : valid a n) (hk : k ≤ n) :
    energy a n + (∑ i ∈ Finset.range k, (q i - lags a n i)^2) ≤ sectionCost a q n := by
  let d := pack (a n) n
  let x : Fin n → ℝ := fun i => q i.val
  have hs : (∑ i ∈ Finset.range n, (q i - lags a n i)^2) =
      dotProduct (x - d.predictor) (x - d.predictor) := by
    rw [Finset.sum_range]
    unfold dotProduct
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [lags_at a n i, pow_two, x, d, Pi.sub_apply]
  have hl : (∑ i ∈ Finset.range k, (q i - lags a n i)^2) ≤
      ∑ i ∈ Finset.range n, (q i - lags a n i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => sq_nonneg _)
  rw [hs] at hl
  refine le_trans ?_ (d.shift_bound (penalty_pos hv) x)
  exact add_le_add le_rfl hl

theorem reference_prefix (a : ArrayRow) (q : ℕ → ℝ) (hl : LagZero (lags a)) (k : ℕ) :
    Tendsto (fun n => ∑ i ∈ Finset.range k, (q i - lags a n i)^2)
      atTop (nhds (prefixEnergy q k)) := by
  unfold prefixEnergy
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | succ k ih =>
    have hq : Tendsto (fun _ : ℕ => q k) atTop (nhds (q k)) := tendsto_const_nhds
    have hh := hq.sub (hl k)
    simpa only [Finset.sum_range_succ, sub_zero, pow_two] using ih.add (hh.mul hh)

/-- Direct comparison at a fixed prefix, followed by the large-prefix limit. -/
theorem energy_zero_of_reference (a : ArrayRow) (q : ℕ → ℝ)
    (hv : ∀ᶠ n in atTop, valid a n) (href : ReferenceFilter a q) (hl : LagZero (lags a)) :
    Tendsto (energy a) atTop (nhds 0) := by
  obtain ⟨S, hs, hc⟩ := href
  rw [Metric.tendsto_nhds] at hs hc ⊢
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨k, hk⟩ := (hs (ε/4) hε').exists
  rw [Real.dist_eq, abs_lt] at hk
  have hp := reference_prefix a q hl k
  rw [Metric.tendsto_nhds] at hp
  filter_upwards [hv, eventually_ge_atTop k, hc (ε/4) hε', hp (ε/4) hε'] with n hn hkn h₁ h₂
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (energy_nonneg a hn)]
  linarith only [hk.1, h₁.2, h₂.1, prefix_comparison a q hn hkn, hε]

theorem lags_of_energy_zero (a : ArrayRow) (hv : ∀ᶠ n in atTop, valid a n)
    (he : Tendsto (energy a) atTop (nhds 0)) : LagZero (lags a) := by
  intro k
  rw [Metric.tendsto_nhds] at he ⊢
  intro ε hε
  filter_upwards [hv, eventually_ge_atTop (k+1), he (ε^2) (pow_pos hε 2)] with n hn hkn h
  rw [Real.dist_eq, sub_zero] at h ⊢
  have hp := point_le_energy (k := k) a hn hkn
  have hs := lt_of_le_of_lt (hp.trans (le_abs_self _)) h
  apply lt_of_not_ge
  intro hge
  have hh := pow_le_pow_left₀ hε.le hge 2
  rw [sq_abs] at hh
  exact (not_le_of_gt hs) hh

theorem fixed_iff_zero (a : ArrayRow) (q : ℕ → ℝ)
    (hv : ∀ᶠ n in atTop, valid a n) (href : ReferenceFilter a q) :
    LagZero (lags a) ↔ Tendsto (energy a) atTop (nhds 0) :=
  ⟨energy_zero_of_reference a q hv href, lags_of_energy_zero a hv⟩

end UniversalRHTransfer.FixedLag
end
