import Spine.WeakLower
import Spine.InteriorEndpoint
import Spine.ShortMass
import Spine.ProfileGap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Real.Sqrt

/-! Exact moving cuts and normalized minimizing traces at the sharp odd value. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- All trials use the same positive affine cost and the same cut map.
Only their phases and the centered polynomials vary. -/
structure WXCut (k : ℕ) (Γ : Set ℝ) (α q : ℝ) where
  d : ℝ
  s : ℝ
  X : ℝ → ℝ
  z₀ : ℝ
  z : ℕ → ℝ
  p : ℕ → TrigPoly
  hd : 0 < d
  hs : 0 < s
  support : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t
  touch : d + s * α = oddCosRecip α
  continuous : Continuous X
  strictMono : StrictMono X
  origin : X 0 = 0
  period : ∀ y, X (y + ((k : ℝ) + 1) * q) = X y + 2 * Real.pi
  step : ∀ y : ℝ, ∃ t ∈ Icc (0 : ℝ) 1,
    (∫ x in X y..X (y + q), diskDensity Γ x) = (X (y + q) - X y) * t ∧
    (X (y + q) - X y) * (d + s * t) = q
  phase : z₀ ∈ Icc (0 : ℝ) q
  phase_mem : ∀ j, z j ∈ Icc (0 : ℝ) q
  tendsto_phase : Tendsto z atTop (𝓝 z₀)
  mass : ∀ j, bdryL2 Γ (p j) = 1
  zero : ∀ j (i : Fin (k + 1)),
    (∫ x in X (z j + (i.val : ℝ) * q)..X (z j + (i.val : ℝ) * q + q),
      diskDensity Γ x * trigEval (p j) x) = 0
  tendsto_energy : Tendsto (fun j => dirichletEnergy (p j)) atTop (𝓝 (Real.pi / q))

/-- The infinite right slope at zero eliminates the zero intercept case.
The gap at one eliminates a horizontal support at an interior fraction. -/
theorem wx_positive_support {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    ∃ d s : ℝ, 0 < d ∧ 0 < s ∧ d + s * α = oddCosRecip α ∧
      ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t := by
  have hlt : oddCosRecip α < oddCosRecip 1 := by
    rw [oddCosRecip_one]
    exact oddCosRecip_lt_one ha
  obtain ⟨d, s, hd, hs, he, hsup⟩ :=
    affine_support_of_concave oddCosRecip_concave_closed oddCosRecip_zero ha hlt.le
  refine ⟨d, s, hd.lt_of_ne ?_, hs.lt_of_ne ?_, he, hsup⟩
  · intro h
    subst d
    have H := oddCosRecip_div_at_zero.eventually (eventually_gt_atTop s)
    have H' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := by
      have h₁ : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, h₁] with t ht ht₁
      exact ⟨ht, ht₁⟩
    obtain ⟨t, ht, ht'⟩ := (H.and H').exists
    have hv := hsup t ⟨ht'.1.le, ht'.2.le⟩
    rw [zero_add] at hv
    exact (not_lt_of_ge hv) ((lt_div_iff₀ ht'.1).mp ht)
  · intro h
    subst s
    have hv := hsup 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_mul, add_zero] at hv he
    exact hlt.not_ge (hv.trans he.le)

private theorem wx_lower_for_centered {k : ℕ} (hk : 0 < k)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {d s q : ℝ} (hq : 0 < q)
    (hsup : ∀ t ∈ Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    {X : ℝ → ℝ} (hx : StrictMono X)
    (hX : ∀ y, X (y + ((k : ℝ) + 1) * q) = X y + 2 * Real.pi)
    (hstep : ∀ y : ℝ, ∃ t ∈ Icc (0 : ℝ) 1,
      (∫ x in X y..X (y + q), diskDensity Γ x) = (X (y + q) - X y) * t ∧
      (X (y + q) - X y) * (d + s * t) = q)
    (p : TrigPoly) (hr : ReflectedBound (diskDensity Γ) oddCosRecip p) (z : ℝ)
    (hz : ∀ i : Fin (k + 1),
      (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
        diskDensity Γ x * trigEval p x) = 0)
    (hp : 0 < bdryL2 Γ p) :
    Real.pi / q ≤ dirichletEnergy p / bdryL2 Γ p := by
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hper : Function.Periodic (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
      (2 * Real.pi) := by
    intro x
    exact congrArg₂ (· * ·) (diskDensity_periodic Γ x)
      (congrArg (fun r : ℝ => r ^ 2) (trigEval_periodic p x))
  obtain ⟨w, t, B, E, hB, hE, hcost, hpos, hlocal⟩ :=
    sectorEstimate_of_cuts (p := p) hk hq hx hX hstep hsup
      (diskDensity_mul_integrable hm hg) hper (diskDensity_bdryL2 hΓ hm p) hr z hz
  rw [hB] at hp
  rw [hB, hE]
  exact sectorRayleigh Real.pi_pos hq hcost hpos hlocal hp

private theorem wx_centered_trial {k : ℕ} (ho : Odd k)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hne : (trialMaxima k Γ).Nonempty)
    {X : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hc : Continuous X)
    (hX : ∀ y, X (y + ((k : ℝ) + 1) * q) = X y + 2 * Real.pi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℝ) (p : TrigPoly), z ∈ Icc (0 : ℝ) q ∧ bdryL2 Γ p = 1 ∧
      (∀ i : Fin (k + 1),
        (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
          diskDensity Γ x * trigEval p x) = 0) ∧
      dirichletEnergy p < steklovEig k Γ + ε := by
  have hlt : sInf (trialMaxima k Γ) < steklovEig k Γ + ε :=
    lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨u, hu, rfl⟩, hmax⟩ := exists_lt_of_csInf_lt hne hlt
  have hi := diskDensity_integrable hm
  let f (j : Fin (k + 1)) (x : ℝ) := diskDensity Γ x * trigEval (u j) x
  have hfi (j : Fin (k + 1)) : ∀ a b, IntervalIntegrable (f j) volume a b :=
    trialColumn_integrable hi (u j)
  have hfp (j : Fin (k + 1)) : Function.Periodic (f j) (2 * Real.pi) :=
    trialColumn_periodic (diskDensity_periodic Γ) (u j)
  obtain ⟨z, hz, c, hc', hzero⟩ := exists_zero_cutMoments ho hq.le hc hX hfi hfp
  let p : TrigPoly := ∑ j, c j • u j
  have hp : 0 < bdryL2 Γ p := hu c hc'
  let a := (Real.sqrt (bdryL2 Γ p))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have ha2 : a ^ 2 = (bdryL2 Γ p)⁻¹ := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le]
  refine ⟨z, a • p, hz, ?_, ?_, ?_⟩
  · rw [mass_scale Γ p ha.ne', ha2, inv_mul_cancel₀ hp.ne']
  · intro i
    have hz' : (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
        diskDensity Γ x * trigEval p x) = 0 := by
      unfold p
      rw [trialMoment_sum hi]
      exact hzero i
    have hv (x : ℝ) : diskDensity Γ x * trigEval (a • p) x =
        a * (diskDensity Γ x * trigEval p x) := by
      rw [trigEval_scale p ha.ne', mul_left_comm]
    simp only [hv, intervalIntegral.integral_const_mul, hz', mul_zero]
  · have htrial : trialQuot Γ u c ≤ rayleighMax k Γ u :=
      le_csSup (trialValues_bdd hΓ u hu) ⟨c, hc', rfl⟩
    rw [energy_scale p ha.ne', ha2, mul_comm, ← div_eq_mul_inv]
    exact htrial.trans_lt hmax

/-- Sharp spectral equality produces genuine centered finite trials. Their
energies approach the sharp value and their sector phases converge. -/
theorem exists_wxCut {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α q : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (hq : 0 < q) (hQ : ((k : ℝ)+1) * q = 2 * Real.pi * oddCosRecip α)
    (he : steklovEig k Γ = Real.pi / q)
    (href : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) oddCosRecip p) :
    Nonempty (WXCut k Γ α q) := by
  obtain ⟨d, s, hd, hs, ht, hsup⟩ := wx_positive_support ha
  have hQ' : ((k : ℝ)+1) * q = 2 * Real.pi * (d + s * α) := by rw [ht, hQ]
  obtain ⟨X, hc, hx, h0, hX, hstep⟩ :=
    exists_affine_cuts hd hs.le (diskDensity_integrable hm) (diskDensity_range Γ)
      (diskDensity_periodic Γ) (diskDensity_integral hΓ hm hv ha.1) hQ'
  have hr : 0 < r := by omega
  have hk' : 0 < k := by omega
  obtain ⟨v, hvi, _⟩ :=
    symmetric_upper_trials (orthogonalTrials_of_oddCosInf ha hr hk le_rfl) 1 one_pos
  have hvol : 0 < volume Γ := by
    rw [hv]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  have hne : (trialMaxima k Γ).Nonempty :=
    ⟨rayleighMax k Γ v, v, hvi.transfer hΓ hvol, rfl⟩
  have hε (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  choose z p hz hp hz' hu using fun j => wx_centered_trial ho hΓ hm hne hq hc hX (hε j)
  have hlow (j : ℕ) : Real.pi / q ≤ dirichletEnergy (p j) := by
    have hl := wx_lower_for_centered hk' hΓ hm hq hsup hx hX
      (fun y => hstep y q hq) (p j) (href (p j)) (z j) (hz' j) (by rw [hp]; exact one_pos)
    rwa [hp, div_one] at hl
  have hupper : Tendsto (fun j : ℕ => steklovEig k Γ + 1 / ((j : ℝ) + 1))
      atTop (𝓝 (Real.pi / q)) := by
    have hconst : Tendsto (fun _ : ℕ => steklovEig k Γ) atTop (𝓝 (steklovEig k Γ)) :=
      tendsto_const_nhds
    have h := hconst.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    rw [← he]
    exact h
  have hlim : Tendsto (fun j => dirichletEnergy (p j)) atTop (𝓝 (Real.pi / q)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow
      (fun j => (hu j).le)
  obtain ⟨z₀, hz₀, φ, hφ, hφz⟩ := isCompact_Icc.tendsto_subseq hz
  exact ⟨⟨d, s, X, z₀, z ∘ φ, p ∘ φ, hd, hs, hsup, ht, hc, hx, h0, hX,
    fun y => hstep y q hq, hz₀, fun j => hz (φ j), hφz, fun j => hp (φ j),
    fun j => hz' (φ j), hlim.comp hφ.tendsto_atTop⟩⟩

#print axioms wx_positive_support
#print axioms exists_wxCut

end SteklovOdd
