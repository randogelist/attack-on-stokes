import Spine.WeakSupport
import Spine.ProfileBounds
import Spine.ReflectedTrials

/-! Regularize the scalar cost, keeping the set and profile fixed. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- A nonnegative intercept is enough. For each larger denominator we get
a genuine increasing cut map. Only the resulting scalar estimates are
passed to the limit. -/
theorem lower_of_weak_support {k : ℕ} (ho : Odd k) (hk : 0 < k)
    {Γ : Set ℝ} {α : ℝ} (ha : 0 < α) (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    {F : ℝ → ℝ} {d s q : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hq : 0 < q)
    (hQ : ((k : ℝ) + 1) * q = 2 * Real.pi * (d + s * α))
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ d + s * t)
    (href : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) F p) :
    Real.pi / q ≤ steklovEig k Γ := by
  apply div_le_of_larger_denominators Real.pi_pos hq
  intro y hy
  let δ := ((k : ℝ) + 1) * (y - q) / (2 * Real.pi)
  have hk1 : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
  have hp : 0 < δ := div_pos (mul_pos hk1 (sub_pos.mpr hy)) Real.two_pi_pos
  have hδ : 2 * Real.pi * δ = ((k : ℝ) + 1) * (y - q) :=
    mul_div_cancel₀ _ Real.two_pi_pos.ne'
  have hc : ((k : ℝ) + 1) * y = 2 * Real.pi * (d + δ + s * α) := by
    calc
      _ = ((k : ℝ) + 1) * q + ((k : ℝ) + 1) * (y - q) := by ring
      _ = _ := by rw [hQ, ← hδ]; ring
  have hsup' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t ≤ d + δ + s * t :=
    (hsup t ht).trans (add_le_add (le_add_of_nonneg_right hp.le) le_rfl)
  have hy' := hq.trans hy
  exact lower_of_moving_sectors (F := F) ho hy' hne (trialValues_bdd hΓ)
    (fun u _ => moving_of_reflected hk ha hΓ hm hv (add_pos_of_nonneg_of_pos hd hp)
      hs hy' hc hsup' href u)

/-- One support at the selected fraction suffices. The two-arc upper
family already supplies a trial tuple injective on the given set. -/
theorem steklovEig_lower_of_support {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (he : d + s * α = oddCosRecip α)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t)
    (href : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) oddCosRecip p) :
    Real.pi / (2 * Real.pi * oddCosRecip α / ((k : ℝ) + 1)) ≤ steklovEig k Γ := by
  have hr : 0 < r := by omega
  have hk' : 0 < k := by omega
  have hk1 : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
  have hq := div_pos (mul_pos Real.two_pi_pos (oddCosRecip_bounds ha).1) hk1
  obtain ⟨v, hvi, _⟩ :=
    symmetric_upper_trials (orthogonalTrials_of_oddCosInf ha hr hk le_rfl) 1 one_pos
  have hvol : 0 < volume Γ := by
    rw [hv]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  refine lower_of_weak_support ho hk' ha.1 hΓ hm hv ⟨v, hvi.transfer hΓ hvol⟩
    hd hs hq ?_ hsup href
  rw [he, mul_div_cancel₀ _ hk1.ne']

end SteklovOdd
