import Spine.WXGeometry

/-! Transfer of continuous periodic tests from two equal antipodal windows.
The second harmonic gives the set-level rigidity via Fourier saturation. -/

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

def SunArcMoments (Γ : Set ℝ) (a b β : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
    (∫ x in Γ, f x) = (∫ x in -a..a, f (x+β)) +
      ∫ x in Real.pi-b..Real.pi+b, f (x+β)

/-- Full-period version of the half-turn window identity. -/
theorem sun_two_windows {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    (∫ x in symArcs t 2, f x) =
      (∫ x in -(Real.pi*t/2)..(Real.pi*t/2), f x) +
      (∫ x in Real.pi-Real.pi*t/2..Real.pi+Real.pi*t/2, f x) := by
  let Γ := symArcs t 2
  let h := Real.pi*t/2
  let g (x : ℝ) := f (x+Real.pi)
  have hg : Continuous g := hc.comp (continuous_id.add continuous_const)
  have hm := measurableSet_symArcs t 2
  have hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hπ : Function.Periodic (diskDensity Γ) Real.pi := by
    have hper := diskDensity_symArcs_periodic t (show 0 < (2 : ℕ) from Nat.succ_pos 1)
    rw [Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at hper
    exact hper
  have hi : (∫ x in Γ, g x) = ∫ x in Γ, f x := by
    let w (x : ℝ) := diskDensity Γ x * f x
    have hw : Function.Periodic w (2 * Real.pi) := (diskDensity_periodic Γ).mul hp
    have he (x : ℝ) : diskDensity Γ x * g x = w (x+Real.pi) := by
      unfold w g
      rw [hπ x]
    have hi := hw.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hi
    rw [← diskDensity_mul_integral hs hm g, ← diskDensity_mul_integral hs hm f]
    simp only [he]
    rw [intervalIntegral.integral_comp_add_right w, zero_add, add_comm (2 * Real.pi), hi]
  have hfg : Function.Periodic (fun x => f x + g x) Real.pi := by
    intro x
    change f (x+Real.pi) + f (x+Real.pi+Real.pi) = f x + f (x+Real.pi)
    rw [add_assoc, ← two_mul Real.pi, hp x, add_comm]
  have he := two_arc_window_integral (f := fun x => f x + g x) ht (hc.add hg) hfg
  have hsub : Γ ⊆ Icc (0 : ℝ) (2 * Real.pi) := hs.trans Ico_subset_Icc_self
  have hfΓ : IntegrableOn f Γ volume := hc.integrableOn_Icc.mono_set hsub
  have hgΓ : IntegrableOn g Γ volume := hg.integrableOn_Icc.mono_set hsub
  rw [integral_add hfΓ hgΓ,
    hi, intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at he
  have he' : (∫ x in -h..h, g x) = ∫ x in Real.pi-h..Real.pi+h, f x := by
    rw [show Real.pi-h = -h+Real.pi by ring, add_comm Real.pi h]
    exact intervalIntegral.integral_comp_add_right f Real.pi
  change (∫ x in Γ, f x) = (∫ x in -h..h, f x) + (∫ x in Real.pi-h..Real.pi+h, f x)
  rw [← he']
  linarith only [he]

theorem sun_arc_transfer {Γ : Set ℝ} {α β : ℝ}
    (_hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (_hm : MeasurableSet Γ)
    (ha : α ∈ Ioo (0 : ℝ) 1) (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β)
    (f : ℝ → ℝ) (hc : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    (∫ x in Γ, f x) = ∫ x in symArcs α 2, f (x+β) := by
  have hc' : Continuous (fun x => f (x+β)) := hc.comp (continuous_id.add continuous_const)
  have hp' : Function.Periodic (fun x => f (x+β)) (2 * Real.pi) := by
    intro x
    change f (x + 2 * Real.pi + β) = f (x+β)
    rw [add_right_comm, hp (x+β)]
  exact (he f hc hp).trans (sun_two_windows ha hc' hp').symm

theorem sun_arc_second_moment {Γ : Set ℝ} {α β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (ha : α ∈ Ioo (0 : ℝ) 1) (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β) :
    (∫ x in Γ, Real.cos (2 * (x-β))) = 2 * Real.sin (Real.pi * α) := by
  let f (x : ℝ) := Real.cos (2 * (x-β))
  have hc : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro x
    unfold f
    rw [show 2 * (x + 2 * Real.pi - β) = 2 * (x-β) + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  refine (sun_arc_transfer hs hm ha he f hc hp).trans ?_
  simp only [f, add_sub_cancel_right]
  exact second_moment_of_symmetric (E := symArcs α 2) ha (by simp) (by simp)

theorem sun_arc_rotation {Γ : Set ℝ} {α β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (ha : α ∈ Ioo (0 : ℝ) 1) (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β) :
    ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α 2)) = 0 ∧
      volume (rotSet ϕ (symArcs α 2) \ Γ) = 0 := by
  have htwo : 0 < (2 : ℕ) := Nat.succ_pos 1
  apply rotation_of_fourierSaturation hs hm ha htwo
  apply (fourierSaturation_iff hs hv ha htwo).mpr
  refine ⟨β, ?_⟩
  rw [Nat.cast_ofNat]
  exact (sun_arc_second_moment hs hm ha he).ge

#print axioms sun_arc_transfer
#print axioms sun_arc_rotation

end SteklovOdd
