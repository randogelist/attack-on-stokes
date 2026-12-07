import NavierStokes.ComparatorBridge

/-! # Viscosity scaling for the unforced periodic Clay equations

At viscosity `c * ν`, the velocity `c • v x (c * t)` and the pressure
`c ^ 2 • p x (c * t)` satisfy the same periodic comparator conditions.
The time derivative is taken within `Ici 0`, including at the initial time.
-/

noncomputable section

open Set Function InnerProductSpace
open scoped ContDiff Laplacian

namespace StrongMeasureman.AllDimensions.ClayViscosity
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ComparatorBridge

private theorem scale_time_deriv {v : Space → ℝ → Space}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0))
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (x : Space) :
    derivWithin (fun s => c • v x (c * s)) (Ici 0) t =
      (c * c) • derivWithin (v x) (Ici 0) (c * t) := by
  have hd : ContDiffOn ℝ ∞ (v x) (Ici 0) :=
    hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun s hs => ⟨mem_univ _, hs⟩)
  have he := (hd.differentiableOn (by simp) _ (mul_nonneg hc ht)).hasDerivWithinAt
  have hscale := (((hasDerivAt_id t).const_mul c).hasDerivWithinAt (s := Ici 0))
  have hcomp := (he.scomp t hscale (fun s hs => mul_nonneg hc hs)).const_smul c
  simpa only [comp_def, id_eq, Pi.smul_def, mul_one, smul_smul] using
    hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem scale_initial {u : Space → Space} (hu : Comparator.InitialVelocityConditionPeriodic u)
    (c : ℝ) : Comparator.InitialVelocityConditionPeriodic (fun x => c • u x) := by
  refine ⟨⟨?_, hu.smooth.const_smul c⟩, ?_⟩
  · intro x
    rw [Comparator.divergence_smul c (hu.smooth.differentiable (by simp) x), hu.div_free x, mul_zero]
  · intro x i
    exact congrArg (c • ·) (hu.isOnePeriodic x i)

/-- A nonnegative simultaneous change of time and amplitude carries an unforced
periodic solution of viscosity ν to viscosity cν, including the equation at zero. -/
theorem scale_solution {ν c : ℝ} (hc : 0 ≤ c) {u : Space → Space}
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u (fun _ _ => 0) v p) :
    Comparator.NavierStokesExistenceAndSmoothnessPeriodic (c * ν) (fun x => c • u x)
      (fun _ _ => 0) (fun x t => c • v x (c * t)) (fun x t => (c ^ 2) • p x (c * t)) := by
  have hv := fromComparator_smooth h.velocity_smooth
  have hp := fromComparator_smooth h.pressure_smooth
  refine ⟨⟨?_, ?_, ?_, toComparator_smooth (rescale_smooth hv c hc),
    toComparator_smooth (rescale_smooth hp (c ^ 2) hc)⟩, ?_, ?_⟩
  · intro x t ht
    have hct := mul_nonneg hc ht
    have hs := smooth_space_slice hv hct
    have hs2 := (hs.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le).contDiffAt (x := x)
    have hL : Δ (fun y => c • v y (c * t)) x = c • Δ (v · (c * t)) x :=
      laplacian_smul c hs2
    have hA := rescale_advection c c (fromComparator v) t x
    have hG := rescale_gradient (c ^ 2) c (fromComparator p) t x
    rw [gradient_eq, gradient_eq] at hG
    change gradient (fun y => (c ^ 2) • p y (c * t)) x = (c ^ 2) • gradient (p · (c * t)) x at hG
    change fderiv ℝ (fun y => c • v y (c * t)) x (c • v x (c * t)) =
      (c ^ 2) • fderiv ℝ (v · (c * t)) x (v x (c * t)) at hA
    rw [scale_time_deriv h.velocity_smooth hc ht x, hA, hL, hG, ← pow_two]
    have he := congrArg (fun z : Space => (c ^ 2) • z) (h.navier_stokes x (c * t) hct)
    simpa only [add_zero, smul_add, smul_sub, smul_smul,
      show (c * ν) * c = c ^ 2 * ν by ring] using he
  · intro x t ht
    have hs := smooth_space_slice hv (mul_nonneg hc ht)
    change ContDiff ℝ ∞ (fun x => v x (c * t)) at hs
    rw [Comparator.divergence_smul c (hs.differentiable (by simp) x),
      h.div_free x _ (mul_nonneg hc ht), mul_zero]
  · intro x
    simp [h.initial_condition]
  · intro t ht x i
    exact congrArg (c • ·) (h.isOnePeriodic_velocity _ (mul_nonneg hc ht) x i)
  · intro t ht x i
    exact congrArg ((c ^ 2) • ·) (h.isOnePeriodic_pressure _ (mul_nonneg hc ht) x i)

/-- One smooth periodic datum without an unforced global solution at a positive
viscosity produces such a datum at every positive viscosity. -/
theorem obstruction_all_viscosities {μ : ℝ} (hμ : 0 < μ)
    (hbad : ∃ a : Space → Space, Comparator.InitialVelocityConditionPeriodic a ∧
      ¬ ∃ v p, Comparator.NavierStokesExistenceAndSmoothnessPeriodic μ a (fun _ _ => 0) v p)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ a : Space → Space, Comparator.InitialVelocityConditionPeriodic a ∧
      ¬ ∃ v p, Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν a (fun _ _ => 0) v p := by
  obtain ⟨a, ha, hno⟩ := hbad
  let c := ν / μ
  have hc : 0 < c := div_pos hν hμ
  refine ⟨fun x => c • a x, scale_initial ha c, ?_⟩
  rintro ⟨v, p, hs⟩
  have hback := scale_solution (inv_pos.mpr hc).le hs
  have hμ' : c⁻¹ * ν = μ := by
    dsimp [c]
    field_simp
  have ha' : (fun x => c⁻¹ • (c • a x)) = a := by
    funext x
    simp [smul_smul, hc.ne']
  rw [hμ', ha'] at hback
  exact hno ⟨_, _, hback⟩

end StrongMeasureman.AllDimensions.ClayViscosity
