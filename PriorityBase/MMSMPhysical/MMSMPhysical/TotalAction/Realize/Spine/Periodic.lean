import MMSMPhysical.TotalAction.Realize.Spine.Assembly

/-!
BX35. A spectral gap and a classical strip of fixed length suffice for
exponential decay. At the unit torus gap 4π² the action rate is 16π²ν.
-/
noncomputable section
open Filter Set Topology
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace MMSMPhysical.TotalAction.Realize.Late

variable {d : ℕ} {ν lam S t : ℝ} {e A R : ℝ → ℝ} {q : ℝ → ℝ≥0∞}

/-- Read the strip on the original solution starting at time a. -/
def MovingStrips (d : ℕ) (ν : ℝ) (e R : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → Strips d ν (e a) (fun u => R (a+u))

theorem poincare_energy (hv : 0 < ν) (w : OnRay ν e A R)
    (hP : ∀ x, 0 < x → lam * e x ≤ A x) (ht : 0 ≤ t) :
    e t ≤ Real.exp (-(2 * ν * lam * t)) * e 0 := by
  rcases ht.eq_or_lt with hz | hp
  · rw [← hz]
    simp
  have h := Dyadic.damped (L := 2 * ν * lam) (η := 0) (M := e 0)
    (y := e) (dy := fun x => -(2 * ν * A x)) hp le_rfl w.energy_nonneg le_rfl
    (w t hp).kinetic (w t hp).balance (by
      intro x hx
      linarith only [mul_le_mul_of_nonneg_left (hP x hx.1) hv.le])
  simpa only [sub_zero, add_zero] using h

/-- Squaring the estimate on [t−S,t] costs one fixed exponential factor. -/
def periodicConstant (d : ℕ) (ν lam S E : ℝ) : ℝ :=
  (radius d ν S ^ (d-1) * (((2 : ℝ)^d - 1) * E) * Real.exp (2 * ν * lam * S)) ^ 2

theorem periodic_charge (hd : 3 ≤ d) (hv : 0 < ν) (w : OnRay ν e A R)
    (hP : ∀ x, 0 < x → lam * e x ≤ A x) (s : MovingStrips d ν e R)
    (hs : 0 < S) (hel : Eligible d ν (e 0) S) (ht : S ≤ t) :
    R t ^ 2 ≤ periodicConstant d ν lam S (e 0) * Real.exp (-(4 * ν * lam * t)) := by
  have ha := sub_nonneg.mpr ht
  have he := (w t (hs.trans_le ht)).energy (t-S) ⟨ha, sub_le_self _ hs.le⟩
  have hg : e (t-S) ≤ e 0 := by
    rcases ha.eq_or_lt with hz | hp
    · exact le_of_eq (congrArg e hz.symm)
    · exact (w _ hp).no_gain hv hp.le
  have hk := radius_pos d hv hs
  have hr := radius_eq d hv hs
  have hsmall : Eligible d ν (e (t-S)) S :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg)
      (Real.rpow_nonneg hk.le (((d : ℝ)-2)/2))).trans hel
  have hu : Nonempty (Strip d ν (e (t-S)) S (radius d ν S) (R t)) := by
    simpa only [sub_add_cancel] using s (t-S) ha S hs hsmall
  obtain ⟨u⟩ := hu
  have hn := (u.bands hd hv he hs hk hr hsmall).hR
  have hw : 0 ≤ (2 : ℝ)^d - 1 := by
    linarith only [linear_count d, show (0 : ℝ) ≤ d by positivity]
  have hb := (u.sharp hd hv he hs hk hr hsmall).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (poincare_energy hv w hP ha) hw)
      (pow_nonneg hk.le _))
  refine (pow_le_pow_left₀ hn hb 2).trans_eq ?_
  unfold periodicConstant
  rw [show -(2 * ν * lam * (t-S)) = 2 * ν * lam * S + -(2 * ν * lam * t) by ring,
    Real.exp_add, show -(4 * ν * lam * t) = -(2 * ν * lam * t) + -(2 * ν * lam * t) by ring,
    Real.exp_add]
  ring

/-- The window length is chosen once from the initial energy. The strip
at the origin also gives finiteness of the total action. -/
theorem periodic_tail (hd : 3 ≤ d) (hv : 0 < ν) (hl : 0 < lam)
    (w : OnRay ν e A R) (hP : ∀ t, 0 < t → lam * e t ≤ A t)
    (s : MovingStrips d ν e R)
    (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (total (series ν ⊤ q)).toReal - (cost ν ⊤ q T).toReal ≤
        C * Real.exp (-(4 * ν * lam * T)) := by
  have h0 : Strips d ν (e 0) R := by simpa only [zero_add] using s 0 le_rfl
  have hf := strips_total hd hv w h0 hq
  obtain ⟨N, _, hN⟩ := one_horizon hd hv (e 0)
  have hs := horizon_pos N
  refine ⟨periodicConstant d ν lam (horizon N) (e 0) / ((4 * ν * lam) * ν ^ 3),
    div_nonneg (by unfold periodicConstant; exact sq_nonneg _) (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (horizon N)] with T ht
  exact torus_tail (C := periodicConstant d ν lam (horizon N) (e 0))
    hv (by positivity : 0 < 4 * ν * lam) w.continuous hq hf (hs.trans_le ht)
    (fun _ hx => periodic_charge hd hv w hP s hs (hN _ le_rfl) (ht.trans hx))

end MMSMPhysical.TotalAction.Realize.Late
end
