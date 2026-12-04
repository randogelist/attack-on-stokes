import Spine.Bridges.O2PeriodicShellAdmission

/-!
# O2: saturated shell occupation and positive-measure receiver

The critical charge is bounded on any slice where the sum of the
bounded shell occupations is at most one half. An integrated
occupation bound of one quarter on a unit interval therefore
controls the native supremum of essential infima before a common
horizon. No integral bound on the ordinary critical charge itself
is required.

This is the receiving part of
endpoints/O2_LOGARITHMIC_SHELL_RECURRENCE.md.
The logarithmic physical shell balance and its nonlinear localized
recurrence estimate are separate analytical obligations.
Uncompiled source preparation.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.O2PeriodicOccupationReceiver

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicShellInjection O2PeriodicShellAdmission

noncomputable section

def criticalShell (d m : ℕ) (u : Field (periodic d)) (n : ℕ) : ℝ :=
  scale m n*finiteSq d 0 (shell d n) u

def shellRatio (B y : ℝ) : ℝ := y/(B+y)

def occupation (d m : ℕ) (B : ℝ) (u : Field (periodic d)) : ℝ≥0∞ :=
  ∑' n : ℕ,ENNReal.ofReal (shellRatio B (criticalShell d m u n))

theorem criticalShell_nonneg (d m : ℕ) (u : Field (periodic d)) (n : ℕ) :
    0 ≤ criticalShell d m u n :=
  mul_nonneg (by unfold scale; positivity) (finiteSq_nonneg d 0 (shell d n) u)

theorem shellRatio_nonneg {B y : ℝ} (hB : 0 < B) (hy : 0 ≤ y) :
    0 ≤ shellRatio B y :=
  div_nonneg hy (add_nonneg hB.le hy)

/-- On a good slice the saturation loses at most a factor two. -/
theorem critical_le_twice_ratio {B y : ℝ} (hB : 0 < B) (hy : 0 ≤ y)
    (h : shellRatio B y ≤ 1/2) :
    y ≤ 2*B*shellRatio B y := by
  have hd : 0 < B+y := add_pos_of_pos_of_nonneg hB hy
  have hyB : y ≤ B := by
    have H := (div_le_iff₀ hd).mp h
    linarith only [H]
  unfold shellRatio
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hd).mpr
  have H := mul_le_mul_of_nonneg_left hyB hy
  nlinarith only [H]

theorem finite_ratio_budget (d m : ℕ) (u : Field (periodic d))
    {B : ℝ} (hB : 0 < B)
    (h : occupation d m B u ≤ ENNReal.ofReal (1/2:ℝ))
    (I : Finset ℕ) :
    (∑ n ∈ I,shellRatio B (criticalShell d m u n)) ≤ 1/2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤1/2)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ =>
    shellRatio_nonneg hB (criticalShell_nonneg d m u n))]
  apply le_trans _ h
  unfold occupation
  rw [ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le I le_rfl

theorem finite_critical_budget (d m : ℕ) (u : Field (periodic d))
    {B : ℝ} (hB : 0 < B)
    (h : occupation d m B u ≤ ENNReal.ofReal (1/2:ℝ))
    (I : Finset ℕ) :
    (∑ n ∈ I,criticalShell d m u n) ≤ B := by
  have hs (n : ℕ) : shellRatio B (criticalShell d m u n) ≤ 1/2 := by
    simpa using finite_ratio_budget d m u hB h ({n}:Finset ℕ)
  calc
    _ ≤ ∑ n ∈ I,2*B*shellRatio B (criticalShell d m u n) :=
      Finset.sum_le_sum (fun n _ =>
        critical_le_twice_ratio hB (criticalShell_nonneg d m u n) (hs n))
    _ = (2*B)*(∑ n ∈ I,shellRatio B (criticalShell d m u n)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2*B)*(1/2) :=
      mul_le_mul_of_nonneg_left (finite_ratio_budget d m u hB h I) (by positivity)
    _ = B := by ring

/-- The upper angular radius within a shell pays its gradient
energy by its kinetic energy. -/
theorem shell_gradient_upper (d n : ℕ) (u : Field (periodic d)) :
    finiteSq d 2 (shell d n) u ≤
      (4*radius n^2)*finiteSq d 0 (shell d n) u := by
  classical
  unfold finiteSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  by_cases hz : k=0
  · simp [modeSq,hz]
  · have hr : waveRadius d k ≤ 2*radius n := by
      have H := ((mem_shell d n k).mp hk).2.le
      simpa [radius,pow_succ,mul_comm] using H
    have hp := pow_le_pow_left₀ (waveRadius_nonneg d k) hr 2
    have hp' : waveRadius d k^2 ≤ 4*radius n^2 := by
      nlinarith only [hp]
    simp only [modeSq,hz,if_false,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right hp' (sq_nonneg _)

theorem shell_weighted_gradient_upper (d q n : ℕ) (u : Field (periodic d)) :
    scale q n*finiteSq d 2 (shell d n) u ≤
      4*criticalShell d (q+2) u n := by
  calc
    _ ≤ scale q n*((4*radius n^2)*finiteSq d 0 (shell d n) u) :=
      mul_le_mul_of_nonneg_left (shell_gradient_upper d n u)
        (by unfold scale; positivity)
    _ = _ := by unfold criticalShell scale; rw [pow_add]; ring

/-- A pointwise small occupation controls the extended physical
critical charge, even if its real Fourier sum was not known finite. -/
theorem charge_le_of_occupation (d q : ℕ) (u : Field (periodic d))
    {B : ℝ} (hB : 0 < B)
    (h : occupation d (q+2) B u ≤ ENNReal.ofReal (1/2:ℝ)) :
    torusSq d (q+2) u ≤ ENNReal.ofReal ((2:ℝ)^(q+2)*B) := by
  classical
  have hfinite (F : Finset (Lattice d)) :
      finiteSq d (q+2) F u ≤ (2:ℝ)^(q+2)*B := by
    obtain ⟨I,cover⟩ := finite_shell_cover d F
    have HG : (∑ n ∈ I,scale q n*finiteSq d 2 (shell d n) u) ≤
        4*(∑ n ∈ I,criticalShell d (q+2) u n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun n _ => shell_weighted_gradient_upper d q n u)
    calc
      _ ≤ (2:ℝ)^q*(∑ n ∈ I,scale q n*finiteSq d 2 (shell d n) u) :=
        finite_cutoff_shell_compare d q F I cover u
      _ ≤ (2:ℝ)^q*(4*(∑ n ∈ I,criticalShell d (q+2) u n)) :=
        mul_le_mul_of_nonneg_left HG (by positivity)
      _ = (2:ℝ)^(q+2)*(∑ n ∈ I,criticalShell d (q+2) u n) := by
        rw [pow_add]
        norm_num <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (finite_critical_budget d (q+2) u hB h I) (by positivity)
  rw [torusSq_modes,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d (q+2) u k)]
  exact ENNReal.ofReal_le_ofReal (hfinite F)

/-- The native essential-infimum receiver can use a saturated
occupation bound instead of the full critical time integral.
Use open observation windows to avoid including the common horizon
as an endpoint. Their Lebesgue mass is exactly one. -/
theorem Q_le_of_occupation_windows {d q : ℕ} {ν H B : ℝ}
    {a : Field (periodic d)} (hB : 0 < B)
    (cap : ∀ p : LHPath (periodic d) ν a,
      ∃ S : ℝ, 0 ≤ S ∧ S+1 ≤ H ∧
        (∫⁻ t in Ioo S (S+1),occupation d (q+2) B (p.1 t)) ≤
          ENNReal.ofReal (1/4:ℝ)) :
    Q (periodic d) (torusSq d (q+2)) ν H a ≤
      ENNReal.ofReal ((2:ℝ)^(q+2)*B) := by
  unfold Q
  apply iSup_le
  intro p
  obtain ⟨S,hS,hH,hcap⟩ := cap p
  let μ := volume.restrict (Ioo (0:ℝ) H)
  let μ' := volume.restrict (Ioo S (S+1))
  let f := fun t => torusSq d (q+2) (p.1 t)
  let b := ENNReal.ofReal ((2:ℝ)^(q+2)*B)
  change essInf f μ ≤ b
  have sub : Ioo S (S+1) ⊆ Ioo (0:ℝ) H :=
    fun _ ht => ⟨hS.trans_lt ht.1,ht.2.trans_le hH⟩
  have ha : ∀ᵐ t ∂μ',essInf f μ ≤ f t :=
    (ae_essInf_le (f:=f) (μ:=μ)).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl))
  by_contra! h
  have bad : ∀ᵐ t ∂μ',
      ENNReal.ofReal (1/2:ℝ) ≤ occupation d (q+2) B (p.1 t) := by
    filter_upwards [ha] with t ht
    by_contra! hn
    exact (not_lt_of_ge (charge_le_of_occupation d q (p.1 t) hB hn.le))
      (h.trans_le ht)
  have mass : μ' univ=1 := by
    change (volume.restrict (Ioo S (S+1))) univ=1
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,show S+1-S=1 by ring]
    simp
  have L : ENNReal.ofReal (1/2:ℝ) ≤
      ∫⁻ t,occupation d (q+2) B (p.1 t) ∂μ' := by
    simpa only [lintegral_const,mass,mul_one] using lintegral_mono_ae bad
  have absurd : ENNReal.ofReal (1/2:ℝ) ≤ ENNReal.ofReal (1/4:ℝ) :=
    L.trans hcap
  have hr := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤1/4)).mp absurd
  norm_num at hr

/-- This receiving premise permits large amplitudes on brief sets.
The analytical logarithmic recurrence condition is intended to
supply it, not to assume the full critical integral is finite. -/
def OccupationWindowDepletion (d : ℕ) (ν B : ℝ) : Prop :=
  ∀ a : Field (periodic d),Admissible (periodic d) a →
    ∃ H : ℝ,0 < H ∧ ∀ p : LHPath (periodic d) ν a,
      ∃ S : ℝ,0 ≤ S ∧ S+1 ≤ H ∧
        (∫⁻ t in Ioo S (S+1),occupation d (d-2) B (p.1 t)) ≤
          ENNReal.ofReal (1/4:ℝ)

theorem O2_PERIODIC_ADMISSION_OF_OCCUPATION_WINDOWS
    (d : ℕ) (hd : 4 ≤ d) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (dep : OccupationWindowDepletion d ν
      ((ν/(2*D))^2/(2*(2:ℝ)^(d-2)))) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  intro a ha
  let B := (ν/(2*D))^2/(2*(2:ℝ)^(d-2))
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨H,hH,windows⟩ := dep a ha
  let q := d-4
  have hm : q+2=d-2 := by dsimp [q]; omega
  have hw : ∀ p : LHPath (periodic d) ν a,
      ∃ S : ℝ,0 ≤ S ∧ S+1 ≤ H ∧
        (∫⁻ t in Ioo S (S+1),occupation d (q+2) B (p.1 t)) ≤
          ENNReal.ofReal (1/4:ℝ) := by
    rw [hm]
    exact windows
  have hQ := Q_le_of_occupation_windows hB hw
  rw [hm] at hQ
  have he : (2:ℝ)^(d-2)*B=(ν/(2*D))^2/2 := by
    dsimp [B]
    field_simp <;> ring
  rw [he] at hQ
  have hsmall : ENNReal.ofReal ((ν/(2*D))^2/2) < criticalThreshold D ν := by
    unfold criticalThreshold
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith only [show 0 < (ν/(2*D))^2 by positivity]
  exact ⟨H,hH,hQ.trans_lt hsmall⟩

#check @charge_le_of_occupation
#check @Q_le_of_occupation_windows
#check @O2_PERIODIC_ADMISSION_OF_OCCUPATION_WINDOWS

end
end AttackOnStokes.Bridges.O2PeriodicOccupationReceiver
