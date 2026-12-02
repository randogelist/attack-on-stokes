import MethbokeAddon.WeakFouriermanB.LocalGalerkinBounds

/-! A common enstrophy peak extends past its endpoint and bounds the time-integrated H²
norm for precisely the chosen finite Galerkin trajectories. -/

set_option autoImplicit false

namespace ModifiedNSE.CofinalEnergy
noncomputable section
open Set MeasureTheory SingularClosure MethbokeAddon.WeakFouriermanB
open scoped Interval

private theorem extended_cap {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hcap : ∀ t ∈ Icc (0 : ℝ) H, coefficientDissipation N (g.coeff t) ≤ K) :
    ∀ t ∈ Icc (0 : ℝ) (H + localGalerkinTime ν K),
      coefficientDissipation N (g.coeff t) ≤ 2 * (K + 1) := by
  let y := fun t => coefficientDissipation N (g.coeff t)
  let d := fun t => coefficientEnstrophyRate ν N (g.coeff t)
  let κ := galerkinEnstrophyConstant / ν ^ 3
  let δ := localGalerkinTime ν K
  have hκ : 0 ≤ κ := div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg hν.le _)
  have hδ : 0 ≤ δ := (localGalerkinTime_pos hν hK).le
  have hshift (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r => y (H + r)) (d (H + s)) (Ici 0) s := by
    have hout : HasDerivWithinAt y (d (H + s)) (Ici 0) (H + s) :=
      g.coefficientDissipation_hasDerivWithinAt (add_nonneg hH hs)
    have hin : HasDerivWithinAt (fun r : ℝ => H + r) 1 (Ici 0) s :=
      ((hasDerivAt_id s).const_add H).hasDerivWithinAt
    have hmap : MapsTo (fun r : ℝ => H + r) (Ici 0) (Ici 0) :=
      fun _ hr => add_nonneg hH hr
    simpa only [Function.comp_def, mul_one] using hout.comp s hin hmap
  have hcont : ContinuousOn (fun s => y (H + s)) (Icc 0 δ) := fun t ht =>
    (hshift t ht.1).continuousWithinAt.mono (fun r hr => hr.1)
  have hstart : y (H + 0) ≤ K := by
    simpa only [add_zero] using hcap H ⟨hH, le_rfl⟩
  have hstep : ∀ s ∈ Icc (0 : ℝ) δ, y (H + s) ≤ 2 * (K + 1) := by
    apply cubic_short_time_barrier (d := fun s => d (H + s)) hκ hK hδ le_rfl hcont hstart
    · exact fun s hs => hshift s hs.1
    · intro s hs
      have h := galerkin_local_cubic_inequality ν hν a N g (H + s) (add_nonneg hH hs.1)
      have hz := mul_nonneg hν.le (coefficientLaplacianSquare_nonneg N (g.coeff (H + s)))
      change coefficientEnstrophyRate ν N (g.coeff (H + s)) ≤ _
      exact (le_add_of_nonneg_right hz).trans h
  intro t ht
  by_cases h : t ≤ H
  · exact (hcap t ⟨ht.1, h⟩).trans (by linarith)
  · have hs : t - H ∈ Icc (0 : ℝ) δ :=
      ⟨sub_nonneg.mpr (le_of_not_ge h), sub_le_iff_le_add.mpr (by
        simpa only [add_comm δ H] using (show t ≤ H + δ from ht.2))⟩
    simpa only [show H + (t - H) = t by ring] using hstep (t - H) hs

/-- Integrating the finite-dimensional enstrophy differential inequality bounds H²
on the whole window, including the newly reached segment. -/
private theorem h2_integral_of_cap {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {T B : ℝ} (hT : 0 ≤ T)
    (hcap : ∀ t ∈ Icc (0 : ℝ) T, coefficientDissipation N (g.coeff t) ≤ B) :
    (∫ t in (0 : ℝ)..T, ‖g.sobolevState 2 t‖ ^ 2) ≤
      (T * (ν * (3 * B) + (galerkinEnstrophyConstant / ν ^ 3) * B ^ 3) + B) / ν := by
  let y := fun t => coefficientDissipation N (g.coeff t)
  let d := fun t => coefficientEnstrophyRate ν N (g.coeff t)
  let P := fun t => ‖g.sobolevState 2 t‖ ^ 2
  let κ := galerkinEnstrophyConstant / ν ^ 3
  let M := ν * (3 * B) + κ * B ^ 3
  have hκ : 0 ≤ κ := div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg hν.le _)
  have hy : ContinuousOn y (Icc 0 T) :=
    g.coefficientDissipation_continuousOn.mono (fun t ht => ht.1)
  have hd : IntervalIntegrable d volume 0 T :=
    (g.coefficientEnstrophyRate_continuousOn.mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hT
  have hP : IntervalIntegrable P volume 0 T :=
    (((g.sobolevState_continuousOn 2).norm.pow 2).mono
      (fun t ht => ht.1)).intervalIntegrable_of_Icc hT
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt y (d t) t :=
    (g.coefficientDissipation_hasDerivWithinAt ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have hFTC : (∫ t in (0 : ℝ)..T, d t) = y T - y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hy hderiv hd
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ν * P t + d t ≤ M := by
    have hE := coefficientEnergy_le_dissipation N (g.coeff t)
    have hY := hcap t ht
    have hlo : coefficientEnergy N (g.coeff t) + 2 * y t ≤ 3 * B := by
      dsimp only [y]
      linarith only [hE, hY]
    have hcube := pow_le_pow_left₀ (coefficientDissipation_nonneg N (g.coeff t)) hY 3
    have hrate := galerkin_local_cubic_inequality ν hν a N g t ht.1
    calc
      ν * P t + d t = ν * (coefficientEnergy N (g.coeff t) + 2 * y t) +
          (d t + ν * coefficientLaplacianSquare N (g.coeff t)) := by
        change ν * (‖finiteSobolev 2 N (g.coeff t)‖ ^ 2) + _ = _
        rw [finiteSobolev_H2_norm_sq]
        dsimp only [y]
        ring
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hlo hν.le)
        (hrate.trans (mul_le_mul_of_nonneg_left hcube hκ))
  have hsum : (∫ t in (0 : ℝ)..T, ν * P t + d t) ≤ (∫ _ in (0 : ℝ)..T, M) :=
    intervalIntegral.integral_mono_on hT ((hP.const_mul ν).add hd) intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_add (hP.const_mul ν) hd, intervalIntegral.integral_const_mul,
    hFTC, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsum
  change (∫ t in (0 : ℝ)..T, P t) ≤ (T * M + B) / ν
  apply (le_div_iff₀ hν).mpr
  have hlast : 0 ≤ y T := coefficientDissipation_nonneg N (g.coeff T)
  have hfirst : y 0 ≤ B := hcap 0 ⟨le_rfl, hT⟩
  linarith only [hsum, hlast, hfirst]

/-- A common enstrophy bound on any chosen cutoff sequence supplies a common H²
integral on a strictly longer interval for that same sequence. -/
theorem h2_past_window {ν : ℝ} (hν : 0 < ν) {a : Field} (φ : ℕ → ℕ)
    (g : ∀ n : ℕ, GalerkinSolution ν a (φ n + 1))
    {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hcap : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) H,
      coefficientDissipation (φ n + 1) ((g n).coeff t) ≤ K) :
    ∃ T : ℝ, H < T ∧ ∃ S : ℝ, 0 ≤ S ∧ ∀ n : ℕ,
      (∫ t in (0 : ℝ)..T, ‖(g n).sobolevState 2 t‖ ^ 2) ≤ S := by
  let T := H + localGalerkinTime ν K
  let B := 2 * (K + 1)
  let κ := galerkinEnstrophyConstant / ν ^ 3
  have hHT : H < T := lt_add_of_pos_right H (localGalerkinTime_pos hν hK)
  have hT : 0 ≤ T := hH.trans hHT.le
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hκ : 0 ≤ κ := div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg hν.le _)
  refine ⟨T, hHT, (T * (ν * (3 * B) + κ * B ^ 3) + B) / ν, ?_, ?_⟩
  · positivity
  · intro n
    exact h2_integral_of_cap hν (g n) hT (extended_cap hν (g n) hH hK (hcap n))

end
end ModifiedNSE.CofinalEnergy
