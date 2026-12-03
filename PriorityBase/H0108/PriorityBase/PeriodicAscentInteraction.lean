import ModifiedNSE.GalerkinCoefficientLimit

/-! A four-dimensional native Galerkin interaction invisible in the initial
three-dimensional average. Coordinate zero is the direction being averaged. -/
namespace PriorityBase.PeriodicAscent
open ModifiedNSE Filter
noncomputable section

private abbrev waveP : Mode 4 := ![1,0,0,0]
private abbrev waveQ : Mode 4 := ![-1,1,0,0]
private abbrev meanWave : Mode 4 := ![0,1,0,0]

/-- Two real cosine waves with different polarizations. Their coefficients
are 1 on each of the two conjugate frequencies. -/
private def waves (r : Mode 4) (i : Fin 4) : ℂ :=
  if ((r = waveP ∨ r = -waveP) ∧ i = 1) ∨ ((r = waveQ ∨ r = -waveQ) ∧ i = 2) then 1 else 0

private theorem waves_zero {r : Mode 4} (hp : r ≠ waveP) (hnp : r ≠ -waveP)
    (hq : r ≠ waveQ) (hnq : r ≠ -waveQ) (i : Fin 4) : waves r i = 0 := by
  simp only [waves,hp,hnp,hq,hnq,false_or,false_and,if_false]

private theorem mean_zero_wave {r : Mode 4} (h : r 0 = 0) : ∀ i, waves r i = 0 := by
  apply waves_zero <;> intro eq <;> subst r <;> norm_num [waveP,waveQ] at h

private theorem real_waves (r : Mode 4) (i : Fin 4) : waves (-r) i = star (waves r i) := by
  simp only [waves,neg_eq_iff_eq_neg,neg_neg]
  split <;> split <;> simp <;> tauto

private theorem solenoidal_waves (r : Mode 4) : (∑ i, (r i : ℂ) * waves r i) = 0 := by
  by_cases hp : r = waveP
  · subst r; simp (disch := decide) [waves,waveP,waveQ]
  by_cases hn : r = -waveP
  · subst r; simp (disch := decide) [waves,waveP,waveQ]
  by_cases hq : r = waveQ
  · subst r; simp (disch := decide) [waves,waveP,waveQ]
  by_cases hqn : r = -waveQ
  · subst r; simp (disch := decide) [waves,waveP,waveQ]
  simp [waves_zero hp hn hq hqn]

private theorem mean_transport {N : ℕ} (hN : waveP ∈ unitModes 4 N) :
    transportMode N waves meanWave 2 = (2 * Real.pi : ℝ) * Complex.I := by
  unfold transportMode
  rw [Finset.sum_eq_single waveP]
  · have eq : meanWave-waveP = waveQ := by decide
    rw [eq]
    simp (disch := decide) [waves,waveP,waveQ,meanWave]
  · intro r _ hr
    by_cases hn : r = -waveP
    · subst r; simp (disch := decide) [waves,waveP,waveQ,meanWave]
    by_cases hq : r = waveQ
    · subst r; simp (disch := decide) [waves,waveP,waveQ,meanWave]
    by_cases hqn : r = -waveQ
    · subst r; simp (disch := decide) [waves,waveP,waveQ,meanWave]
    simp [waves_zero hr hn hq hqn]
  · exact fun hn => False.elim (hn hN)



/-- Averaging in the first coordinate discards every initial mode of this
real solenoidal Fourier polynomial. The actual projected ODE nevertheless
has a nonzero derivative in a retained, nonzero mode at every large cutoff. -/
theorem transverse_modes_force_average (ν : ℝ) :
    ∃ (a : Coeff 4) (k : Mode 4) (i : Fin 4),
      (∀ r j, a (-r) j = star (a r j)) ∧ (∀ r, (∑ j, (r j : ℂ) * a r j) = 0) ∧
      (∀ r : Mode 4, r 0 = 0 → ∀ j, a r j = 0) ∧
      k 0 = 0 ∧ ∀ᶠ N : ℕ in atTop, k ∈ unitModes 4 N ∧
        (∀ r, r ∉ unitModes 4 N → ∀ j, a r j = 0) ∧
        periodicGalerkinRhs ν N a k i = -((2 * Real.pi : ℝ) * Complex.I) ∧
        periodicGalerkinRhs ν N a k i ≠ 0 := by
  refine ⟨waves,meanWave,2,real_waves,solenoidal_waves,fun _ => mean_zero_wave,rfl,?_⟩
  have mem := @GalerkinCoefficientLimit.eventually_mem_unitModes 4
  filter_upwards [mem (k := waveP) (by decide),mem (k := -waveP) (by decide),
    mem (k := waveQ) (by decide),mem (k := -waveQ) (by decide),mem (k := meanWave) (by decide)] with N hp hn hq hm hk
  have eq : periodicGalerkinRhs ν N waves meanWave 2 = -((2 * Real.pi : ℝ) * Complex.I) := by
    have hzero := mean_zero_wave (r := meanWave) rfl 2
    have hk0 : meanWave ≠ 0 := by decide
    simp only [periodicGalerkinRhs,hzero,mul_zero,zero_sub,lerayMode,if_neg hk0]
    change -(transportMode N waves meanWave 2 - ((0 : ℤ) : ℂ) * _ / _) = _
    simp [mean_transport hp]
  refine ⟨hk,fun r h => waves_zero (fun e => h (e ▸ hp)) (fun e => h (e ▸ hn))
    (fun e => h (e ▸ hq)) (fun e => h (e ▸ hm)),eq,?_⟩
  rw [eq]
  simp [Real.pi_ne_zero]

end
end PriorityBase.PeriodicAscent
