import Spine.SunAttain

/-! Euler identity against every finite polynomial. The residual is
estimated before taking any limit, using purely polynomial perturbations. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sun_euler_quadratic {A B C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A + 2*t*B + t^2*C) : B^2 ≤ A * (C+1) := by
  let t := -B / (C+1)
  have hp := add_pos_of_nonneg_of_pos hc one_pos
  have he : t * (C+1) = -B := div_mul_cancel₀ _ hp.ne'
  have hu : 0 ≤ (A + 2*t*B + t^2*(C+1)) * (C+1) :=
    mul_nonneg (by linarith only [h t, sq_nonneg t]) hp.le
  have hv : (A + 2*t*B + t^2*(C+1)) * (C+1) =
      A * (C+1) + 2*(t*(C+1))*B + (t*(C+1))^2 := by ring
  rw [hv, he] at hu
  linarith only [hu]

private theorem sun_euler_trial (p q : TrigPoly) (t : ℝ) :
    ∃ r : TrigPoly, (∀ x, trigEval r x = trigEval p x + t * trigEval q x) ∧
      dirichletEnergy r = dirichletEnergy p + 2*t*energyPair p q + t^2*dirichletEnergy q := by
  let u : Fin 2 → TrigPoly := fun i => if i = 0 then p else q
  let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else t
  let r := ∑ j, c j • u j
  have h (v : TrigPoly) : energyPair r v = energyPair p v + t * energyPair q v := by
    unfold r
    rw [energyPair_sum (k := 1) u c, Fin.sum_univ_two]
    change 1 * energyPair p v + t * energyPair q v = _
    rw [one_mul]
  refine ⟨r, ?_, ?_⟩
  · intro x
    unfold r
    rw [trigEval_trialSum (k := 1) u c, Fin.sum_univ_two]
    change 1 * trigEval p x + t * trigEval q x = _
    rw [one_mul]
  · rw [← energyPair_self r, h, energyPair_comm p r, h, energyPair_comm q r, h,
      energyPair_comm q p, energyPair_self, energyPair_self]
    ring

variable {E : Set ℝ} {m : ℝ}

noncomputable def sunCov (m : ℝ) (E : Set ℝ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x in E, f x * g x) - (∫ x in E, f x) * (∫ x in E, g x) / m

private theorem sun_euler_expand (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (m : ℝ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    sunTraceVariance m E (fun x => f x + t*g x) =
      sunTraceVariance m E f + 2*t*sunCov m E f g + t^2*sunTraceVariance m E g := by
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u E :=
    hu.integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have he (x : ℝ) : (f x + t*g x)^2 = f x^2 + 2*t*(f x*g x) + t^2*g x^2 := by ring
  have h₁ : IntegrableOn (fun x => f x^2) E := hi (hf.pow 2)
  have h₂ : IntegrableOn (fun x => 2*t*(f x*g x)) E :=
    (hi (hf.mul hg)).const_mul (2*t)
  have h₃ : IntegrableOn (fun x => t^2*g x^2) E := (hi (hg.pow 2)).const_mul (t^2)
  have h₄ : IntegrableOn (fun x => f x^2 + 2*t*(f x*g x)) E := h₁.add h₂
  unfold sunTraceVariance sunCov
  simp only [he]
  rw [integral_add h₄ h₃, integral_add h₁ h₂, integral_add (hi hf) ((hi hg).const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

theorem sun_euler_residual (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (he : MeasurableSet E) (hv : volume E = ENNReal.ofReal m) (p q : TrigPoly) (c : ℝ) :
    (energyPair p q - steklovEig 1 E *
      sunCov m E (fun x => trigEval p x - c) (trigEval q))^2 ≤
      (dirichletEnergy p - steklovEig 1 E * sunVariance E p) *
        (dirichletEnergy q - steklovEig 1 E * sunVariance E q + 1) := by
  have hv' : 0 < volume E := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  have hb := (first_lower_iff_variance hs he hv').mp le_rfl
  apply sun_euler_quadratic (sub_nonneg.mpr (hb q))
  intro t
  obtain ⟨r, hr, henergy⟩ := sun_euler_trial p q t
  have hf : Continuous (fun x => trigEval p x - c) :=
    (analyticOnNhd_trigEval p).continuous.sub continuous_const
  have hg := (analyticOnNhd_trigEval q).continuous
  have hq : sunTraceVariance m E (trigEval q) = sunVariance E q := by
    simpa only [sub_zero] using sun_trace_variance_shift hs hm hv q 0
  have hvx (x : ℝ) : trigEval r x - c = trigEval p x - c + t * trigEval q x := by
    rw [hr]
    ring
  have h := hb r
  rw [henergy, ← sun_trace_variance_shift hs hm hv r c] at h
  simp only [hvx] at h
  rw [sun_euler_expand hs m hf hg t, sun_trace_variance_shift hs hm hv p c, hq] at h
  linarith only [h]

theorem sun_cov_limit {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} (m : ℝ)
    (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hg : MemLp g 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi), (F n x - f x)^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => sunCov m E (F n) g) atTop (𝓝 (sunCov m E f g)) := by
  let D := Ico (0 : ℝ) (2*Real.pi)
  let e (n : ℕ) (x : ℝ) := F n x - f x
  have he (n : ℕ) : MemLp (e n) 2 (volume.restrict D) := (hF n).sub hf
  have hu {u : ℝ → ℝ} (h : MemLp u 2 (volume.restrict D)) :
      Tendsto (fun n => ∫ x in E, F n x * u x) atTop (𝓝 (∫ x in E, f x * u x)) := by
    have hh := (sun_moment_pair_limit h he ht (fun _ => E) (fun _ => hs)).add_const
      (∫ x in E, f x * u x)
    rw [zero_add] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    have hi : IntegrableOn (fun x => F i x * u x) D := (hF i).integrable_mul h
    have hj : IntegrableOn (fun x => f x * u x) D := hf.integrable_mul h
    simp only [e, sub_mul, integral_sub (hi.mono_set hs) (hj.mono_set hs), sub_add_cancel]
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict D) := memLp_const _
  have hmean : Tendsto (fun i => ∫ x in E, F i x) atTop (𝓝 (∫ x in E, f x)) := by
    simpa only [mul_one] using hu hone
  exact (hu hg).sub ((hmean.mul_const (∫ x in E, g x)).div_const m)

private theorem sun_euler_zero {A B : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 0))
    (hB : ∀ n, B n ^ 2 ≤ A n) : Tendsto B atTop (𝓝 0) := by
  have ht := (Real.continuous_sqrt.tendsto 0).comp hA
  rw [Real.sqrt_zero] at ht
  have hn := ht.neg
  rw [neg_zero] at hn
  have hb (n : ℕ) : |B n| ≤ Real.sqrt (A n) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hB n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn ht
    (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)

/-- The energy pairing converges for every approximating sequence, with the
same limit for every choice of its constant coefficients. -/
theorem sun_euler_limit {f : ℝ → ℝ} {p : ℕ → TrigPoly} (hm : 0 < m)
    (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m)
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hn : sunTraceVariance m E f = 1)
    (hp : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 (steklovEig 1 E)))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0)) (q : TrigPoly) :
    Tendsto (fun n => energyPair (p n) q) atTop (𝓝 (steklovEig 1 E *
      ((∫ x in E, f x * trigEval q x) - (∫ x in E, f x) * (∫ x in E, trigEval q x) / m))) := by
  let F (i : ℕ) (x : ℝ) := trigEval (p i) x - (p i).1 0
  have hmem {g : ℝ → ℝ} (h : Continuous g) :
      MemLp g 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
      ((h.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hF (i : ℕ) : MemLp (F i) 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) :=
    hmem ((analyticOnNhd_trigEval (p i)).continuous.sub continuous_const)
  have hcov := (sun_cov_limit m hs hf (hmem (analyticOnNhd_trigEval q).continuous)
    hF ht).const_mul (steklovEig 1 E)
  have hz := sun_limit_variance (p := p) hm hf ht (fun _ => E) (fun _ => hs) (fun _ => hv)
  have hvar : Tendsto (fun i => sunVariance E (p i)) atTop (𝓝 1) := by
    simpa only [hn, sub_add_cancel, zero_add] using hz.add_const (sunTraceVariance m E f)
  have hA := (hp.sub (hvar.const_mul (steklovEig 1 E))).mul_const
    (dirichletEnergy q - steklovEig 1 E * sunVariance E q + 1)
  rw [mul_one, sub_self, zero_mul] at hA
  have hB := sun_euler_zero (B := fun i =>
    energyPair (p i) q - steklovEig 1 E * sunCov m E (F i) (trigEval q)) hA
      (fun i => sun_euler_residual hm hs he hv (p i) q ((p i).1 0))
  simpa only [sub_add_cancel, zero_add, sunCov] using hB.add hcov

theorem SunTraceLimit.euler {f : ℝ → ℝ} (h : SunTraceLimit (steklovEig 1 E) f)
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1) :
    ∃ p : ℕ → TrigPoly, Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 (steklovEig 1 E)) ∧
      Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
        ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0) ∧
      ∀ q : TrigPoly, Tendsto (fun n => energyPair (p n) q) atTop (𝓝 (steklovEig 1 E *
        ((∫ x in E, f x * trigEval q x) - (∫ x in E, f x) * (∫ x in E, trigEval q x) / m))) := by
  obtain ⟨p, hp, ht⟩ := h.approx
  exact ⟨p, hp, ht, sun_euler_limit hm hs he hv h.square hn hp ht⟩

#print axioms sun_euler_residual
#print axioms sun_euler_limit
#print axioms SunTraceLimit.euler

end SteklovOdd
