import QFASafeH1Restart.HeatModeEnergy

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Filter MeasureTheory QFA.Representation QFA.Endpoints.Restart
open scoped ENNReal NNReal Topology

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local irreducible] restartPathGraph

private theorem unweighted_field_eLpNorm_le {s B : ℝ} (hs : 0 < s) (g : SpatialL2)
    (V : Lp Space 3 (volume : Measure Space)) (hV : ‖V‖ ≤ B)
    (hmatch : ⇑(s^(1/4 : ℝ) • g) =ᵐ[volume] ⇑V) :
    eLpNorm g 3 volume ≤ ENNReal.ofReal (s^(-(1/4) : ℝ) * B) := by
  let k := s^(1/4 : ℝ)
  have hk : k ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have he : ⇑g =ᵐ[volume] ⇑(k⁻¹ • V) := by
    filter_upwards [hmatch, Lp.coeFn_smul k g, Lp.coeFn_smul k⁻¹ V] with z h₁ h₂ h₃
    exact (inv_smul_smul₀ hk (g z)).symm.trans
      ((congrArg (k⁻¹ • ·) (h₂.symm.trans h₁)).trans h₃.symm)
  rw [eLpNorm_congr_ae he, ← Lp.enorm_def, ← ofReal_norm, Real.rpow_neg hs.le]
  apply ENNReal.ofReal_le_ofReal
  change ‖k⁻¹ • V‖ ≤ k⁻¹ * B
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hs.le _))]
  exact mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (Real.rpow_nonneg hs.le _))

set_option maxHeartbeats 1600000 in
/-- Each weak derivative of the actual positive-time velocity has the unweighted
L³ bound following from its coordinate in the complete restart space. -/
theorem restart_gradient_eLpNorm_le {T : ℝ} (v : PhysicalRestartPath T)
    (s : Set.Ioc (0 : ℝ) T) (j : Fin 3) :
    let s₀ : Set.Icc (0 : ℝ) T := ⟨s.val, s.property.1.le, s.property.2⟩
    eLpNorm ((v.val.1 s₀).val j.succ) 3 volume ≤ ENNReal.ofReal (s.val^(-(1/4) : ℝ) * ‖v‖) := by
  exact unweighted_field_eLpNorm_le s.property.1 _ (v.val.2 j s)
    (((v.val.2 j).norm_coe_le_norm s).trans ((norm_le_pi_norm v.val.2 j).trans (norm_snd_le v.val)))
    (restartPath_compatible v s j)

/-- The relative transport pairing uses one weak spatial derivative of the
difference and L³ bounds on the derivatives of the comparison field. -/
private theorem physical_relative_pairing_bound {w : SpatialL2} {W : Fin 3 → SpatialL2}
    (hw : SpatialWeakGradient w W) (D : Fin 3 → SpatialL2) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ j, eLpNorm (D j) 3 volume ≤ ENNReal.ofReal B) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    |∫ z : Space, inner ℝ (∑ j : Fin 3, inner ℝ (w z) (coordinateVector j) • D j z) (w z)| ≤
      C * Real.sqrt (3 * gradientEnergy W) * (3*B) * ‖w‖ := by
  letI : ENNReal.HolderTriple 6 3 2 := by
    have h : Real.HolderTriple (6 : ℝ) 3 2 := by constructor <;> norm_num
    simpa using h.ennrealOfReal
  let C := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  let F (j : Fin 3) (z : Space) := inner ℝ (w z) (coordinateVector j) • D j z
  let N (z : Space) := ∑ j : Fin 3, F j z
  have hsum : ∑ j, eLpNorm (D j) 3 volume ≤ ENNReal.ofReal (3*B) := by
    apply (Finset.sum_le_sum (fun j _ => hD j)).trans_eq
    rw [Fin.sum_univ_three, show 3*B = B+B+B by ring,
      ENNReal.ofReal_add (add_nonneg hB hB) hB, ENNReal.ofReal_add hB hB]
  have hN : eLpNorm N 2 volume ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (3 * gradientEnergy W)) * ENNReal.ofReal (3*B) :=
    (physical_convection_eLpNorm_two_le_holder (p := 6) (q := 3) w D).trans
      (mul_le_mul' (physical_eLpNorm_six_le_enstrophy hw) hsum)
  have hm (j : Fin 3) : AEStronglyMeasurable (F j) volume := by
    have hi : AEStronglyMeasurable (fun z : Space => inner ℝ (w z) (coordinateVector j)) volume :=
      (Lp.aestronglyMeasurable w).inner aestronglyMeasurable_const
    exact hi.smul (Lp.aestronglyMeasurable (D j))
  have hLp : MemLp N 2 volume := by
    refine ⟨?_, lt_of_le_of_lt hN (by finiteness)⟩
    simp only [N, Fin.sum_univ_three]
    exact ((hm 0).add (hm 1)).add (hm 2)
  let n := hLp.toLp N
  have hb : ‖n‖ ≤ (C : ℝ) * Real.sqrt (3 * gradientEnergy W) * (3*B) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hLp.coeFn_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (show 0 ≤ 3*B by positivity)] using ENNReal.toReal_mono (by finiteness) hN
  have he : (∫ z, inner ℝ (N z) (w z)) = inner ℝ n w := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with z hz
    exact congrArg (fun u : Space => inner ℝ u (w z)) hz.symm
  dsimp only
  change |∫ z, inner ℝ (N z) (w z)| ≤ _
  rw [he, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm (𝕜 := ℝ) n w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg w))

private theorem young_relative_transport {ν a b : ℝ} (hν : 0 < ν) :
    2 * a * b ≤ ν * a^2 + b^2 / ν := by
  calc
    2 * a * b ≤ (ν^2 * a^2 + b^2) / ν := (le_div_iff₀ hν).mpr (by
      nlinarith only [sq_nonneg (ν*a-b)])
    _ = _ := by field_simp <;> ring

/-- The integrable energy coefficient for weak–strong comparison on the
restart window. Its only time singularity is the inverse square root. -/
noncomputable def restartComparisonCoefficient {T : ℝ} (ν : ℝ) (v : PhysicalRestartPath T) (s : ℝ) : ℝ :=
  let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  ((3 * Real.sqrt 3 * C * ‖v‖)^2 / ν) * s^(-(1/2) : ℝ)

private theorem half_power_integral (A t : ℝ) :
    IntervalIntegrable (fun s : ℝ => A * s^(-(1/2) : ℝ)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, A * s^(-(1/2) : ℝ)) = 2*A*Real.sqrt t := by
  have hp : IntervalIntegrable (fun s : ℝ => s^(-(1/2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine ⟨hp.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show -(1/2 : ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero, sub_zero]
  ring

set_option maxHeartbeats 1200000 in
theorem restartComparisonCoefficient_integral {ν T t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (v : PhysicalRestartPath T) :
    let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
    let A := (3 * Real.sqrt 3 * C * ‖v‖)^2 / ν
    IntervalIntegrable (restartComparisonCoefficient ν v) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, restartComparisonCoefficient ν v s) = 2*A*Real.sqrt t := half_power_integral _ t

set_option maxHeartbeats 1000000 in
/-- The actual spatial relative convection is absorbed by viscosity up to
an explicitly time-integrable multiple of the physical difference energy. -/
theorem restart_relative_transport_absorption {ν T : ℝ} (hν : 0 < ν) (v : PhysicalRestartPath T)
    (s : Set.Ioc (0 : ℝ) T) {w : SpatialL2} {W : Fin 3 → SpatialL2} (hw : SpatialWeakGradient w W) :
    let s₀ : Set.Icc (0 : ℝ) T := ⟨s.val, s.property.1.le, s.property.2⟩
    let D := fun j : Fin 3 => (v.val.1 s₀).val j.succ
    2 * |∫ z : Space, inner ℝ (∑ j : Fin 3, inner ℝ (w z) (coordinateVector j) • D j z) (w z)| ≤
      ν * gradientEnergy W + restartComparisonCoefficient ν v s.val * velocityEnergy w := by
  let s₀ : Set.Icc (0 : ℝ) T := ⟨s.val, s.property.1.le, s.property.2⟩
  let D := fun j : Fin 3 => (v.val.1 s₀).val j.succ
  let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  let A := 3 * Real.sqrt 3 * C * ‖v‖
  let k := s.val^(-(1/4) : ℝ)
  let z := Real.sqrt (gradientEnergy W)
  have hZ : 0 ≤ gradientEnergy W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := physical_relative_pairing_bound hw D (mul_nonneg (Real.rpow_nonneg s.property.1.le _) (norm_nonneg v))
    (fun j => restart_gradient_eLpNorm_le v s j)
  have he : C * Real.sqrt (3 * gradientEnergy W) * (3 * (k*‖v‖)) * ‖w‖ =
      z * (A*k*‖w‖) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp only [A,z]
    ring
  have hk : k^2 = s.val^(-(1/2) : ℝ) := by
    dsimp [k]
    rw [← Real.rpow_mul_natCast s.property.1.le]
    norm_num
  apply (mul_le_mul_of_nonneg_left (hb.trans_eq he) (by norm_num : (0 : ℝ) ≤ 2)).trans
  calc
    2 * (z * (A*k*‖w‖)) = 2 * z * (A*k*‖w‖) := by ring
    _ ≤ _ := young_relative_transport hν
    _ = _ := by
      change ν * z^2 + (A*k*‖w‖)^2 / ν = ν * gradientEnergy W + (A^2 / ν * s.val^(-(1/2) : ℝ)) * ‖w‖^2
      rw [show z^2 = gradientEnergy W from Real.sq_sqrt hZ, mul_pow, mul_pow, hk]
      ring

/-- Iteration of the comparison inequality. A coefficient proportional to
t^(-1/2) is allowed all the way to the initial trace. -/
private theorem eq_zero_of_half_power_integral_bound
    {T A M : ℝ} (hA : 0 ≤ A) {E : ℝ → ℝ}
    (hn : ∀ t ∈ Set.Ioc 0 T, 0 ≤ E t) (hM : ∀ t ∈ Set.Ioc 0 T, E t ≤ M)
    (hi : IntervalIntegrable (fun s : ℝ => A*s^(-(1/2) : ℝ)*E s) volume 0 T)
    (he : ∀ t ∈ Set.Ioc 0 T, E t ≤ ∫ s in (0 : ℝ)..t, A*s^(-(1/2) : ℝ)*E s) :
    ∀ t ∈ Set.Ioc 0 T, E t = 0 := by
  let c (n : ℕ) := M * (2*A)^n / (n.factorial : ℝ)
  have hiter (n : ℕ) : ∀ t ∈ Set.Ioc 0 T, E t ≤ c n * t^((n : ℝ)/2) := by
    induction n with
    | zero => simpa [c] using hM
    | succ n ih =>
      intro t ht
      let p := -(1/2 : ℝ) + (n : ℝ)/2
      have hp : -1 < p := by dsimp [p]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hpow : IntervalIntegrable (fun s : ℝ => s^p) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' hp
      have h₁ : IntervalIntegrable (fun s : ℝ => A*s^(-(1/2) : ℝ)*E s) volume 0 t := by
        apply hi.mono_set'
        rw [Set.uIoc_of_le ht.1.le, Set.uIoc_of_le (ht.1.le.trans ht.2)]
        exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
      have hle (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
          A*s^(-(1/2) : ℝ)*E s ≤ (A*c n)*s^p := by
        apply (mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.le.trans ht.2⟩)
          (mul_nonneg hA (Real.rpow_nonneg hs.1.le _))).trans_eq
        rw [show s^p = s^(-(1/2) : ℝ) * s^((n : ℝ)/2) from Real.rpow_add hs.1 _ _]
        ring
      apply (he t ht).trans ((intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le h₁
        (hpow.const_mul (A*c n)) hle).trans_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hp),
        Real.zero_rpow (by linarith : p+1 ≠ 0), sub_zero,
        show p+1 = ((n:ℝ)+1)/2 by dsimp [p]; ring]
      simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp
      <;> ring
  intro t ht
  have heq (n : ℕ) : c n * t^((n : ℝ)/2) = M * ((2*A*Real.sqrt t)^n / (n.factorial : ℝ)) := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.1.le,
      show (1 / 2 : ℝ) * n = (n:ℝ)/2 by ring]
    dsimp [c]
    ring
  have hb (n : ℕ) := (hiter n t ht).trans_eq (heq n)
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (2*A*Real.sqrt t)).const_mul M
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) hb) (hn t ht)

/-- A bounded nonnegative relative energy satisfying the integrated comparison
inequality for this restart must vanish at every positive time on the window. -/
theorem eq_zero_of_restart_relative_energy {ν T M : ℝ} (hν : 0 < ν)
    (v : PhysicalRestartPath T) {E : ℝ → ℝ} (hn : ∀ t ∈ Set.Ioc 0 T, 0 ≤ E t)
    (hM : ∀ t ∈ Set.Ioc 0 T, E t ≤ M)
    (hi : IntervalIntegrable (fun s => restartComparisonCoefficient ν v s * E s) volume 0 T)
    (he : ∀ t ∈ Set.Ioc 0 T,
      E t ≤ ∫ s in (0 : ℝ)..t, restartComparisonCoefficient ν v s * E s) :
    ∀ t ∈ Set.Ioc 0 T, E t = 0 :=
  eq_zero_of_half_power_integral_bound (div_nonneg (sq_nonneg _) hν.le) hn hM hi he

/-- Relative transport at positive time. The comparison gradient is taken from
the H¹ state of the same restart path at that time. -/
noncomputable def restartTransportPairing {T : ℝ} (v : PhysicalRestartPath T)
    (w : ℝ → SpatialL2) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Ioc 0 T then
    let s₀ : Set.Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2⟩
    ∫ z : Space, inner ℝ (∑ j : Fin 3, inner ℝ (w s z) (coordinateVector j) •
      (v.val.1 s₀).val j.succ z) (w s z)
  else 0

/-- A signed finite-window relative energy balance suffices for agreement
at every positive time. The difference only needs a weak spatial gradient
almost everywhere in time. -/
theorem eq_zero_of_restart_relative_balance {ν T M : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (v : PhysicalRestartPath T) (w : ℝ → SpatialL2) (W : ℝ → Fin 3 → SpatialL2)
    (hw : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), SpatialWeakGradient (w s) (W s))
    (hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 T)))
    (hb : ∀ s ∈ Set.Ioc 0 T, velocityEnergy (w s) ≤ M)
    (hZ : IntervalIntegrable (fun s => gradientEnergy (W s)) volume 0 T)
    (hmP : AEStronglyMeasurable (restartTransportPairing v w) (volume.restrict (Set.Ioc 0 T)))
    (hbal : ∀ t ∈ Set.Ioc 0 T,
      velocityEnergy (w t) + 2*ν*(∫ s in (0 : ℝ)..t, gradientEnergy (W s)) ≤
        -2 * ∫ s in (0 : ℝ)..t, restartTransportPairing v w s) :
    ∀ t ∈ Set.Ioc 0 T, w t = 0 := by
  let k := restartComparisonCoefficient ν v
  let E := fun s => velocityEnergy (w s)
  let Z := fun s => gradientEnergy (W s)
  let P := restartTransportPairing v w
  have hk (s : ℝ) (hs : 0 ≤ s) : 0 ≤ k s := by
    change 0 ≤ (_^2 / ν) * s^(-(1/2) : ℝ)
    exact mul_nonneg (div_nonneg (sq_nonneg _) hν.le) (Real.rpow_nonneg hs _)
  have hki : IntervalIntegrable k volume 0 T := (restartComparisonCoefficient_integral hν hT.le v).1
  have hke : IntervalIntegrable (fun s => k s * E s) volume 0 T := by
    apply (hki.mul_const M).mono_fun'
    · rw [Set.uIoc_of_le hT.le]
      have hkm := hki.1.aestronglyMeasurable
      exact hkm.mul (hm.norm.pow 2)
    · rw [Set.uIoc_of_le hT.le]
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      filter_upwards with s hs
      have hE : 0 ≤ E s := sq_nonneg ‖w s‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk s hs.1.le) hE)]
      exact mul_le_mul_of_nonneg_left (hb s hs) (hk s hs.1.le)
  have hP : IntervalIntegrable P volume 0 T := by
    apply ((hZ.const_mul ν).add hke).mono_fun'
    · simpa only [Set.uIoc_of_le hT.le] using hmP
    · rw [Set.uIoc_of_le hT.le]
      filter_upwards [hw, ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
        with s hg hs
      have h := restart_relative_transport_absorption hν v ⟨s,hs⟩ hg
      have h₂ : 2 * |P s| ≤ ν*Z s + k s * E s := by
        simpa only [P, restartTransportPairing, dif_pos hs, Z, k, E] using h
      rw [Real.norm_eq_abs]
      change |P s| ≤ ν*Z s + k s * E s
      linarith only [h₂, abs_nonneg (P s)]
  have hrel (t : ℝ) (ht : t ∈ Set.Ioc 0 T) : E t ≤ ∫ s in (0 : ℝ)..t, k s * E s := by
    have sub : Set.uIoc 0 t ⊆ Set.uIoc 0 T := by
      rw [Set.uIoc_of_le ht.1.le, Set.uIoc_of_le hT.le]
      exact fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hZt := hZ.mono_set' sub
    have hPt := hP.mono_set' sub
    have hkt := hke.mono_set' sub
    have hsa : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), -2 * P s ≤ ν*Z s + k s * E s := by
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hw] with s h hs
      have hs' : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h₁ := restart_relative_transport_absorption hν v ⟨s,hs'⟩ (h hs')
      have h₂ : 2 * |P s| ≤ ν*Z s + k s * E s := by
        simpa only [P, restartTransportPairing, dif_pos hs', Z, k, E] using h₁
      linarith only [h₂, neg_le_abs (P s)]
    have hcomp : (∫ s in (0 : ℝ)..t, -2*P s) ≤ ∫ s in (0 : ℝ)..t, ν*Z s + k s * E s := by
      simpa only [intervalIntegral.integral_of_le ht.1.le] using
        integral_mono_ae (hPt.const_mul (-2)).1 ((hZt.const_mul ν).add hkt).1 hsa
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hZt.const_mul ν) hkt,
      intervalIntegral.integral_const_mul] at hcomp
    have hz : 0 ≤ ∫ s in (0 : ℝ)..t, Z s :=
      intervalIntegral.integral_nonneg_of_forall ht.1.le fun s => gradientEnergy_nonneg (W s)
    have h₀ : E t + 2*ν*(∫ s in (0 : ℝ)..t, Z s) ≤ -2 * ∫ s in (0 : ℝ)..t, P s := hbal t ht
    linarith only [h₀, hcomp, mul_nonneg hν.le hz]
  intro t ht
  have hz := eq_zero_of_restart_relative_energy hν v (fun s _ => sq_nonneg ‖w s‖) hb hke hrel t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Extension for writing the time integrals. On the closed restart window
this evaluates the physical H¹ component of the path. -/
noncomputable def restartWindowState {T : ℝ} (v : PhysicalRestartPath T) (s : ℝ) : PhysicalH1Sigma :=
  if hs : s ∈ Set.Icc 0 T then v.val.1 ⟨s, hs⟩ else 0

private theorem restartWindow_coord_continuous {T : ℝ} (v : PhysicalRestartPath T) (j : Fin 4) :
    ContinuousOn (fun s => (restartWindowState v s).val j) (Set.Icc 0 T) := by
  let d : PhysicalH1Sigma →L[ℝ] SpatialL2 := (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) j).comp
    physicalH1SigmaGraph.toSubmodule.subtypeL
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun t : Set.Icc (0 : ℝ) T => (restartWindowState v t.val).val j)
  simp only [restartWindowState, dif_pos (Subtype.prop _)]
  exact d.continuous.comp v.val.1.continuous

set_option maxHeartbeats 1000000 in
private theorem restartWindow_coord_norm {T : ℝ} (v : PhysicalRestartPath T) (j : Fin 4)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) : ‖(restartWindowState v s).val j‖ ≤ ‖v‖ := by
  rw [restartWindowState, dif_pos hs]
  exact (PiLp.norm_apply_le (v.val.1 ⟨s,hs⟩).val j).trans
    ((v.val.1.norm_coe_le_norm ⟨s,hs⟩).trans (norm_fst_le v.val))

/-- The velocity and weak gradients of a Leray–Hopf trajectory form a
strongly measurable H¹ graph field at almost every time on a finite window. -/
private theorem LerayHopf.exists_measurable_h1_graph {ν T : ℝ} (hT : 0 < T)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) :
    ∃ U : ℝ → PhysicalH1Sigma, AEStronglyMeasurable U (volume.restrict (Set.Ioc 0 T)) ∧
      ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), (U s).val 0 = u s := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hr : (volume : Measure ℝ).restrict (Set.Ioo 0 T) = μ := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  let H := fun s => h1Pack (u s) (G s)
  have hm (j : Fin 4) : AEStronglyMeasurable (fun s => H s j) μ := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change AEStronglyMeasurable u μ
      rw [← hr]
      exact hu.velocity_aestronglyMeasurable T hT
    · change AEStronglyMeasurable (fun s => G s k) μ
      rw [← hr]
      exact (hu.gradient_memLp T hT k).aestronglyMeasurable
  have hpack : AEStronglyMeasurable H μ := by
    let E := (↥SpatialL2 × ↥SpatialL2 × ↥SpatialL2 × ↥SpatialL2)
    let pack : E → H1Ambient := fun q => h1Pack q.1 ![q.2.1, q.2.2.1, q.2.2.2]
    have hc : Continuous pack := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => SpatialL2)
      apply e.symm.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
      · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hm' := hc.comp_aestronglyMeasurable ((hm 0).prodMk ((hm 1).prodMk ((hm 2).prodMk (hm 3))))
    apply hm'.congr (Eventually.of_forall fun s => ?_)
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have ha : ∀ᵐ s ∂μ, H s ∈ physicalH1SigmaGraph := by
    have hg := hu.spatial_weak_gradient T hT
    rw [hr] at hg
    filter_upwards [hg, ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))] with s h hs
    exact (physicalH1SigmaOfWeakGradient (u s) (G s) h (hu.solenoidal s hs.1.le)).property
  let U : ℝ → PhysicalH1Sigma := fun s => if h : H s ∈ physicalH1SigmaGraph then ⟨H s, h⟩ else 0
  have he : (fun s => (U s).val) =ᵐ[μ] H := ha.mono (fun s h => by simp only [U, dif_pos h])
  refine ⟨U, Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    (hpack.congr he.symm), he.mono (fun s hs => congrArg (fun q : H1Ambient => q 0) hs)⟩

private noncomputable def restartLpGradient {T : ℝ} (v : PhysicalRestartPath T) (j : Fin 3)
    (s : ℝ) : Lp Space 3 (volume : Measure Space) :=
  if hs : s ∈ Set.Ioc 0 T then s^(-(1/4) : ℝ) • v.val.2 j ⟨s,hs⟩ else 0

private theorem restartLpGradient_continuousOn {T : ℝ} (v : PhysicalRestartPath T) (j : Fin 3) :
    ContinuousOn (restartLpGradient v j) (Set.Ioc 0 T) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun t : Set.Ioc (0 : ℝ) T => restartLpGradient v j t.val)
  simp only [restartLpGradient, dif_pos (Subtype.prop _)]
  exact (continuous_subtype_val.rpow_const (fun t : Set.Ioc (0 : ℝ) T => Or.inl t.property.1.ne')).smul
    (v.val.2 j).continuous

private theorem restartLpGradient_same_field {T : ℝ} (v : PhysicalRestartPath T) (j : Fin 3)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    ⇑(restartLpGradient v j s) =ᵐ[volume] (restartWindowState v s).val j.succ := by
  let t : Set.Ioc (0 : ℝ) T := ⟨s,hs⟩
  let t₀ : Set.Icc (0 : ℝ) T := ⟨s,hs.1.le,hs.2⟩
  let g := (v.val.1 t₀).val j.succ
  let k := s^(1/4 : ℝ)
  rw [restartLpGradient, dif_pos hs, Real.rpow_neg hs.1.le, restartWindowState, dif_pos t₀.property]
  change ⇑(k⁻¹ • v.val.2 j t) =ᵐ[volume] ⇑g
  filter_upwards [Lp.coeFn_smul k⁻¹ (v.val.2 j t), restartPath_compatible v t j, Lp.coeFn_smul k g]
    with z ha hb hc
  exact ha.trans ((congrArg (k⁻¹ • ·) (hb.symm.trans hc)).trans
    (inv_smul_smul₀ (Real.rpow_pos_of_pos hs.1 (1/4 : ℝ)).ne' (g z)))

private theorem restartPairing_eq_inner {T : ℝ} (v : PhysicalRestartPath T) (w : ℝ → SpatialL2)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) (b : PhysicalH1Sigma) (hb : b.val 0 = w s) :
    restartTransportPairing v w s = inner ℝ
      (∑ j : Fin 3, convectionCoordinate j (physicalH1SigmaL6 b) (restartLpGradient v j s)) (w s) := by
  let D := fun j : Fin 3 => (restartWindowState v s).val j.succ
  let F := fun j => convectionCoordinate j (physicalH1SigmaL6 b) (restartLpGradient v j s)
  have he (j : Fin 3) : ⇑(F j) =ᵐ[volume] fun z => inner ℝ (w s z) (coordinateVector j) • D j z := by
    filter_upwards [convectionCoordinate_ae j (physicalH1SigmaL6 b) (restartLpGradient v j s),
      physicalH1SigmaL6_ae b, restartLpGradient_same_field v j hs] with z h₁ h₂ h₃
    rw [hb] at h₂
    exact h₁.trans (congrArg₂ (fun x y : Space => inner ℝ x (coordinateVector j) • y) h₂ h₃)
  rw [MeasureTheory.L2.inner_def, restartTransportPairing, dif_pos hs]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_finsetSum Finset.univ F, ae_all_iff.mpr he] with z hh hz
  have hsum : (∑ j : Fin 3, F j) z = ∑ j : Fin 3, inner ℝ (w s z) (coordinateVector j) • D j z :=
    hh.trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => hz j))
  exact congrArg (fun x : Space => inner ℝ x (w s z))
    (by simpa only [D, restartWindowState, dif_pos (show s ∈ Set.Icc 0 T from ⟨hs.1.le, hs.2⟩)] using hsum.symm)

attribute [local irreducible] physicalH1SigmaL6 convectionCoordinate restartWindowState restartLpGradient

private theorem convection_aestronglyMeasurable {μ : Measure ℝ} (j : Fin 3)
    {f : ℝ → Lp Space 6 (volume : Measure Space)} {g : ℝ → Lp Space 3 (volume : Measure Space)}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun s => convectionCoordinate j (f s) (g s)) μ := by
  apply Continuous.comp_aestronglyMeasurable₂ (g := fun a b => convectionCoordinate j a b) _ hf hg
  exact ((convectionCoordinate j).continuous.comp continuous_fst).clm_apply continuous_snd

set_option maxHeartbeats 1600000 in
private theorem LerayHopf.restartPairing_aestronglyMeasurable
    {ν T : ℝ} (hT : 0 < T) {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) (v : PhysicalRestartPath T) :
    AEStronglyMeasurable (restartTransportPairing v (fun s => u s - (restartWindowState v s).val 0))
      (volume.restrict (Set.Ioc 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let w := fun s => u s - (restartWindowState v s).val 0
  obtain ⟨U, hU, hvel⟩ := hu.exists_measurable_h1_graph hT
  have hc : ContinuousOn (restartWindowState v) (Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun t : Set.Icc (0 : ℝ) T => restartWindowState v t.val)
    simpa only [restartWindowState, dif_pos (Subtype.prop _)] using v.val.1.continuous
  let b := fun s => U s - restartWindowState v s
  have hb : AEStronglyMeasurable b μ := hU.sub ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable_of_isSeparable
    measurableSet_Ioc (.of_separableSpace _))
  have hs : ∀ᵐ s ∂μ, (b s).val 0 = w s := hvel.mono fun s h =>
    congrArg (fun q : SpatialL2 => q - (restartWindowState v s).val 0) h
  let d : PhysicalH1Sigma →L[ℝ] SpatialL2 := (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) 0).comp
    physicalH1SigmaGraph.toSubmodule.subtypeL
  have hw : AEStronglyMeasurable w μ := (d.continuous.comp_aestronglyMeasurable hb).congr hs
  let F (j : Fin 3) (s : ℝ) := convectionCoordinate j (physicalH1SigmaL6 (b s)) (restartLpGradient v j s)
  have hF (j : Fin 3) : AEStronglyMeasurable (F j) μ := by
    have hg : AEStronglyMeasurable (restartLpGradient v j) μ :=
      (restartLpGradient_continuousOn v j).aestronglyMeasurable_of_isSeparable
      measurableSet_Ioc (.of_separableSpace _)
    have hf : AEStronglyMeasurable (fun s => physicalH1SigmaL6 (b s)) μ :=
      physicalH1SigmaL6.continuous.comp_aestronglyMeasurable hb
    exact convection_aestronglyMeasurable (μ := μ) j hf hg
  have hN : AEStronglyMeasurable (fun s => ∑ j : Fin 3, F j s) μ := by
    simp only [Fin.sum_univ_three]
    exact ((hF 0).add (hF 1)).add (hF 2)
  apply (hN.inner (𝕜 := ℝ) hw).congr
  filter_upwards [hs, ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with s h hs'
  exact (restartPairing_eq_inner v w hs' (b s) h).symm

set_option maxHeartbeats 1800000 in
/-- Given Leray–Hopf membership and the common initial trace, a signed
relative balance suffices for agreement on the closed restart window.
Bounded energy, a.e. weak gradients and integrated dissipation of the
difference are obtained directly from the two paths. -/
theorem LerayHopf.eq_restart_on_Icc_of_relative_balance
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) (v : PhysicalRestartPath T)
    (htrace : (v.val.1 ⟨0, le_rfl, hT.le⟩).val 0 = a) :
    let w := fun s => u s - (restartWindowState v s).val 0
    let W := fun s (j : Fin 3) => G s j - (restartWindowState v s).val j.succ
    (∀ t ∈ Set.Ioc 0 T, velocityEnergy (w t) + 2*ν*(∫ s in (0 : ℝ)..t, gradientEnergy (W s)) ≤
      -2 * ∫ s in (0 : ℝ)..t, restartTransportPairing v w s) →
    ∀ t : Set.Icc (0 : ℝ) T, u t.val = (v.val.1 t).val 0 := by
  let w := fun s => u s - (restartWindowState v s).val 0
  let W := fun s (j : Fin 3) => G s j - (restartWindowState v s).val j.succ
  dsimp only
  intro hbal
  have hc (j : Fin 4) := (restartWindow_coord_continuous v j).mono (Set.Ioc_subset_Icc_self (a := 0) (b := T))
  have hr : (volume : Measure ℝ).restrict (Set.Ioo 0 T) = volume.restrict (Set.Ioc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 T)) := by
    have hu' := hu.velocity_aestronglyMeasurable T hT
    rw [hr] at hu'
    exact hu'.sub ((hc 0).aestronglyMeasurable_of_isSeparable measurableSet_Ioc (.of_separableSpace _))
  have hweak : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), SpatialWeakGradient (w s) (W s) := by
    have hu' := hu.spatial_weak_gradient T hT
    rw [hr] at hu'
    filter_upwards [hu', ae_restrict_mem measurableSet_Ioc] with s h hs
    let b := physicalH1SigmaOfWeakGradient (u s) (G s) h (hu.solenoidal s hs.1.le)
    exact physicalH1Sigma_weakGradient (b - restartWindowState v s)
  have hZ : IntervalIntegrable (fun s => gradientEnergy (W s)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have hcomp (j : Fin 3) : IntegrableOn (fun s => ‖W s j‖^2) (Set.Ioc 0 T) volume := by
      have h₁ := hu.gradient_memLp T hT j
      rw [hr] at h₁
      have h₂ : MemLp (fun s => (restartWindowState v s).val j.succ) 2 (volume.restrict (Set.Ioc 0 T)) := by
        apply MemLp.of_bound ((hc j.succ).aestronglyMeasurable_of_isSeparable measurableSet_Ioc
          (.of_separableSpace _)) ‖v‖
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact restartWindow_coord_norm v j.succ ⟨hs.1.le, hs.2⟩
      have hd := h₁.sub h₂
      exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
    simp only [gradientEnergy, Fin.sum_univ_three]
    exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  have hbound (s : ℝ) (hs : s ∈ Set.Ioc 0 T) : velocityEnergy (w s) ≤ (‖a‖+‖v‖)^2 := by
    have hu' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hu.velocity_energy_le_initial hν.le hs.1.le)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add hu' (restartWindow_coord_norm v 0 ⟨hs.1.le, hs.2⟩))) 2
  have hz := eq_zero_of_restart_relative_balance hν hT v w W hweak hm hbound hZ (hu.restartPairing_aestronglyMeasurable hT v) hbal
  intro t
  rcases t with ⟨s, hs⟩
  rcases eq_or_lt_of_le hs.1 with h | hp
  · subst s
    exact hu.initial.trans htrace.symm
  · have h := sub_eq_zero.mp (hz s ⟨hp, hs.2⟩)
    simpa only [restartWindowState, dif_pos hs] using h

private theorem sq_quarter_power_mul (s A : ℝ) (hs : 0 ≤ s) :
    (s^(-(1/4) : ℝ) * A)^2 = A^2 * s^(-(1/2) : ℝ) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hs,
    show (-(1/4) : ℝ) * (2 : ℕ) = -(1/2) by norm_num, mul_comm]

set_option maxHeartbeats 1600000 in
/-- Each weak derivative on a restart window has an actual time-L², space-L³
representative, with a square-integral bound through the initial time. -/
theorem restartGradient_time_L2 {T : ℝ} (hT : 0 ≤ T) (v : PhysicalRestartPath T) (j : Fin 3) :
    ∃ d : ℝ → Lp Space 3 (volume : Measure Space),
      (∀ s ∈ Set.Ioc 0 T, ⇑(d s) =ᵐ[volume] (restartWindowState v s).val j.succ) ∧
      MemLp d 2 (volume.restrict (Set.Ioc 0 T)) ∧
      (∫ s in (0 : ℝ)..T, ‖d s‖^2) ≤ 2 * Real.sqrt T * ‖v‖^2 := by
  let d := restartLpGradient v j
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hm : AEStronglyMeasurable d μ :=
    (restartLpGradient_continuousOn v j).aestronglyMeasurable_of_isSeparable
      measurableSet_Ioc (.of_separableSpace _)
  have hpow := half_power_integral (‖v‖^2) T
  have hle : ∀ᵐ s ∂μ, ‖d s‖^2 ≤ ‖v‖^2 * s^(-(1/2) : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with s hs
    have hc := ((v.val.2 j).norm_coe_le_norm ⟨s,hs⟩).trans
      ((norm_le_pi_norm v.val.2 j).trans (norm_snd_le v.val))
    have hb : ‖d s‖ ≤ s^(-(1/4) : ℝ) * ‖v‖ := by
      change ‖restartLpGradient v j s‖ ≤ _
      simp only [restartLpGradient, dif_pos hs, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hs.1.le _)
    calc
      _ ≤ (s^(-(1/4) : ℝ) * ‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := sq_quarter_power_mul s ‖v‖ hs.1.le
  have hsq : AEStronglyMeasurable (fun s => ‖d s‖^2) μ :=
    (show Continuous (fun r : ℝ => r^2) from continuous_id.pow 2).comp_aestronglyMeasurable hm.norm
  have hi : Integrable (fun s => ‖d s‖^2) μ := hpow.1.1.mono' hsq (hle.mono fun s hs => by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs)
  refine ⟨d, fun _ hs => restartLpGradient_same_field v j hs, (memLp_two_iff_integrable_sq_norm hm).2 hi, ?_⟩
  calc
    _ ≤ ∫ s in (0 : ℝ)..T, ‖v‖^2 * s^(-(1/2) : ℝ) := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      exact integral_mono_ae hi hpow.1.1 hle
    _ = _ := by rw [hpow.2]; ring

/-- Convection work against a spatial test gradient. The columns are spatial
L² representatives, as for both smooth compact tests and the restart path. -/
noncomputable def testGradientWork (u : Velocity) (D : ℝ → Fin 3 → SpatialL2) (s : ℝ) : ℝ :=
  ∫ x : Space, inner ℝ (∑ j : Fin 3, inner ℝ (u s x) (coordinateVector j) • D s j x) (u s x)

/-- A time-L² bound on the spatial L³ gradient error controls the time-L¹
convection work error. The constant is uniform over test gradients on a fixed
Leray–Hopf window, including windows starting at the initial trace. -/
theorem LerayHopf.testGradientWork_L1_bound {ν T : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (hT : 0 < T) :
    let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ → Fin 3 → SpatialL2) (B : Lp ℝ 2 μ),
      AEStronglyMeasurable (testGradientWork u D) μ →
      (∀ᵐ s ∂μ, 0 ≤ B s ∧ ∀ j, eLpNorm (D s j) 3 volume ≤ ENNReal.ofReal (B s)) →
      Integrable (testGradientWork u D) μ ∧ (∫ s, ‖testGradientWork u D s‖ ∂μ) ≤ C * ‖B‖ := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  let N := fun s => Real.sqrt (3 * gradientEnergy (G s))
  let S : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  let K := 3 * S * ‖a‖
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _)) (norm_nonneg _)
  have hZ : Integrable (fun s => gradientEnergy (G s)) μ :=
    integrable_finsetSum Finset.univ (fun j _ => (h.gradient_memLp T hT j).integrable_norm_pow
      (p := 2) (by decide))
  have h3 := hZ.const_mul 3
  have hN : MemLp N 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      h3.aestronglyMeasurable)).2
    simpa only [N, Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (gradientEnergy_nonneg _))]
      using h3
  let n := hN.toLp N
  refine ⟨K * ‖n‖, mul_nonneg hK (norm_nonneg _), ?_⟩
  intro D B hm hD
  have bound : ∀ᵐ s ∂μ, ‖testGradientWork u D s‖ ≤ K * (N s * B s) := by
    filter_upwards [hD, h.spatial_weak_gradient T hT,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := T))]
      with s hs hg ht
    have hu := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.velocity_energy_le_initial hν ht.1.le)
    have hS : 0 ≤ S := NNReal.coe_nonneg _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ S * N s * (3 * B s) * ‖u s‖ := physical_relative_pairing_bound hg (D s) hs.1 hs.2
      _ ≤ S * N s * (3 * B s) * ‖a‖ := mul_le_mul_of_nonneg_left hu
        (mul_nonneg (mul_nonneg hS (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) hs.1))
      _ = _ := by dsimp only [K]; ring
  have hi : Integrable (fun s => N s * B s) μ := hN.integrable_mul (Lp.memLp B)
  have hw := (hi.const_mul K).mono' hm bound
  refine ⟨hw, ?_⟩
  have he : (∫ s, N s * B s ∂μ) = inner ℝ n B := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hN.coeFn_toLp] with s hs
    change N s * B s = inner ℝ (hN.toLp N s) (B s)
    rw [hs, Real.inner_apply]
  calc
    _ ≤ ∫ s, K * (N s * B s) ∂μ := integral_mono_ae hw.norm (hi.const_mul K) bound
    _ = K * inner ℝ n B := by rw [integral_const_mul, he]
    _ ≤ K * (‖n‖ * ‖B‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm n B) hK
    _ = _ := (mul_assoc _ _ _).symm

end MethbokeAddon.QuasiFeffermanA
