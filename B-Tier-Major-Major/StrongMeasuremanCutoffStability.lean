import StrongMeasuremanObservedAction
import MethbokeAddon.EhrenfestObstruction.CanonicalErrorInequality

/-! Comparing two actual cutoff ODEs from the same datum. -/
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Interval ContDiff
namespace StrongMeasureman
noncomputable section

/-- Missing vector-field components when embedding the coarse state in radius L. -/
def cutoffDefect (ν : ℝ) (N L : ℕ) (b : FourierCoeff) : FourierCoeff :=
  fun k i => if k ∈ cutoffModes L \ cutoffModes N then galerkinRhs ν L b k i else 0

private theorem coarse_support_finer {N L : ℕ} (h : N ≤ L) {ν : ℝ} {a : Field}
    (g : GalerkinSolution ν a N) {t : ℝ} (ht : 0 ≤ t) (k : Frequency)
    (hk : k ∉ cutoffModes L) : ∀ i, g.coeff t k i = 0 := by
  apply g.mode_support t ht k
  intro hkN
  obtain ⟨_,hk0,hk2⟩ := (mem_cutoffModes_iff N k).mp hkN
  exact hk (mem_cutoffModes_of_freqSq_le hk0 (hk2.trans
    (pow_le_pow_left₀ (Int.natCast_nonneg N) (by exact_mod_cast h) 2)))

private theorem pairing_young (δ : ℝ) (hδ : 0 < δ) (L : ℕ) (w r : FourierCoeff) :
    dissipationRatePairing L w r ≤ δ * coefficientLaplacianSquare L w +
      coefficientEnergy L r / δ := by
  simp only [dissipationRatePairing, coefficientLaplacianSquare, coefficientEnergy,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro i _
  let q := (2 * Real.pi)^2 * (galerkinFreqSq k : ℝ)
  let z := w k i
  let v := r k i
  change q * (2 * (star z * v).re) ≤ δ * (q^2 * Complex.normSq z) + Complex.normSq v / δ
  apply (mul_le_mul_iff_right₀ hδ).mp
  rw [mul_add,mul_comm δ (Complex.normSq v / δ),div_mul_cancel₀ _ hδ.ne']
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  nlinarith [sq_nonneg (δ*q*z.re-v.re),sq_nonneg (δ*q*z.im-v.im)]

/-- The derivative of the fine-minus-coarse enstrophy, retaining the coarse
C¹ norm and the literal defect energy with explicit coefficients. -/
theorem cutoff_error_differential :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ {N L : ℕ}, N ≤ L →
      ∀ {a : Field} (g : GalerkinSolution ν a N) (u : GalerkinSolution ν a L)
      {t P : ℝ}, 0 ≤ t → 0 ≤ P →
      let v := finiteSynthesis L (g.coeff t)
      (∀ x ∈ unitCube, ‖v x‖ ≤ P) → (∀ x ∈ unitCube, ‖fderiv ℝ v x‖ ≤ P) →
      let y := fun s => coefficientDissipation L (u.coeff s - g.coeff s)
      ∃ d : ℝ, HasDerivWithinAt y d (Ici 0) t ∧ d ≤ C/ν^3 * (y t)^3 +
        (24*P^2/ν) * y t + (2/ν) * coefficientEnergy L (cutoffDefect ν N L (g.coeff t)) := by
  obtain ⟨C,hC,hforced⟩ := FORCED_COEFFICIENT_ENSTROPHY_INEQUALITY
  refine ⟨C,hC,?_⟩
  intro ν hν N L hNL a g u t P ht hP v hvP hdvP y
  let w := fun s => u.coeff s - g.coeff s
  let b := g.coeff t
  let r := cutoffDefect ν N L b
  let F := finiteReferenceErrorForcing L v b (w t)
  let f := cutoffCoeff L (fun k => coefficientLeray k (datumFourierCoeff F k))
  have hbs := coarse_support_finer hNL g ht
  have hws (k : Frequency) (hk : k ∉ cutoffModes L) (i : Fin 3) : w t k i = 0 := by
    simp [w,u.mode_support t ht k hk i,hbs k hk i]
  have hwreal := spectralReality_sub (u.real_symmetry t ht) (g.real_symmetry t ht)
  have hwsol := spectralSolenoidal_sub (u.solenoidal t ht) (g.solenoidal t ht)
  have hv : ContDiff ℝ ∞ v := finiteSynthesis_contDiff L b
  have hF : F = physicalErrorForcing v (finiteSynthesis L (w t)) 0 := by
    unfold F finiteReferenceErrorForcing
    change physicalErrorForcing v _ (physicalReferenceResidual v v (v-v)) = _
    rw [physicalReferenceResidual_eq_convection_sub v v hv hv,sub_self]
  have hFc : Continuous F := hF ▸ physicalErrorForcing_continuous v _ 0 hv
    (finiteSynthesis_contDiff L (w t)) continuous_zero
  have heq (k : Frequency) (hk : k ∈ cutoffModes L) (i : Fin 3) :
      HasDerivWithinAt (fun s => w s k i) (galerkinRhs ν L (w t) k i + (f+r) k i) (Ici 0) t := by
    have hu := u.equation t ht k hk i
    have hg := coarse_path_finer_equation hNL g ht k i hk
    have hid := finite_error_rhs_identity ν L v (u.coeff t) b (w t) hv
      (sub_add_cancel _ _).symm (u.mode_support t ht) (u.real_symmetry t ht)
      hws hwreal k hk i
    rw [datumFourierCoeff_convection_finiteSynthesis L b hbs (g.real_symmetry t ht)] at hid
    change galerkinRhs ν L (u.coeff t) k i - galerkinRhs ν L b k i =
      galerkinRhs ν L (w t) k i + f k i at hid
    have he := hu.sub hg
    change HasDerivWithinAt (fun s => w s k i) (galerkinRhs ν L (u.coeff t) k i -
      (galerkinRhs ν L b k i - r k i)) (Ici 0) t at he
    rw [show galerkinRhs ν L (u.coeff t) k i - (galerkinRhs ν L b k i - r k i) =
      galerkinRhs ν L (w t) k i + (f+r) k i by
        simp only [Pi.add_apply, ← add_assoc, ← hid]; abel] at he
    exact he
  obtain ⟨d,hd,hineq⟩ := hforced ν hν L w (f+r) (Ici 0) t hws hwreal hwsol heq
  refine ⟨d,hd,?_⟩
  rw [dissipationRatePairing_add_right] at hineq
  have hm := dissipationRatePairing_projected_forcing_le (ν/2) (by positivity) L
    (w t) hwreal hwsol F hFc
  have hr := pairing_young (ν/2) (by positivity) L (w t) r
  have hforce := finite_physicalErrorForcing_l2_le P hP L (w t) hwreal v 0 hv
    continuous_zero hvP hdvP
  rw [← hF] at hforce
  simp at hforce
  change d ≤ _ + _ * coefficientDissipation L (w t) + _ * coefficientEnergy L r
  change dissipationRatePairing L (w t) f ≤ _ at hm
  have hmul := div_le_div_of_nonneg_right hforce (show 0 ≤ ν/2 by positivity)
  change d ≤ C/ν^3 * (coefficientDissipation L (w t))^3 + _ + _
  have hdiv (x : ℝ) : x / (ν / 2) = 2/ν*x := by field_simp
  simp only [hdiv] at hm hr hmul
  simp only [div_eq_mul_inv] at hineq hm hr hmul ⊢
  linarith only [hineq,hm,hr,hmul]

private theorem initial_error_tail {ν : ℝ} {a : SmoothDatum} {N L : ℕ}
    (g : GalerkinSolution ν a.val N) (u : GalerkinSolution ν a.val L) :
    ((2*Real.pi)^2 * (N : ℝ)^2) * coefficientDissipation L (u.coeff 0 - g.coeff 0) ≤
      ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖^2 := by
  refine le_trans ?_ (u.highOrderEnergy_initial_le a.property 2)
  simp only [coefficientDissipation,highOrderEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hkL
  apply Finset.sum_le_sum
  intro i _
  by_cases hkN : k ∈ cutoffModes N
  · simp [Pi.sub_apply,g.initial,u.initial,hkN,hkL]
    exact mul_nonneg (pow_nonneg (torusSobolevWeight_pos k).le _) (Complex.normSq_nonneg _)
  · rw [Pi.sub_apply,Pi.sub_apply,g.initial,if_neg hkN,sub_zero,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    have hsq : (N : ℤ)^2 ≤ galerkinFreqSq k := le_of_lt (lt_of_not_ge
      (fun h => hkN (mem_cutoffModes_of_freqSq_le ((mem_cutoffModes_iff L k).mp hkL).2.1 h)))
    have hr : (N : ℝ)^2 ≤ (galerkinFreqSq k : ℝ) := by exact_mod_cast hsq
    let q := (2*Real.pi)^2 * (galerkinFreqSq k : ℝ)
    have hq : 0 ≤ q := (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans hr))
    rw [pow_mul,torusSobolevWeight_sq]
    change _ * q ≤ (1+q)^2
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (sq_nonneg (2*Real.pi))) hq
    change _ ≤ q*q at hm
    nlinarith only [hm,hq]

private theorem cutoffDefect_energy (ν : ℝ) (N L : ℕ) (b : FourierCoeff) :
    coefficientEnergy L (cutoffDefect ν N L b) =
      ∑ k ∈ cutoffModes L \ cutoffModes N, ∑ i : Fin 3,
        Complex.normSq (galerkinRhs ν L b k i) := by
  classical
  unfold coefficientEnergy
  calc
    _ = ∑ k ∈ cutoffModes L \ cutoffModes N, ∑ i : Fin 3,
        Complex.normSq (cutoffDefect ν N L b k i) := by
      apply (Finset.sum_subset Finset.sdiff_subset _).symm
      intro k _ hk
      simp [cutoffDefect,hk]
    _ = _ := Finset.sum_congr rfl (fun k hk => by simp [cutoffDefect,hk])

private theorem projected_C1 {ν : ℝ} {a : Field} {N : ℕ} (g : GalerkinSolution ν a N)
    (L : ℕ) {t V : ℝ} (ht : 0 ≤ t) (hV : highOrderEnergy 3 N (g.coeff t) ≤ V) (x : Vec) :
    let P := 6 * Real.sqrt latticeSobolevConstant * Real.sqrt V
    ‖finiteSynthesis L (g.coeff t) x‖ ≤ P ∧ ‖fderiv ℝ (finiteSynthesis L (g.coeff t)) x‖ ≤ P := by
  have hc := finiteSynthesis_C1_components_le_H3_norm L (g.sobolevState 3 t) x
  rw [g.sobolevState_coeff _ ht] at hc
  have hn : ‖g.sobolevState 3 t‖ ≤ Real.sqrt V := by
    rw [← Real.sqrt_sq (norm_nonneg (g.sobolevState 3 t))]
    exact Real.sqrt_le_sqrt ((highOrderEnergy_eq_sobolev_norm_sq 3 N (g.coeff t)) ▸ hV)
  let A := Real.sqrt latticeSobolevConstant
  have hb : 0 ≤ A * ‖g.sobolevState 3 t‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg latticeSobolevConstant)
  have hv := vec_norm_le_two_mul_of_component_abs_le _ _ hb hc.1
  have hd := fderiv_norm_le_six_mul_of_component_abs_le _ _ _ hb hc.2
  dsimp only [A] at hv hd hb
  constructor <;> linarith

private theorem error_barrier {y : ℝ → ℝ} {T A e : ℝ} (hA : 0 ≤ A) (he : 0 < e)
    (hi : y 0 ≤ e) (hsmall : 2*e*Real.exp ((A+1)*T) ≤ 1) (hy : ContinuousOn y (Icc 0 T))
    (hrate : ∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt y d (Ici 0) t ∧
      (0 ≤ y t → y t ≤ 1 → d ≤ A*y t + e)) : ∀ t ∈ Icc 0 T, y t ≤ 1 := by
  let B := fun t => 2*e*Real.exp ((A+1)*t)
  have hlo (t : ℝ) (ht : 0 ≤ t) : 2*e ≤ B t := by
    have hex := Real.exp_le_exp.mpr (mul_nonneg (show 0 ≤ A+1 by linarith) ht)
    simpa [B] using mul_le_mul_of_nonneg_left hex (show 0 ≤ 2*e by positivity)
  have hup (t : ℝ) (ht : t ≤ T) : B t ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ A+1)))
    (by positivity : 0 ≤ 2*e)).trans hsmall
  intro t ht
  apply le_trans _ (hup t ht.2)
  apply image_le_of_deriv_right_lt_deriv_boundary (f' := fun s => derivWithin y (Ici 0) s)
    (B := B) (B' := fun r => (A+1)*B r) hy _ _ _ _ ht
  · intro r hr
    obtain ⟨d,hd,_⟩ := hrate r hr
    rw [hd.derivWithin (uniqueDiffOn_Ici _ r hr.1)]
    exact hd.mono (fun s hs => hr.1.trans hs)
  · simpa [B] using (show y 0 ≤ 2*e by linarith)
  · intro r
    dsimp [B]
    convert (((hasDerivAt_id r).const_mul (A+1)).exp.const_mul (2*e)) using 1 <;> try rfl
    change (A+1) * (2*e*Real.exp ((A+1)*r)) = 2*e*(Real.exp ((A+1)*r)*((A+1)*1))
    ring
  · intro r hr heq
    obtain ⟨d,hd,h⟩ := hrate r hr
    rw [hd.derivWithin (uniqueDiffOn_Ici _ r hr.1)]
    have hl := hlo r hr.1
    rw [heq] at h
    linarith [h (by linarith) (hup r hr.2.le)]

/-- A unit enstrophy error on the observation slab gives an explicit fine
action bound. Both actions are evaluated from the actual trajectories. -/
theorem action_le_of_unit_cutoff_error (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {n l : ℕ} (hnl : n ≤ l) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hp : action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M)
    (herr : ∀ t ∈ Icc (0 : ℝ) T, coefficientDissipation (l+1)
      ((canonicalFamily ν hν a l).coeff t - (canonicalFamily ν hν a n).coeff t) ≤ 1) :
    action (torusDensity ν hν a) T l ≤ ENNReal.ofReal (8*T/ν^3 + 8*M) := by
  let g := canonicalFamily ν hν a n
  let u := canonicalFamily ν hν a l
  let f := fun t => canonicalD ν hν a l t ^ 2 / ν ^ 3
  have hc : ContinuousOn f (Icc 0 T) :=
    (((canonicalD_continuousOn ν hν a l).pow 2).div_const _).mono (fun _ ht => ht.1)
  have heq : action (torusDensity ν hν a) T l = ENNReal.ofReal (∫ t in (0 : ℝ)..T, f t) := by
    unfold action torusDensity
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_compact isCompact_Icc)
      (ae_of_all _ (fun t => div_nonneg (sq_nonneg _) (by positivity)))).symm
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [f]
  rw [intervalIntegral.integral_div]
  have hci (j : ℕ) : IntervalIntegrable (fun t => canonicalD ν hν a j t ^ 2) volume 0 T :=
    (((canonicalD_continuousOn ν hν a j).pow 2).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
  have hi := intervalIntegral.integral_mono_on hT (hci l)
    (intervalIntegrable_const (c := (8 : ℝ)) |>.add ((hci n).const_mul 8)) (by
      intro t ht
      have hh := coefficientDissipation_le_error_plus_reference (l+1) (u.coeff t) (g.coeff t)
      have hd : coefficientDissipation (l+1) (g.coeff t) = coefficientDissipation (n+1) (g.coeff t) := by
        unfold coefficientDissipation
        have hsub : cutoffModes (n+1) ⊆ cutoffModes (l+1) := by
          intro k hk
          obtain ⟨_,hk0,hk2⟩ := (mem_cutoffModes_iff _ _).mp hk
          have hNL : ((n+1 : ℕ) : ℤ) ≤ ((l+1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_le_succ hnl
          exact mem_cutoffModes_of_freqSq_le hk0 (hk2.trans
            (pow_le_pow_left₀ (Int.natCast_nonneg _) hNL 2))
        apply (Finset.sum_subset hsub _).symm
        intro k _ hk
        simp [g.mode_support t ht.1 k hk]
      rw [hd] at hh
      have he := herr t ht
      change canonicalD ν hν a l t ≤ 2 * coefficientDissipation (l+1) (u.coeff t - g.coeff t)
        + 2 * canonicalD ν hν a n t at hh
      have hle : canonicalD ν hν a l t ≤ 2 + 2*canonicalD ν hν a n t := by linarith
      change _ ≤ 8 + 8 * canonicalD ν hν a n t ^ 2
      nlinarith only [pow_le_pow_left₀ (canonicalD_nonneg ν hν a l t) hle 2,
        sq_nonneg (canonicalD ν hν a n t - 1)])
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hci n).const_mul 8),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  have hb := observed_square_integral_le ν hν a n hT hM hp
  apply (div_le_iff₀ (pow_pos hν 3)).mpr
  rw [add_mul,div_mul_cancel₀ _ (pow_pos hν 3).ne']
  linarith only [hi,hb]

/-- A uniform resolution test computed from a single passing action. The cap F
bounds the datum's order-two energy, the retained order-three energy and the
initial enstrophy. The order-three term controls the reference C¹ norm. -/
theorem observed_action_all_finer :
    ∃ B C₂ K₂ C₃ K₃ Cₑ : ℝ, 0 < B ∧ 0 < C₂ ∧ 0 < K₂ ∧ 0 < C₃ ∧ 0 < K₃ ∧ 0 < Cₑ ∧
    ∀ (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) {T M F : ℝ},
      0 ≤ T → 0 ≤ M → 0 ≤ F →
      let g := canonicalFamily ν hν a n
      ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖^2 ≤ F →
      highOrderEnergy 3 (n+1) (g.coeff 0) ≤ F → canonicalD ν hν a n 0 ≤ F →
      action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M →
      let V := fun C K : ℝ => F * Real.exp (2*ν*T + K/ν*(4*F*Real.exp (C*M)/ν))
      let P := 6 * Real.sqrt latticeSobolevConstant * Real.sqrt (V C₃ K₃)
      let A := Cₑ/ν^3 + 24*P^2/ν
      let e := (1 + F + (2/ν)*B*(V C₂ K₂)^2) / cutoffEigenvalue n
      2*e*Real.exp ((A+1)*T) ≤ 1 →
      ∀ l : ℕ, n ≤ l → (∀ t ∈ Icc (0 : ℝ) T,
        coefficientDissipation (l+1)
          ((canonicalFamily ν hν a l).coeff t - g.coeff t) ≤ 1) ∧
        (∀ S : ℝ, S ≤ T → action (torusDensity ν hν a) S l ≤ ENNReal.ofReal (8*T/ν^3 + 8*M)) := by
  obtain ⟨B,hB,hr⟩ := finer_rhs_annulus_bound
  obtain ⟨C₂,K₂,hC₂,hK₂,h₂⟩ := observed_action_high_order 2
  obtain ⟨C₃,K₃,hC₃,hK₃,h₃⟩ := observed_action_high_order 3
  obtain ⟨Cₑ,hCₑ,hdiff⟩ := cutoff_error_differential
  refine ⟨B,C₂,K₂,C₃,K₃,Cₑ,hB,hC₂,hK₂,hC₃,hK₃,hCₑ,?_⟩
  intro ν hν a n T M F hT hM hF g hF₂ hF₃ hD hp V P A e hsmall l hl
  let u := canonicalFamily ν hν a l
  let y := fun t => coefficientDissipation (l+1) (u.coeff t - g.coeff t)
  have hNL : n+1 ≤ l+1 := Nat.succ_le_succ hl
  have hEig : 0 < cutoffEigenvalue n := by unfold cutoffEigenvalue; positivity
  have hV {m : ℕ} {C K : ℝ} (hK : 0 ≤ K) (h0 : highOrderEnergy m (n+1) (g.coeff 0) ≤ F)
      (t : ℝ) (ht : t ∈ Icc 0 T)
      (h : highOrderEnergy m (n+1) (g.coeff t) +
        ν*(∫ s in (0 : ℝ)..t, highOrderEnergy (m+1) (n+1) (g.coeff s)) ≤
        highOrderEnergy m (n+1) (g.coeff 0) * Real.exp
          (2*ν*T+K/ν*(4*canonicalD ν hν a n 0*Real.exp (C*M)/ν))) :
      highOrderEnergy m (n+1) (g.coeff t) ≤ V C K := by
    apply (le_add_of_nonneg_right (mul_nonneg hν.le
      (intervalIntegral.integral_nonneg_of_forall ht.1 (fun s => highOrderEnergy_nonneg _ _ _)))).trans
      (h.trans _)
    apply mul_le_mul h0 _ (Real.exp_pos _).le hF
    apply Real.exp_le_exp.mpr
    gcongr
  have hν₂ : 0 ≤ 2/ν := by positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hi : y 0 ≤ e := by
    apply (le_div_iff₀ hEig).mpr
    have h := (initial_error_tail g u).trans hF₂
    change cutoffEigenvalue n * y 0 ≤ F at h
    nlinarith [mul_nonneg (mul_nonneg hν₂ hB.le) (sq_nonneg (V C₂ K₂))]
  suffices hh : ∀ t ∈ Icc (0 : ℝ) T, y t ≤ 1 from
    ⟨hh,fun _ hS => (lintegral_mono_set (Icc_subset_Icc_right hS)).trans
      (action_le_of_unit_cutoff_error ν hν a hl hT hM hp hh)⟩
  apply error_barrier hA he hi hsmall
  · unfold y coefficientDissipation
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn
      (((u.coefficient_continuous k i).sub (g.coefficient_continuous k i)).mono (fun t ht => ht.1)))
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1,ht.2.le⟩
    have hv₂ := hV hK₂.le ((g.highOrderEnergy_initial_le a.property 2).trans hF₂)
      t ht' (h₂ ν hν a n hT hM hp t ht')
    have hv₃ := hV hK₃.le hF₃ t ht' (h₃ ν hν a n hT hM hp t ht')
    have hnorm := projected_C1 g (l+1) ht.1 hv₃
    have hP : 0 ≤ P := by dsimp [P]; positivity
    obtain ⟨d,hd,hd'⟩ := hdiff hν hNL g u ht.1 hP
      (fun x _ => (hnorm x).1) (fun x _ => (hnorm x).2)
    refine ⟨d,hd,?_⟩
    intro hy hy1
    have hres := hr hNL ν (g.coeff t) (g.solenoidal t ht.1) (g.mode_support t ht.1)
    rw [← cutoffDefect_energy] at hres
    have hres' := hres.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (highOrderEnergy_nonneg _ _ _) hv₂ 2) hB.le)
    have hcost : (2/ν)*coefficientEnergy (l+1) (cutoffDefect ν (n+1) (l+1) (g.coeff t)) ≤ e := by
      apply (le_div_iff₀ hEig).mpr
      change cutoffEigenvalue n * _ ≤ _ at hres'
      nlinarith only [mul_le_mul_of_nonneg_left hres' hν₂,hF]
    change d ≤ Cₑ/ν^3*(y t)^3 + 24*P^2/ν*y t + _ at hd'
    dsimp only [A]
    nlinarith only [hd',hcost,mul_le_mul_of_nonneg_left (cubic_le_self_of_mem_unit_interval hy hy1)
      (show 0 ≤ Cₑ/ν^3 by positivity)]

end
end StrongMeasureman
