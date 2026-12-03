import MeasuremanEuclideanData
import MeasuremanGaussian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Filter FourierTransform MeasureTheory
open scoped SchwartzMap Topology ENNReal ComplexConjugate
namespace Measureman
/-- A real, even transverse Schwartz spectrum supported in the two unit
balls at opposite frequencies. Its value at the positive center is nonzero. -/
theorem exists_transverse_packet_spectrum {d : ℕ} (hd : 1 < d) {K : ℝ} (hK : 2 ≤ K) :
    let V := EuclideanSpace ℝ (Fin d)
    ∃ (c : V) (f : 𝓢(V,V)), ‖c‖ = K ∧ f c ≠ 0 ∧ (∀ x, f (-x) = f x) ∧
      (∀ x, inner ℝ x (f x) = 0) ∧
      Function.support f ⊆ Metric.ball c 1 ∪ Metric.ball (-c) 1 := by
  intro V
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let c : V := K • e i
  have hc : ‖c‖ = K := by
    change ‖K • e i‖ = K
    rw [norm_smul, e.orthonormal.norm_eq_one, mul_one, Real.norm_of_nonneg (by linarith)]
  let b : ContDiffBump c := ⟨1/2, 1, by norm_num, by norm_num⟩
  let odd (x : V) := b x - b (-x)
  let skew (x : V) := x i • e j - x j • e i
  let f (x : V) := odd x • skew x
  have hs : Function.support f ⊆ Metric.ball c 1 ∪ Metric.ball (-c) 1 := by
    intro x hx
    by_contra hn
    have h₁ : 1 ≤ dist x c := le_of_not_gt (fun h => hn (Or.inl h))
    have h₂ : 1 ≤ dist (-x) c := by
      rw [← dist_neg_neg (-x) c, neg_neg]
      exact le_of_not_gt (fun h => hn (Or.inr h))
    exact hx (by simp [f, odd, b.zero_of_le_dist h₁, b.zero_of_le_dist h₂])
  have hcs : HasCompactSupport f := by
    apply HasCompactSupport.intro' ((isCompact_closedBall c 1).union (isCompact_closedBall (-c) 1))
      (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
    intro x hx
    by_contra h
    exact hx ((Set.union_subset_union Metric.ball_subset_closedBall Metric.ball_subset_closedBall) (hs h))
  have hsm : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hp (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x : V => x i) :=
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i : V →L[ℝ] ℝ).contDiff
    exact (b.contDiff.sub (b.contDiff.comp contDiff_id.neg)).smul
      (((hp i).smul contDiff_const).sub ((hp j).smul contDiff_const))
  refine ⟨c, hcs.toSchwartzMap hsm, hc, ?_, ?_, ?_, hs⟩
  · have hb : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hdist : dist (-c) c = 2*K := by
      rw [dist_eq_norm, show -c-c = -((2 : ℝ) • c) by rw [two_smul]; abel, norm_neg, norm_smul, hc]
      norm_num
    have hb' : b (-c) = 0 := b.zero_of_le_dist (by change 1 ≤ _; rw [hdist]; linarith)
    change f c ≠ 0
    intro hz
    have hv := congrArg (fun x : V => x j) hz
    change (odd c • skew c) j = (0 : V) j at hv
    rw [show odd c = 1 by simp only [odd, hb, hb', sub_zero], one_smul] at hv
    simp [skew, c, e, EuclideanSpace.basisFun_apply, Ne.symm hij] at hv
    linarith
  · intro x
    change odd (-x) • skew (-x) = odd x • skew x
    have ho : odd (-x) = -odd x := by unfold odd; rw [neg_neg x, neg_sub]
    have hs : skew (-x) = -skew x := by
      change (-(x i)) • e j - (-(x j)) • e i = -(x i • e j - x j • e i)
      rw [neg_smul, neg_smul]; abel
    rw [ho, hs, neg_smul, smul_neg, neg_neg]
  · intro x
    change inner ℝ x (odd x • (x i • e j - x j • e i)) = 0
    have he (k : Fin d) : inner ℝ x (e k) = x k := EuclideanSpace.inner_basisFun_real (Fin d) x k
    simp only [inner_smul_right, inner_sub_right, he]
    ring


/-- Inverting a real even transverse spectrum produces a real solenoidal
Schwartz datum and recovers the prescribed complexified spectrum exactly. -/
theorem exists_solenoidal_datum_of_even_spectrum {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (he : ∀ x, f (-x) = f x) (ht : ∀ x, inner ℝ x (f x) = 0) :
    ∃ g : solenoidalSchwartz d, 𝓕 (SchwartzMap.postcompCLM (complexifyVelocity d) g.val) =
      SchwartzMap.postcompCLM (complexifyVelocity d) f := by
  let V := EuclideanSpace ℝ (Fin d)
  let E := EuclideanSpace ℂ (Fin d)
  let I := complexifyVelocity d
  let R := realPartVelocity d
  let F : 𝓢(V,E) := SchwartzMap.postcompCLM I f
  let v : 𝓢(V,E) := 𝓕⁻ F
  let g : 𝓢(V,V) := SchwartzMap.postcompCLM R v
  have hInv : (v : V → E) = 𝓕⁻ (F : V → E) := SchwartzMap.fourierInv_coe F
  have hreal (x : V) : velocityConjugation d (v x) = v x := by
    rw [hInv, conjugate_inverse_fourier _ velocityConjugation_smul]
    apply Real.fourierInv_congr_ae _ x
    filter_upwards with y
    change velocityConjugation d (I (f (-y))) = I (f y)
    rw [he]
    ext i
    exact Complex.conj_ofReal _
  have hg : SchwartzMap.postcompCLM I g = v := by
    ext x i
    exact Complex.conj_eq_iff_re.mp (congrArg (fun z : E => z i) (hreal x))
  have hperp (x : V) : inner ℂ (complexFrequency x) (F x) = 0 := by
    rw [inner_complexFrequency_eq_sum]
    change ∑ i, (x i : ℂ) * ((f x i : ℝ) : ℂ) = 0
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    have h := ht x
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using congrArg Complex.ofReal h
  have hdiv (x : V) := divergence_inverse_fourier_eq_zero F.integrable
    (by simpa only [pow_one] using F.integrable_pow_mul volume 1) hperp x
  have hker : g ∈ solenoidalSchwartz d := by
    change schwartzVelocityDivergence d g = 0
    ext x
    rw [schwartzVelocityDivergence_apply]
    have hR := R.hasFDerivAt.comp x v.differentiableAt.hasFDerivAt
    change HasFDerivAt (g : V → V) _ x at hR
    rw [hR.fderiv]
    have hh := hdiv x
    rw [← hInv] at hh
    change ∑ i, ((fderiv ℝ v x (EuclideanSpace.basisFun (Fin d) ℝ i)) i).re = 0
    simpa only [map_sum, map_zero, Complex.reCLM_apply] using congrArg Complex.reCLM hh
  exact ⟨⟨g, hker⟩, by rw [show SchwartzMap.postcompCLM (complexifyVelocity d) g = v from hg]; exact fourier_fourierInv_eq F⟩


/-- Complexification preserves the L² norm of real velocity data. -/
theorem norm_complexified_velocity_toLp {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) :
    ‖(SchwartzMap.postcompCLM (complexifyVelocity d) g).toLp 2 volume‖ = ‖g.toLp 2 volume‖ := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by simp), SchwartzMap.norm_toLp' (by norm_num) (by simp)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [show ‖(SchwartzMap.postcompCLM (complexifyVelocity d) g) x‖ = ‖g x‖ from complexFrequency_coordinates.2.1 (g x)]

theorem exists_unit_two_ball_datum {d : ℕ} (hd : 1 < d) {K : ℝ} (hK : 2 ≤ K) :
    let V := EuclideanSpace ℝ (Fin d)
    ∃ (c : V) (g : solenoidalSchwartz d), ‖c‖ = K ∧ ‖g.val.toLp 2 volume‖ = 1 ∧
      Function.support (𝓕 (SchwartzMap.postcompCLM (complexifyVelocity d) g.val) : 𝓢(V,EuclideanSpace ℂ (Fin d))) ⊆
        Metric.ball c 1 ∪ Metric.ball (-c) 1 := by
  intro V
  obtain ⟨c, f, hc, hne, hEven, hTrans, hSupp⟩ := exists_transverse_packet_spectrum hd hK
  let L := SchwartzMap.toLpCLM ℝ V 2 (volume : Measure V)
  have hn : ‖L f‖ ≠ 0 := by
    intro hz
    have hh : f = 0 := SchwartzMap.injective_toLp 2 volume (by
      change L f = L 0
      rw [norm_eq_zero.mp hz, map_zero])
    exact hne (hh ▸ rfl)
  let F := ‖L f‖⁻¹ • f
  have he (x : V) : F (-x) = F x := by change ‖L f‖⁻¹ • f (-x) = _; rw [hEven]; rfl
  have ht (x : V) : inner ℝ x (F x) = 0 := by change inner ℝ x (‖L f‖⁻¹ • f x) = _; rw [inner_smul_right, hTrans, mul_zero]
  obtain ⟨g, hg⟩ := exists_solenoidal_datum_of_even_spectrum F he ht
  refine ⟨c, g, hc, ?_, ?_⟩
  · rw [← norm_complexified_velocity_toLp, ← SchwartzMap.norm_fourier_toL2_eq, hg, norm_complexified_velocity_toLp]
    change ‖L (‖L f‖⁻¹ • f)‖ = 1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  · rw [hg]
    intro x hx
    apply hSupp
    intro hz
    apply hx
    change (complexifyVelocity d) (‖L f‖⁻¹ • f x) = 0
    rw [hz, smul_zero, map_zero]


/-- On a pair of unit balls away from zero, the inverse mass is bounded
by the L² norm times a volume factor divided by the inner radius. -/
theorem two_ball_inverse_mass_and_critical_norm {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hd : 1 < Module.finrank ℝ V) (f : 𝓢(V,E))
    (c : V) (hc : 2 ≤ ‖c‖) (hs : Function.support f ⊆ Metric.ball c 1 ∪ Metric.ball (-c) 1) (k : ℕ) :
    (∫⁻ x, ‖f x‖ₑ / ‖x‖ₑ).toReal ≤
      Real.sqrt (2 * volume.real (Metric.ball (0 : V) 1)) * ‖f.toLp 2 volume‖ / (‖c‖-1) ∧
    ‖f.toLp 2 volume‖ ≤ Real.sqrt (∫ x, ‖x‖^k * ‖f x‖^2) := by
  let S := Metric.ball c 1 ∪ Metric.ball (-c) 1
  have hm : MeasurableSet S := Metric.isOpen_ball.measurableSet.union Metric.isOpen_ball.measurableSet
  have hrad (x : V) (hx : f x ≠ 0) : ‖c‖-1 ≤ ‖x‖ := by
    have hh (y : V) (h : x ∈ Metric.ball y 1) : ‖y‖-1 ≤ ‖x‖ := by
      have hh := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right, dist_comm y x] at hh
      exact by linarith [Metric.mem_ball.mp h]
    obtain h | h := hs hx
    · exact hh c h
    · simpa only [norm_neg] using hh (-c) h
  have hnorm : ‖f.toLp 2 volume‖ = Real.sqrt (∫ x, ‖f x‖^2) := by
    rw [SchwartzMap.norm_toLp' (by norm_num) (by simp), Real.sqrt_eq_rpow]
    norm_num
  have hsq : Integrable (fun x => ‖f x‖^2) volume := (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 volume)
  constructor
  · let b := S.indicator (fun _ : V => (1 : ℝ))
    have hb : MemLp b 2 volume := memLp_indicator_const _ hm _ (Or.inr (by dsimp [S]; finiteness))
    have hpos (x : V) : 0 ≤ b x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have he (x : V) : b x * ‖f x‖ = ‖f x‖ := by
      by_cases hx : x ∈ S
      · simp [b, hx]
      · simp [b, hx, show f x = 0 from by_contra (fun h => hx (hs h))]
    have hI : ∫ x, b x ^ 2 = volume.real S := by
      rw [show (fun x => b x ^ 2) = b from funext (fun x => by by_cases hx : x ∈ S <;> simp [b, hx])]
      simp [b, integral_indicator hm]
    have hvol : volume.real S ≤ 2 * volume.real (Metric.ball (0 : V) 1) := by
      apply (measureReal_union_le _ _).trans_eq
      simp only [MeasureTheory.Measure.real, Measure.addHaar_ball_center volume c, Measure.addHaar_ball_center volume (-c), two_mul]
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure V)) (f := b) (g := fun x => ‖f x‖)
      (p := 2) (q := 2) (by constructor <;> norm_num) (Eventually.of_forall hpos)
      (Eventually.of_forall fun x => norm_nonneg _) (by simpa using hb) (by simpa using (f.memLp 2 volume).norm)
    have hL : (∫ x, ‖f x‖) ≤ Real.sqrt (2 * volume.real (Metric.ball (0 : V) 1)) * ‖f.toLp 2 volume‖ := by
      rw [hnorm]
      simp only [he, Real.rpow_two, hI, ← Real.sqrt_eq_rpow] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hvol) (Real.sqrt_nonneg _))
    have hi := integrable_norm_div_frequency hd f.integrable (fun x _ => SchwartzMap.norm_le_seminorm ℝ f x)
    have heq : (∫⁻ x, ‖f x‖ₑ / ‖x‖ₑ).toReal = ∫ x, ‖f x‖ / ‖x‖ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => div_nonneg (norm_nonneg _) (norm_nonneg _)) hi.1]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [(volume : Measure V).ae_ne 0] with x hx
      rw [ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hx)]
      simp
    rw [heq]
    calc
      _ ≤ ∫ x, ‖f x‖ / (‖c‖-1) := by
        apply integral_mono hi (f.integrable.norm.div_const _)
        intro x
        by_cases hx : f x = 0
        · simp [hx]
        · exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (hrad x hx)
      _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hL (by linarith)
  · rw [hnorm]
    apply Real.sqrt_le_sqrt
    have hw : Integrable (fun x => ‖x‖^k * ‖f x‖^2) volume := by
      let M := SchwartzMap.seminorm ℝ 0 0 f
      apply ((f.integrable_pow_mul volume k).mul_const M).mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k * ‖f x‖^2), pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f x) (by positivity)
    apply integral_mono hsq hw
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    · apply le_mul_of_one_le_left (sq_nonneg _)
      exact one_le_pow₀ (by linarith [hrad x hx])


/-- For any finite amplitude cap the signed packet segment lies inside
the regular, large-data event on the real solenoidal Schwartz space. -/
theorem exists_euclidean_packet_family {d : ℕ} (hd : 1 < d) :
    ∃ g : ℕ → solenoidalSchwartz d, (∀ k, ‖(g k).val.toLp 2 volume‖ = 1) ∧
      ∀ ν > 0, ∀ R > 1, ∀ B ≥ 2*R, ∃ k : ℕ, ∀ t : ℝ, 2*R ≤ |t| → |t| ≤ B →
        t • g k ∈ euclideanSmallMassLargeData d ν R := by
  choose centers packets hcenter hunit hsupp using fun k : ℕ => exists_unit_two_ball_datum hd
    (le_max_left 2 (k : ℝ))
  refine ⟨packets, hunit, fun ν hν R hR B _hB => ?_⟩
  let V := EuclideanSpace ℝ (Fin d)
  let E := EuclideanSpace ℂ (Fin d)
  let C := Real.sqrt (2 * volume.real (Metric.ball (0 : V) 1))
  let σ := ‖2 * (Real.pi : ℂ) * Complex.I‖
  let a := ν*(2*Real.pi)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hσ : 0 ≤ σ := norm_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (1+σ*C*B/a))
  have hk : 2 ≤ (K : ℝ) := ((le_max_left _ _).trans_lt hK).le
  have hcap : σ * (C * B / ((K:ℝ)-1)) < a := by
    have hh := (le_max_right _ _).trans_lt hK
    have h := (div_lt_iff₀ ha).mp (by linarith : σ*C*B/a < (K:ℝ)-1)
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < (K:ℝ)-1)]
    nlinarith only [h]
  let c := centers K
  let g := packets K
  have hc : ‖c‖ = (K:ℝ) := (hcenter K).trans (max_eq_right hk)
  have hg := hunit K
  have hs := hsupp K
  refine ⟨K, fun t hlow hhigh => ?_⟩
  let I := SchwartzMap.postcompCLM (E := V) (complexifyVelocity d)
  let F : 𝓢(V,E) := 𝓕 (I (t • g).val)
  have heF : F = t • 𝓕 (I g.val) := by
    change SchwartzMap.fourierTransformCLM ℝ (I (t • g.val)) = _
    rw [map_smul, map_smul]
    rfl
  have hsF : Function.support F ⊆ Metric.ball c 1 ∪ Metric.ball (-c) 1 := by
    intro x hx
    apply hs
    intro h
    apply hx
    rw [heF]
    change t • (𝓕 (I g.val)) x = 0
    change (𝓕 (I g.val) : 𝓢(V,E)) x = 0 at h
    rw [h, smul_zero]
  let L := SchwartzMap.toLpCLM ℝ V 2 (volume : Measure V)
  have hL : ‖(t • g).val.toLp 2 volume‖ = |t| := by
    change ‖L (t • g.val)‖ = |t|
    rw [map_smul, norm_smul, show ‖L g.val‖ = 1 from hg, mul_one, Real.norm_eq_abs]
  have hF : ‖F.toLp 2 volume‖ = |t| :=
    (SchwartzMap.norm_fourier_toL2_eq (I (t • g).val)).trans ((norm_complexified_velocity_toLp _).trans hL)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hdim : 1 < Module.finrank ℝ V := by simpa [V] using hd
  obtain ⟨hm, hcrit⟩ := two_ball_inverse_mass_and_critical_norm hdim F c (hc ▸ hk) hsF (d-2)
  rw [hc, hF] at hm
  rw [hF] at hcrit
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm hσ) ?_, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hcap
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhigh hC) (by linarith)) hσ
  · rw [hL]
    nlinarith [mul_nonneg (by linarith : 0 ≤ |t|-1) (abs_nonneg t)]
  · linarith

/-- A common zero neighborhood controls the finite block and the untouched tail
uniformly on the signed segment of the selected packet. -/
theorem exists_robust_euclidean_packet_family {d : ℕ} (hd : 1 < d) :
    ∃ g : ℕ → solenoidalSchwartz d, (∀ k, ‖(g k).val.toLp 2 volume‖ = 1) ∧
      ∀ ν > 0, ∀ R > 1, ∀ B ≥ 2*R, ∃ (k : ℕ) (W : Set (solenoidalSchwartz d)),
        IsOpen W ∧ 0 ∈ W ∧ ∀ t : ℝ, 2*R ≤ |t| → |t| ≤ B →
          ∀ y ∈ W, ∀ z ∈ W, t • g k + (y + z) ∈ interior (euclideanRegularLargeData d ν R) := by
  obtain ⟨g, hunit, hfamily⟩ := exists_euclidean_packet_family hd
  refine ⟨g, hunit, fun ν hν R hR B hB => ?_⟩
  obtain ⟨k, hk⟩ := hfamily ν hν R hR B hB
  let trajectory : ℝ → solenoidalSchwartz d := fun t => t • g k
  have hc : Continuous trajectory := continuous_id.smul continuous_const
  have hseg := isCompact_signedAmplitude hc (2*R) B
  have hin : trajectory '' (Set.Icc (-B) (-(2*R)) ∪ Set.Icc (2*R) B) ⊆
      euclideanSmallMassLargeData d ν R := by
    rintro _ ⟨t, ht | ht, rfl⟩
    · obtain ⟨ht₁, ht₂⟩ := ht
      apply hk <;> rw [abs_of_nonpos (by linarith : t ≤ 0)] <;> linarith
    · obtain ⟨ht₁, ht₂⟩ := ht
      apply hk <;> rw [abs_of_nonneg (by linarith : 0 ≤ t)] <;> assumption
  obtain ⟨W, hopen, hzero, hW⟩ := exists_compactSegmentPerturbation hseg
    (isOpen_euclideanSmallMassLargeData hd ν R) hin
  refine ⟨k, W, hopen, hzero, fun t hlo hhi y hy z hz => ?_⟩
  apply smallMassLargeData_subset_interior_regularLargeData hd hν R
  apply hW (trajectory t) _ y hy z hz
  refine ⟨t, ?_, rfl⟩
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht] at hlo hhi
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg ht] at hlo hhi
    exact Or.inr ⟨hlo, hhi⟩

#print axioms exists_euclidean_packet_family
#print axioms exists_robust_euclidean_packet_family

end Measureman
