import PlanarExpandingSquares

namespace D1Transfer.PlanarCompactness
open ModifiedNSE PlanarSquares MeasureTheory Filter Set Metric
open scoped ContDiff Topology NNReal ENNReal

private abbrev X := Euclidean.Space 2
private abbrev Field := Euclidean.Field 2
private noncomputable abbrev vol := (volume : Measure X)

private theorem on_ball {Y : Type} [NormedAddCommGroup Y] {g : X → Y} (hg : Continuous g) (z : X) (r : ℝ) :
    IntegrableOn g (ball z r) vol := (hg.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

private theorem sq_pair (a b : X) : ‖a-b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith only [H,sq_nonneg (‖a‖-‖b‖)]

private theorem volume_double (r : ℝ) :
    vol.real (ball (0:X) (2*r)) = 4*vol.real (ball (0:X) r) := by
  rw [Measure.real,Measure.real,Measure.addHaar_ball_mul vol _ (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [ENNReal.toReal_mul]

private theorem vol_center (z : X) {r : ℝ} (hr : 0 < r) :
    vol.real (ball z r) = vol.real (ball (0:X) r) := by
  simp only [Measure.real,Measure.addHaar_ball vol _ hr.le]

/-- A ball average controls the value at a nearby point up to its spatial oscillation. -/
private theorem oscillation (w : Field) (hw : Continuous w) {z x : X} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball z r) :
    ‖w x‖^2 ≤ 2*‖⨍ y in ball z r, w y‖^2 + 2*(vol.real (ball (0:X) r))⁻¹*
      ∫ h in ball (0:X) (2*r), ‖w (x+h)-w x‖^2 := by
  let S := ball z r
  let V := vol.real S
  have h0 := Metric.measure_ball_pos vol z hr
  have fin := measure_ball_lt_top (μ := vol) (x := z) (r := r)
  have pos : 0 < V := ENNReal.toReal_pos h0.ne' fin.ne
  let F (y : X) := w x-w y
  have cF : Continuous F := continuous_const.sub hw
  have cv : ConvexOn ℝ univ (fun y : X => ‖y‖^2) := (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have H := cv.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ h0.ne' fin.ne
    (ae_of_all _ (fun y => show F y ∈ univ from trivial)) (on_ball cF z r) (on_ball (cF.norm.pow 2) z r)
  have av : (⨍ y in S, F y) = w x - (⨍ y in S, w y) := by
    simp only [setAverage_eq,F]
    rw [integral_sub (on_ball continuous_const z r) (on_ball hw z r),integral_const, measureReal_restrict_apply_univ,
      smul_sub,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  change ‖⨍ y in S, F y‖^2 ≤ _ at H
  rw [av] at H
  have sub : S ⊆ ball x (2*r) := fun y hy => (dist_triangle y z x).trans_lt (by linarith [mem_ball.mp hy, dist_comm x z ▸ mem_ball.mp hx])
  have trans : (fun h => x+h) '' ball (0:X) (2*r) = ball x (2*r) := by
    ext y
    constructor
    · rintro ⟨h,hh,rfl⟩
      simpa [mem_ball,dist_eq_norm] using hh
    · intro hy
      exact ⟨y-x,by simpa [mem_ball,dist_eq_norm] using hy,by abel_nf⟩
  have eq := (measurePreserving_add_left vol x).setIntegral_image_emb
    (Homeomorph.addLeft x).toMeasurableEquiv.measurableEmbedding (fun y => ‖F y‖^2) (ball (0:X) (2*r))
  rw [trans] at eq
  have upper := setIntegral_mono_set (on_ball (cF.norm.pow 2) x (2*r))
    (ae_of_all _ (fun _ => sq_nonneg _)) sub.eventuallyLE
  change (∫ y in S, ‖F y‖^2) ≤ ∫ y in ball x (2*r), ‖F y‖^2 at upper
  rw [eq] at upper
  have HH : ‖w x - (⨍ y in S, w y)‖^2 ≤ V⁻¹ * ∫ h in ball (0:X) (2*r), ‖w (x+h)-w x‖^2 := by
    apply H.trans
    rw [setAverage_eq]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pos.le)
    simpa only [F,Function.comp_apply,norm_sub_rev (w x)] using upper
  have tri := sq_pair (w x - (⨍ y in S, w y)) (-(⨍ y in S, w y))
  simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at tri
  rw [← vol_center z hr]
  change _ ≤ 2*‖⨍ y in S, w y‖^2 + 2*V⁻¹*_
  linarith only [tri,HH]


private theorem integral_oscillation {K : Set X} (hK : IsCompact K) {w : Field} (hw : Continuous w)
    {r η D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (means : ∀ x ∈ K, ∃ z, x ∈ ball z r ∧ ‖⨍ y in ball z r, w y‖ ≤ η)
    (shift : ∀ h ∈ ball (0:X) (2*r), (∫ x in K, ‖w (x+h)-w x‖^2) ≤ ‖h‖^2 * D) :
    (∫ x in K, ‖w x‖^2) ≤ 2*η^2*vol.real K + 32*r^2*D := by
  let V := vol.real (ball (0:X) r)
  have pos : 0 < V := ENNReal.toReal_pos (measure_ball_pos vol _ hr).ne' (measure_ball_lt_top).ne
  let B := ball (0:X) (2*r)
  let μ := vol.restrict K
  let σ := vol.restrict B
  let F (x h : X) := ‖w (x+h)-w x‖^2
  have int : Integrable (Function.uncurry F) (μ.prod σ) := by
    change Integrable _ ((vol.restrict K).prod (vol.restrict B))
    rw [Measure.prod_restrict]
    have cf : Continuous (Function.uncurry F) := ((hw.comp continuous_add).sub (hw.comp continuous_fst)).norm.pow 2
    exact (cf.continuousOn.integrableOn_compact (hK.prod (isCompact_closedBall _ _))).mono_set
      (Set.prod_mono (Subset.rfl) ball_subset_closedBall)
  have ub : (∫ x, ∫ h, F x h ∂σ ∂μ) ≤ vol.real B * ((2*r)^2*D) := by
    rw [integral_integral_swap int]
    calc
      _ ≤ ∫ _h in B, (2*r)^2 * D := by
        apply integral_mono_ae int.swap.integral_prod_left
          ((continuousOn_const.integrableOn_compact (isCompact_closedBall (0:X) (2*r))).mono_set ball_subset_closedBall)
        filter_upwards [ae_restrict_mem (μ := vol) (measurableSet_ball (x := (0:X)) (ε := 2*r))] with h hh
        apply (shift h hh).trans (mul_le_mul_of_nonneg_right _ hD)
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [dist_zero_right] using (mem_ball.mp hh).le) 2
      _ = _ := by simp
  have point (x : X) (hx : x ∈ K) : ‖w x‖^2 ≤ 2*η^2 + 2*V⁻¹*(∫ h, F x h ∂σ) := by
    obtain ⟨z,hz,hm⟩ := means x hx
    apply (oscillation w hw hr hz).trans (add_le_add_left _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by norm_num)
  calc
    _ ≤ ∫ x, (2*η^2 + 2*V⁻¹ * ∫ h, F x h ∂σ) ∂μ := by
      exact setIntegral_mono_on ((hw.norm.pow 2).continuousOn.integrableOn_compact hK)
        ((continuousOn_const.integrableOn_compact hK).add (int.integral_prod_left.const_mul _)) hK.measurableSet point
    _ = vol.real K * (2*η^2) + 2*V⁻¹*(∫ x, ∫ h, F x h ∂σ ∂μ) := by
      have i1 : Integrable (fun _ : X => 2*η^2) μ := continuousOn_const.integrableOn_compact hK
      have i2 : Integrable (fun x => 2*V⁻¹*(∫ h, F x h ∂σ)) μ := int.integral_prod_left.const_mul _
      rw [integral_add i1 i2,integral_const_mul (2*V⁻¹)]
      simp [μ]
    _ ≤ vol.real K * (2*η^2) + 2*V⁻¹*(vol.real B * ((2*r)^2*D)) := by gcongr
    _ = _ := by
      rw [show vol.real B = 4*V from volume_double r]
      field_simp
      ring

private theorem difference_shift {K : Set X} (hK : IsCompact K) {v w : Field} (hv : Continuous v)
    (hw : Continuous w) (h : X) {D : ℝ} (vbd : (∫ x in K, ‖v (x+h)-v x‖^2) ≤ D)
    (wbd : (∫ x in K, ‖w (x+h)-w x‖^2) ≤ D) :
    (∫ x in K, ‖(v (x+h)-w (x+h))-(v x-w x)‖^2) ≤ 4*D := by
  let f (z : Field) (x : X) := ‖z (x+h)-z x‖^2
  have cont {z : Field} (hz : Continuous z) : Continuous (f z) :=
    ((hz.comp (continuous_id.add continuous_const)).sub hz).norm.pow 2
  have int {z : Field} (hz : Continuous z) := (cont hz).continuousOn.integrableOn_compact (μ := vol) hK
  calc
    _ ≤ ∫ x in K, 2*f v x + 2*f w x := by
      apply setIntegral_mono_on (int (hv.sub hw)) (((int hv).const_mul 2).add ((int hw).const_mul 2)) hK.measurableSet
      intro x _
      change ‖(v (x+h)-w (x+h))-(v x-w x)‖^2 ≤ _
      rw [show (v (x+h)-w (x+h))-(v x-w x) = (v (x+h)-v x)-(w (x+h)-w x) by abel]
      exact sq_pair _ _
    _ = 2*(∫ x in K, f v x) + 2*(∫ x in K, f w x) := by
      rw [integral_add ((int hv).const_mul 2) ((int hw).const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by change (∫ x in K, f v x) ≤ D at vbd; change (∫ x in K, f w x) ≤ D at wbd; linarith


private noncomputable abbrev H := Lp X 2 vol

noncomputable def restrictLp {S : Set X} (hs : MeasurableSet S) (w : H) : H :=
  ((Lp.memLp w).indicator hs).toLp _

private theorem restrict_selfAdjoint {S : Set X} (hs : MeasurableSet S) (v w : H) :
    inner ℝ (restrictLp hs v) w = inner ℝ v (restrictLp hs w) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((Lp.memLp v).indicator hs).coeFn_toLp, ((Lp.memLp w).indicator hs).coeFn_toLp] with x hx hy
  rw [show restrictLp hs v x = _ from hx,show restrictLp hs w x = _ from hy]
  by_cases h : x ∈ S <;> simp [h]

private theorem mean_converges {ι : Type} {l : Filter ι} {v : ι → Field} (cv : ∀ n, Continuous (v n))
    {w : ι → H} {U : H} (weak : ∀ z : H, Tendsto (fun n => inner ℝ (w n) z) l (𝓝 (inner ℝ U z)))
    (agree : ∀ K : Set X, IsCompact K → ∀ᶠ n in l, ∀ᵐ x ∂vol.restrict K, w n x = v n x)
    (z : X) (r : ℝ) : ∃ a : X, Tendsto (fun n => ⨍ y in ball z r, v n y) l (𝓝 a) := by
  let S := ball z r
  let test (i : Fin 2) : H := indicatorConstLp (s := S) 2 measurableSet_ball measure_ball_lt_top.ne (Euclidean.basis i)
  have project (b : X) (i : Fin 2) : inner ℝ b (Euclidean.basis i) = b i := by
    simp [Euclidean.basis,EuclideanSpace.inner_single_right]
  let a := WithLp.toLp 2 (fun i => inner ℝ U (test i))
  have components (i : Fin 2) : Tendsto (fun n => (∫ y in S, v n y) i) l (𝓝 (a i)) := by
    apply (weak (test i)).congr'
    filter_upwards [agree (closedBall z r) (isCompact_closedBall _ _)] with n hn
    rw [L2.inner_def]
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    change _ = L (∫ y in S, v n y)
    rw [← L.integral_comp_comm (on_ball (cv n) z r)]
    calc
      _ = ∫ y in S, w n y i := by
        rw [← integral_indicator (μ := vol) (f := fun y => w n y i) measurableSet_ball]
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (μ := vol) (p := 2) (hs := measurableSet_ball (x := z) (ε := r)) (hμs := measure_ball_lt_top.ne) (c := Euclidean.basis i)] with y hy
        rw [show test i y = _ from hy]
        by_cases h : y ∈ S
        · simp only [S] at h ⊢
          simp [h,project]
        · simp only [S] at h ⊢
          simp [h]
      _ = _ := by
        apply integral_congr_ae
        have hs : ∀ᵐ y ∂vol.restrict S, w n y = v n y := ae_mono (Measure.restrict_mono ball_subset_closedBall le_rfl) hn
        exact hs.mono fun y hy => congrArg L hy
  refine ⟨(vol.real S)⁻¹ • a,?_⟩
  simp only [setAverage_eq]
  apply tendsto_const_nhds.smul
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.tendsto).comp (tendsto_pi_nhds.mpr components)

private theorem dist_sq_local {K : Set X} (hk : MeasurableSet K) (w z : H) :
    dist (restrictLp hk w) (restrictLp hk z)^2 = ∫ x in K, ‖w x-z x‖^2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator hk]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (restrictLp hk w) (restrictLp hk z),
    ((Lp.memLp w).indicator hk).coeFn_toLp,((Lp.memLp z).indicator hk).coeFn_toLp] with x hx hw hz
  rw [real_inner_self_eq_norm_sq,hx]
  change ‖restrictLp hk w x - restrictLp hk z x‖^2 = _
  rw [show restrictLp hk w x = _ from hw,show restrictLp hk z x = _ from hz]
  by_cases h : x ∈ K <;> simp [h]

/-- Locally uniform spatial translation control upgrades global weak L² convergence
to strong L² convergence on every compact set, for any nontrivial limiting filter. -/
theorem local_strong_of_translations {ι : Type} {l : Filter ι} [l.NeBot]
    {v : ι → Field} (cv : ∀ n, Continuous (v n)) {w : ι → H} {U : H}
    (weak : ∀ z : H, Tendsto (fun n => inner ℝ (w n) z) l (𝓝 (inner ℝ U z)))
    (agree : ∀ K : Set X, IsCompact K → ∀ᶠ n in l, ∀ᵐ x ∂vol.restrict K, w n x = v n x)
    {K : Set X} (hK : IsCompact K) {E : ℝ} (hE : 0 ≤ E)
    (shift : ∀ᶠ n in l, ∀ h : X, ‖h‖ ≤ 1 → (∫ x in K, ‖v n (x+h)-v n x‖^2) ≤ ‖h‖^2*E) :
    Tendsto (fun n => restrictLp hK.measurableSet (w n)) l (𝓝 (restrictLp hK.measurableSet U)) := by
  classical
  let P := restrictLp hK.measurableSet
  have cauchy : Cauchy (l.map (fun n => P (w n))) := by
    rw [cauchy_map_iff',Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    let C := 2*vol.real K + 128*E
    have hc : 0 ≤ C := by dsimp [C]; positivity
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
      (show 0 < ε/(Real.sqrt C + 1) by positivity))
    have small : r^2*C < ε^2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt C + 1)).mp (hr'.trans_le (min_le_right _ _))
      have h' : r*Real.sqrt C < ε := by linarith
      have sq := (sq_lt_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg C)) hε.le).mpr h'
      rwa [mul_pow,Real.sq_sqrt hc] at sq
    obtain ⟨Z,_,fin,cover⟩ := hK.finite_cover_balls hr
    have means (z : X) : ∀ᶠ nm : ι × ι in l ×ˢ l,
        ‖(⨍ y in ball z r, v nm.1 y) - (⨍ y in ball z r, v nm.2 y)‖ ≤ r := by
      obtain ⟨a,ha⟩ := mean_converges cv weak agree z r
      have diff := (ha.comp tendsto_fst).sub (ha.comp tendsto_snd)
      have small := (diff.norm.eventually_lt_const (show ‖a-a‖ < r by simpa))
      exact small.mono fun _ hn => hn.le
    filter_upwards [fin.eventually_all.mpr (fun z _ => means z),shift.prod_mk shift,
      (agree K hK).prod_mk (agree K hK)] with nm hmeans hshift ha
    let W (x : X) := v nm.1 x - v nm.2 x
    have hm (x : X) (hx : x ∈ K) : ∃ z, x ∈ ball z r ∧ ‖⨍ y in ball z r, W y‖ ≤ r := by
      obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (cover hx)
      refine ⟨z,hx,?_⟩
      have h := hmeans z hz
      simpa only [setAverage_eq,W,integral_sub (on_ball (cv nm.1) z r) (on_ball (cv nm.2) z r),smul_sub] using h
    have hd (h : X) (hh : h ∈ ball (0:X) (2*r)) :
        (∫ x in K, ‖W (x+h)-W x‖^2) ≤ ‖h‖^2*(4*E) := by
      have h₁ : ‖h‖ ≤ 1 := by
        have h₂ : ‖h‖ < 2*r := by simpa [mem_ball,dist_zero_right] using hh
        linarith [hr'.trans_le (min_le_left _ _)]
      exact (difference_shift hK (cv _) (cv _) h (hshift.1 h h₁) (hshift.2 h h₁)).trans (by ring_nf; rfl)
    have bd := integral_oscillation hK ((cv nm.1).sub (cv nm.2)) hr (mul_nonneg (by norm_num) hE) hm hd
    change dist (P (w nm.1)) (P (w nm.2)) < ε
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rw [dist_sq_local]
    have eq : (∫ x in K, ‖w nm.1 x - w nm.2 x‖^2) = ∫ x in K, ‖W x‖^2 := by
      apply integral_congr_ae
      filter_upwards [ha.1,ha.2] with x hx hy
      rw [hx,hy]
    rw [eq]
    rw [show 2*r^2*vol.real K + 32*r^2*(4*E) = r^2*C by dsimp [C]; ring] at bd
    exact bd.trans_lt small
  obtain ⟨b,hb⟩ := (cauchy_map_iff_exists_tendsto.mp cauchy)
  have test (z : H) : inner ℝ b z = inner ℝ (P U) z := by
    apply tendsto_nhds_unique (hb.inner tendsto_const_nhds)
    simp only [P,restrict_selfAdjoint]
    exact weak _
  have eq : b = P U := by
    apply ext_inner_right ℝ
    exact test
  rw [eq] at hb
  exact hb


/-- Local strong convergence passes the products of velocity components in L¹. -/
theorem local_errors_of_strong {ι : Type} {l : Filter ι} {v : ι → Field}
    {w : ι → H} {U : H} {K : Set X} (hk : MeasurableSet K)
    (strong : Tendsto (fun n => restrictLp hk (w n)) l (𝓝 (restrictLp hk U)))
    (agree : ∀ᶠ n in l, ∀ᵐ x ∂vol.restrict K, w n x = v n x) :
    Tendsto (fun n => ∫ x in K, ‖v n x-U x‖^2) l (𝓝 0) ∧
    ∀ i j : Fin 2, Tendsto (fun n => ∫ x in K, |v n x i*v n x j - U x i*U x j|) l (𝓝 0) := by
  let P := restrictLp hk
  have dst := (strong.dist (tendsto_const_nhds (x := P U))).pow 2
  rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at dst
  constructor
  · apply dst.congr'
    filter_upwards [agree] with n hn
    rw [dist_sq_local]
    exact integral_congr_ae (hn.mono fun x hx => by dsimp only; rw [hx])
  · intro i j
    let proj (a : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) a
    let B : X →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.toSpanSingleton ℝ (proj j)).comp (proj i)
    let T := B.holderL vol 2 2 1
    let Q (z : H) := T (P z) (P z)
    have conv : Tendsto (fun n => Q (w n)) l (𝓝 (Q U)) :=
      ((T.continuous.clm_apply continuous_id).tendsto (P U)).comp strong
    have d := conv.dist (tendsto_const_nhds (x := Q U))
    rw [dist_self] at d
    apply d.congr'
    filter_upwards [agree] with n hn
    have formula (z : H) : ∀ᵐ x ∂vol, Q z x = K.indicator (fun x => z x i*z x j) x := by
      filter_upwards [B.coeFn_holder (r := 1) (P z) (P z), ((Lp.memLp z).indicator hk).coeFn_toLp] with x hx hc
      change Q z x = B (P z x) (P z x) at hx
      rw [hx,show P z x = _ from hc]
      by_cases h : x ∈ K <;> simp [h,B,proj]
    rw [dist_eq_norm,L1.norm_eq_integral_norm]
    calc
      _ = ∫ x in K, |w n x i * w n x j - U x i * U x j| := by
        rw [← integral_indicator hk]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (Q (w n)) (Q U),formula (w n),formula U] with x hx h1 h2
        rw [hx,Pi.sub_apply,h1,h2]
        by_cases h : x ∈ K <;> simp [h]
      _ = _ := integral_congr_ae (hn.mono fun x hx => by dsimp only; rw [hx])

#print axioms local_strong_of_translations
#print axioms local_errors_of_strong
end D1Transfer.PlanarCompactness