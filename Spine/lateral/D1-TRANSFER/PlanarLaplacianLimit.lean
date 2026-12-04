import PlanarTimeIntegration

namespace D1Transfer.PlanarLaplacianLimit
open ModifiedNSE PlanarSquares WeakMomentum MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

private abbrev X := Euclidean.Space 2
private abbrev Field := Euclidean.Field 2
private abbrev Z := ℝ × X
private noncomputable abbrev H := Lp X 2 (volume : Measure X)
private noncomputable abbrev L := Lp X 2 (volume : Measure Z)

theorem weak_slice {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : Ultrafilter ι} (v : ι → E) (B : ℝ) (bound : ∀ n, ‖v n‖ ≤ B) :
    ∃ w : E, ‖w‖ ≤ B ∧ ∀ z : E, Tendsto (fun n => inner ℝ (v n) z) f (𝓝 (inner ℝ w z)) := by
  let D := InnerProductSpace.toDual ℝ E
  let F (n : ι) : WeakDual ℝ E := StrongDual.toWeakDual (D (v n))
  have hk := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) B
  have mem : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) B ∈ f.map F := by
    apply Filter.Eventually.of_forall (p := fun n => F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B)
    intro n
    change dist (D (v n)) 0 ≤ B
    simpa [D] using bound n
  obtain ⟨g,hg,hc⟩ := hk.ultrafilter_le_nhds' (f.map F) mem
  refine ⟨D.symm (WeakDual.toStrongDual g),?_,?_⟩
  · rw [D.symm.norm_map]
    simpa only [Metric.mem_closedBall,dist_zero_right] using (show WeakDual.toStrongDual g ∈ Metric.closedBall 0 B from hg)
  · intro z
    have H : Tendsto F (f : Filter ι) (𝓝 g) := hc
    have L := ((WeakDual.eval_continuous z).tendsto g).comp H
    rw [show inner ℝ (D.symm (WeakDual.toStrongDual g)) z = g z from InnerProductSpace.toDual_symm_apply]
    exact L

private theorem lap_cut {ν R : ℝ} (hR : 0 < R) {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) :
    let S := (Icc 0 R) ×ˢ cell R
    let V (z : Z) := Euclidean.laplacian (squareVelocity R u z.1) z.2
    ∃ b : L, (∀ᵐ z ∂volume, b z = S.indicator V z) ∧
      ‖b‖^2 = ∫ t in 0..R, ∫ x in cell R, ‖V (t,x)‖^2 := by
  let S := (Icc 0 R) ×ˢ cell R
  let V (z : Z) := Euclidean.laplacian (squareVelocity R u z.1) z.2
  have ks : IsCompact S := isCompact_Icc.prod (compact_cell R)
  have c : ContinuousOn V S := (square_laplacian_smooth_on (R := R) front hR).continuousOn.mono
    (prod_mono_right (subset_univ _))
  have m : MemLp (S.indicator V) 2 volume := by
    rw [memLp_indicator_iff_restrict ks.measurableSet,
      memLp_two_iff_integrable_sq_norm (c.aestronglyMeasurable ks.measurableSet)]
    exact (c.norm.pow 2).integrableOn_compact ks
  refine ⟨m.toLp _,m.coeFn_toLp,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ = ∫ z in S, ‖V z‖^2 := by
      rw [← integral_indicator ks.measurableSet]
      apply integral_congr_ae
      filter_upwards [m.coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
      by_cases h : z ∈ S <;> simp [h]
    _ = _ := by
      have g : IntegrableOn (fun z => ‖V z‖^2) S volume := (c.norm.pow 2).integrableOn_compact ks
      change Integrable _ (((volume : Measure ℝ).prod (volume : Measure X)).restrict (Icc 0 R ×ˢ cell R)) at g
      rw [← Measure.prod_restrict (Icc 0 R) (cell R)] at g
      change (∫ z, ‖V z‖^2 ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (Icc 0 R ×ˢ cell R)) = _
      rw [← Measure.prod_restrict (Icc 0 R) (cell R),integral_prod _ g,intervalIntegral.integral_of_le hR.le,
        integral_Icc_eq_integral_Ioc]

private theorem inner_eq_pair {v φ : Field} (cv : Continuous v) (cφ : Continuous φ) (kφ : HasCompactSupport φ) :
    (∫ x, inner ℝ (v x) (φ x)) = velocityPair v φ := by
  let pr (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have int (i : Fin 2) : Integrable (fun x => v x i * φ x i) :=
    (((pr i).continuous.comp cv).mul ((pr i).continuous.comp cφ)).integrable_of_hasCompactSupport
      (kφ.comp_left (g := pr i) (map_zero _)).mul_left
  change _ = ∑ i, ∫ x, v x i * φ x i
  rw [← integral_finsetSum _ (fun i _ => int i)]
  exact integral_congr_ae (ae_of_all _ (fun x => by simp [PiLp.inner_apply,mul_comm]))

private theorem tensor_test {η : ℝ → ℝ} (hη : Continuous η) (kη : HasCompactSupport η)
    {φ : Field} (hφ : Continuous φ) (kφ : HasCompactSupport φ) :
    MemLp (fun z : Z => η z.1 • φ z.2) 2 volume := by
  apply ((hη.comp continuous_fst).smul (hφ.comp continuous_snd)).memLp_of_hasCompactSupport
  apply (kη.prod kφ).of_isClosed_subset (isClosed_tsupport _)
  apply (isClosed_tsupport η).prod (isClosed_tsupport φ) |>.closure_subset_iff.mpr
  intro z hz
  constructor
  · by_contra hn
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])
  · by_contra hn
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])

private theorem cut_pair {ν R T : ℝ} (hT : 0 ≤ T) (hTR : T ≤ R)
    {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ t : ℝ, 0 < t → Periodic.ClassicalOn ν a u p t)
    {b : L} (hb : ∀ᵐ z ∂volume, b z = ((Icc 0 R) ×ˢ cell R).indicator
      (fun z : Z => Euclidean.laplacian (squareVelocity R u z.1) z.2) z)
    {η : ℝ → ℝ} (subη : tsupport η ⊆ Icc 0 T) {φ : Field}
    (cφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (subφ : tsupport φ ⊆ cell R)
    {z : L} (hz : ∀ᵐ y ∂volume, z y = η y.1 • φ y.2) :
    let V := squareVelocity R u
    IntervalIntegrable (fun t => η t * velocityPair (V t) (Euclidean.laplacian φ)) volume 0 T ∧
    inner ℝ b z = ∫ t in 0..T, η t * velocityPair (V t) (Euclidean.laplacian φ) := by
  let V := squareVelocity R u
  let g (y : Z) := η y.1 * inner ℝ (Euclidean.laplacian (V y.1) y.2) (φ y.2)
  have he : (fun y : Z => inner ℝ (b y) (z y)) =ᵐ[volume] g := by
    filter_upwards [hb,hz] with y hy hy'
    dsimp only [g]
    rw [hy,hy',real_inner_smul_right]
    by_cases h : y ∈ (Icc 0 R ×ˢ cell R)
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    by_cases ht : y.1 ∈ tsupport η
    · have off : y.2 ∉ tsupport φ := fun hx => h ⟨⟨(subη ht).1,(subη ht).2.trans hTR⟩,subφ hx⟩
      simp [image_eq_zero_of_notMem_tsupport off]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have hi : Integrable g ((volume : Measure ℝ).prod (volume : Measure X)) :=
    (L2.integrable_inner (𝕜 := ℝ) b z).congr he
  let a' (t : ℝ) := ∫ x, g (t,x)
  have ha {t : ℝ} (ht : t ∈ Icc 0 T) : a' t = η t * velocityPair (V t) (Euclidean.laplacian φ) := by
    have hm : t ∈ Ico 0 (T+1) := ⟨ht.1,by linarith [ht.2]⟩
    have sm : ContDiff ℝ ∞ (V t) := contDiffOn_univ.mp
      ((square_smooth_window (R := R) front (show 0 < T+1 by linarith)).1.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨hm,trivial⟩))
    have lap : ContDiff ℝ ∞ (Euclidean.laplacian (V t)) := ContDiff.sum (fun i _ =>
      (((sm.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiff_const (c := Euclidean.basis i))).fderiv_right
        (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiff_const (c := Euclidean.basis i)))
    dsimp only [a',g]
    rw [integral_const_mul,inner_eq_pair lap.continuous cφ.continuous kφ,laplacian_pair sm cφ kφ]
  have int : Integrable a' volume := hi.integral_prod_left
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    exact int.integrableOn.congr ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun t ht => ha (Ioc_subset_Icc_self ht)))
  · rw [L2.inner_def,integral_congr_ae he]
    change (∫ y, g y ∂(volume : Measure ℝ).prod (volume : Measure X)) = _
    rw [integral_prod _ hi,intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc]
    change (∫ t, a' t) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 T) (f := a') (fun t ht => by
      have off := image_eq_zero_of_notMem_tsupport (fun hm => ht (subη hm))
      simp [a',g,off])]
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => ha ht)

/-- A single square-integrable field on all of spacetime represents the spatial
Laplacian of the whole-plane velocity against compact space and time tests.
The bound comes from the initial datum and the fixed viscosity. -/
theorem global_laplacian {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ B : ℝ, ∀ {u : ℝ → Physical.Velocity 2} {p : ℝ → Periodic.Pressure 2}
      {U : Ici (0:ℝ) → H} {f : Ultrafilter ℕ},
      (∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T) →
      (f : Filter ℕ) ≤ atTop →
      (∀ K : Set X, IsCompact K → ∀ᶠ (n : ℕ) in (f : Filter ℕ), K ⊆ cell (n+1 : ℝ)) →
      (∀ (t : Ici (0:ℝ)) (φ : Field), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun k : ℕ × Ici (0:ℝ) => velocityPair (squareVelocity (k.1+1 : ℝ) (u (k.1+1 : ℝ)) k.2) φ)
          ((f : Filter ℕ) ×ˢ 𝓝 t) (𝓝 (∫ x, inner ℝ (U t x) (φ x)))) →
      ∃ W : L, ‖W‖^2 ≤ B ∧
        (∀ R ≥ 1, ∀ T ≥ 0, (∫ t in 0..T, ∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R (u R) t) x‖^2) ≤ B) ∧
        ∀ T ≥ 0, ∀ η : ℝ → ℝ, Continuous η → tsupport η ⊆ Icc 0 T →
        ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z : Z, η z.1 * inner ℝ (W z) (φ z.2)) =
          ∫ t in 0..T, η t * ∫ x, inner ℝ (U ⟨max t 0,le_max_right t 0⟩ x) (Euclidean.laplacian φ x) := by
  obtain ⟨B,hB⟩ := square_laplacian_budget hν a
  refine ⟨max B 0,?_⟩
  intro u p U f front cofinal exhaust joint
  let r (n : ℕ) := (n:ℝ)+1
  have hr (n : ℕ) : 1 ≤ r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose b cut norm using fun n => lap_cut (show 0 < r n from zero_lt_one.trans_le (hr n)) (front (r n))
  have bn (n : ℕ) : ‖b n‖ ≤ Real.sqrt (max B 0) := by
    apply Real.le_sqrt_of_sq_le
    exact (norm n).le.trans ((hB _ (hr n) (front _) _ (zero_le_one.trans (hr n))).trans (le_max_left _ _))
  obtain ⟨W,hw,wk⟩ := weak_slice (f := f) b _ bn
  refine ⟨W,((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hw).trans (Real.sq_sqrt (le_max_right B 0)).le,
    fun R hR T hT => (hB _ hR (front R) T hT).trans (le_max_left _ _),?_⟩
  intro T hT η cη subη φ cφ kφ
  have kη : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) subη
  let m := tensor_test cη kη cφ.continuous kφ
  let z := m.toLp _
  have lhs : inner ℝ W z = ∫ y : Z, η y.1 * inner ℝ (W y) (φ y.2) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with y hy
    rw [show z y = _ from hy,real_inner_smul_right]
  rw [← lhs]
  let F (n : ℕ) (t : ℝ) := η t * velocityPair (squareVelocity (r n) (u (r n)) t) (Euclidean.laplacian φ)
  let time (y : ℝ) : Ici (0:ℝ) := ⟨max y 0,le_max_right y 0⟩
  let G (t : ℝ) := η t * ∫ x, inner ℝ (U (time t) x) (Euclidean.laplacian φ x)
  have rr : Tendsto r f atTop := (tendsto_atTop_mono
    (fun (n : ℕ) => show (n:ℝ) ≤ r n by dsimp [r]; linarith) tendsto_natCast_atTop_atTop).mono_left cofinal
  have eq : ∀ᶠ n in (f : Filter ℕ), IntervalIntegrable (F n) volume 0 T ∧ inner ℝ (b n) z = ∫ t in 0..T, F n t := by
    filter_upwards [rr (eventually_ge_atTop T),exhaust _ kφ] with n hn hs
    exact cut_pair hT hn (front (r n)) (cut n) subη cφ kφ hs m.coeFn_toLp
  apply tendsto_nhds_unique (wk z)
  have lim : Tendsto (fun n => ∫ t in 0..T,F n t) f (𝓝 (∫ t in 0..T,G t)) := by
    apply TimeLimit.interval_integral_of_joint (eq.mono fun _ he => he.1)
    intro t ht
    let J := uIcc 0 T
    let l := (f : Filter ℕ) ×ˢ 𝓝[J] t
    have snd : Tendsto (Prod.snd : ℕ × ℝ → ℝ) l (𝓝[J] t) := tendsto_snd
    have ct : Continuous time := (continuous_id.max continuous_const).subtype_mk _
    have lift : Tendsto (fun p : ℕ × ℝ => (p.1,time p.2)) l ((f : Filter ℕ) ×ˢ 𝓝 (time t)) :=
      tendsto_fst.prodMk (ct.continuousWithinAt.tendsto.comp snd)
    obtain ⟨cl,kl⟩ := TimeLimit.laplacian_test cφ kφ
    apply ((cη.continuousWithinAt.tendsto.comp snd).mul ((joint (time t) _ cl kl).comp lift)).congr'
    filter_upwards [snd self_mem_nhdsWithin] with y hy
    change y.2 ∈ J at hy
    have hpos : 0 ≤ y.2 := (show y.2 ∈ Icc 0 T by simpa only [J,uIcc_of_le hT] using hy).1
    change η y.2 * velocityPair (squareVelocity (r y.1) (u (r y.1)) (max y.2 0)) _ = _
    rw [max_eq_left hpos]
  exact lim.congr' (eq.mono fun _ he => he.2.symm)

#print axioms global_laplacian
end D1Transfer.PlanarLaplacianLimit