import PlanarLocalCompactness
import PlanarTestSeparation
import PlanarLaplacianLimit
import PlanarPalinstrophy
import WeakMomentum
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

namespace D1Transfer.PlanarLimit
open ModifiedNSE PlanarSquares WeakMomentum MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

private abbrev X := Euclidean.Space 2
private abbrev Field := Euclidean.Field 2

private theorem contains_compact {K : Set X} (hK : IsCompact K) : ∃ A : ℝ, 1 ≤ A ∧ ∀ R ≥ A, K ⊆ cell R := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (continuous_id (X := X)).continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro R hR x hx i
  have pos : 0 ≤ R := by linarith [le_max_left 1 M]
  have coord : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have bound : |x i| ≤ R := coord.trans ((hM x hx).trans ((le_max_right _ _).trans hR))
  have piR : 2*R ≤ Real.pi*R := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) pos
  constructor <;> linarith [(abs_le.mp bound).1, (abs_le.mp bound).2]

private theorem slices {R ν r : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (squareVelocity R u r) ∧ ContDiff ℝ ∞ (squarePressure R p r) := by
  have H := square_smooth_window (R := R) front (show 0 < r+1 by linarith)
  have sl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × X → E}
      (h : ContDiffOn ℝ ∞ f (Ico 0 (r+1) ×ˢ univ)) : ContDiff ℝ ∞ (fun x => f (r,x)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨⟨hr,by linarith⟩,trivial⟩))
  exact ⟨sl H.1,sl H.2⟩

private theorem tested_increment {R ν : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {φ : Field} (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (dφ : ∀ x, Euclidean.divergence φ x = 0) :
    IntervalIntegrable (fun r => momentumRate ν (squareVelocity R u r) φ) volume s t ∧
    velocityPair (squareVelocity R u t) φ - velocityPair (squareVelocity R u s) φ =
      ∫ r in s..t, momentumRate ν (squareVelocity R u r) φ := by
  have sm := (square_smooth_window (R := R) front (show 0 < t+1 by linarith)).1
  apply (velocityPair_increment hs hst φ hφ kφ
    (sm.mono (show Icc s t ×ˢ (univ : Set X) ⊆ Ico 0 (t+1) ×ˢ univ from
      fun _ hz => ⟨⟨hs.trans hz.1.1,by linarith [hz.1.2]⟩,trivial⟩))
    (fun r => momentumRate ν (squareVelocity R u r) φ) ?_)
  intro r hr
  have hp := square_physical_equation (R := R) front (hs.trans hr.1.le)
  obtain ⟨sv,sp⟩ := slices (R := R) front (hs.trans hr.1.le)
  exact weak_momentum_of_equation sv sp hφ kφ (fun x => (hp x).1) dφ (fun x => (hp x).2)

/-- A family with a prescribed initial limit and bounded, equi-Lipschitz time
traces on each compact solenoidal spatial test once its support fits in the cell. -/
theorem expanding_square_test_bounds {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ (u : ℝ → Physical.Velocity 2) (p : ℝ → Periodic.Pressure 2) (E : ℝ),
      (∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T) ∧
      TendstoLocallyUniformly (fun R => squareVelocity R (u R) 0) a.value atTop ∧
      (∀ R ≥ 1, ∀ t ≥ 0, let v := squareVelocity R (u R) t
        (∫ x in cell R, ‖v x‖^2) + (∫ x in cell R, gradientSquare v x) ≤ E) ∧
      ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, Euclidean.divergence φ x = 0) →
        ∃ (A : ℝ) (B : ℝ≥0), ∀ R ≥ A,
          (∀ t ≥ 0, |velocityPair (squareVelocity R (u R) t) φ| ≤ B) ∧
          LipschitzOnWith B (fun t => velocityPair (squareVelocity R (u R) t) φ) (Ici 0) := by
  obtain ⟨u,p,E,front,lim,energy⟩ := expanding_square_uniform_H1 hν a
  refine ⟨u,p,E,front,?_,energy,?_⟩
  · simpa only [squareVelocity,mul_zero] using lim
  intro φ hφ kφ dφ
  obtain ⟨A,hA,hK⟩ := contains_compact kφ
  obtain ⟨B,hB⟩ := localized_momentum_bounds ν E φ hφ kφ
  refine ⟨A,B.toNNReal,?_⟩
  intro R hR
  let U := squareVelocity R (u R)
  have bound (t : ℝ) (ht : 0 ≤ t) := hB (compact_cell R) (hK R hR)
    (slices (R := R) (front R) ht).1.continuous
    (show (∫ x in cell R, ‖U t x‖^2) ≤ E by
      have h := energy R (hA.trans hR) t ht
      have pos : 0 ≤ ∫ x in cell R, gradientSquare (U t) x :=
        integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      change (∫ x in cell R, ‖U t x‖^2) + _ ≤ E at h
      exact (le_add_of_nonneg_right pos).trans h)
  refine ⟨fun t ht => (bound t ht).1.trans (Real.le_coe_toNNReal _), LipschitzOnWith.of_dist_le_mul ?_⟩
  have inc {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
      |velocityPair (U t) φ - velocityPair (U s) φ| ≤ B.toNNReal * |t-s| := by
    rw [(tested_increment (front R) hs ht hφ kφ dφ).2]
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le ht.le] at hr
    exact (bound r (hs.trans hr.1.le)).2.trans (Real.le_coe_toNNReal _)
  intro x hx y hy
  simp only [Real.dist_eq]
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact inc hx h
  · simp
  · exact inc hy h

#print axioms expanding_square_test_bounds

private theorem trace_subsequence (H : ℕ → ℝ) (F : ℕ → ℕ → ℝ → ℝ)
    (bounds : ∀ i, ∃ (N : ℕ) (B : ℝ≥0), ∀ n ≥ N,
      (∀ t ≥ 0, |F i n t| ≤ B) ∧ LipschitzOnWith B (F i n) (Ici 0)) :
    ∃ (m : ℕ → ℕ), StrictMono m ∧ ∃ g : ∀ i, C(Icc 0 (H i),ℝ),
      ∀ i, TendstoUniformly (fun n (t : Icc 0 (H i)) => F i (m n) t) (g i) atTop := by
  classical
  choose N B hb using bounds
  let J (i : ℕ) := Icc 0 (H i)
  let f (i n : ℕ) (t : J i) := if N i ≤ n then F i n t else 0
  have lip (i n : ℕ) : LipschitzWith (B i) (f i n) := by
    by_cases hn : N i ≤ n
    · intro x y
      simp only [f,if_pos hn]
      exact (hb i n hn).2 x.property.1 y.property.1
    · simp only [f,if_neg hn]
      exact (LipschitzWith.const 0).weaken bot_le
  let b (i n : ℕ) : BoundedContinuousFunction (J i) ℝ := BoundedContinuousFunction.mkOfCompact ⟨f i n,(lip i n).continuous⟩
  let K (i : ℕ) := closure (range (b i))
  have hk (i : ℕ) : IsCompact (K i) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-(B i : ℝ)) (B i : ℝ)) isCompact_Icc
    · intro w t hw
      obtain ⟨n,rfl⟩ := hw
      change -(B i : ℝ) ≤ f i n t ∧ f i n t ≤ B i
      by_cases hn : N i ≤ n
      · simpa only [f,if_pos hn] using abs_le.mp ((hb i n hn).1 t t.property.1)
      · simp [f,hn]
    · apply (LipschitzWith.uniformEquicontinuous _ (B i) ?_).equicontinuous
      rintro ⟨_,n,rfl⟩
      exact lip i n
  let seq (n : ℕ) (i : ℕ) := b i n
  obtain ⟨g,_,m,hm,conv⟩ := (isCompact_univ_pi hk).tendsto_subseq
    (show ∀ n, seq n ∈ univ.pi K from fun n i _ => subset_closure (mem_range_self n))
  refine ⟨m,hm,fun i => (g i).toContinuousMap,?_⟩
  intro i
  have c := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp conv i)
  apply (tendstoUniformly_congr _).mp c
  filter_upwards [hm.tendsto_atTop (eventually_ge_atTop (N i))] with n hn
  funext t
  change f i (m n) t = _
  change N i ≤ m n at hn
  simp [f,hn]

private theorem derivative_sq (v : Field) (x h : X) :
    ‖fderiv ℝ v x h‖^2 ≤ ‖h‖^2 * gradientSquare v x := by
  let L := fderiv ℝ v x
  let a := L (Euclidean.basis 0)
  let b := L (Euclidean.basis 1)
  have ex : h 0 • Euclidean.basis 0 + h 1 • Euclidean.basis 1 = h := by
    ext j
    fin_cases j <;> simp [Euclidean.basis, PiLp.smul_apply, PiLp.add_apply]
  have rep : L h = h 0 • a + h 1 • b := by rw [← map_smul,← map_smul,← map_add,ex]
  have ns (z : X) : ‖z‖^2 = z 0^2+z 1^2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,Real.norm_eq_abs]
  change ‖L h‖^2 ≤ _
  rw [rep,ns,ns]
  simp only [gradientSquare,Fin.sum_univ_two,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change (h 0*a 0+h 1*b 0)^2 + (h 0*a 1+h 1*b 1)^2 ≤
    (h 0^2+h 1^2)*((a 0^2+b 0^2)+(a 1^2+b 1^2))
  nlinarith only [sq_nonneg (h 0*b 0-h 1*a 0), sq_nonneg (h 0*b 1-h 1*a 1)]

private noncomputable abbrev segment := (volume : Measure ℝ).restrict (Ioc 0 1)

local instance : IsProbabilityMeasure segment := ⟨by simp [segment]⟩

private theorem gradientSquare_cont {v : Field} (hv : ContDiff ℝ ∞ v) : Continuous (gradientSquare v) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : X →L[ℝ] ℝ).continuous.comp
    ((hv.fderiv_right (m := 0) (by simp)).clm_apply (contDiff_const (c := Euclidean.basis j))).continuous)).pow 2

private theorem translation_step {v : Field} (hv : ContDiff ℝ ∞ v) (x h : X) :
    ‖v (x+h)-v x‖^2 ≤ ∫ s, ‖h‖^2 * gradientSquare v (x+s • h) ∂segment := by
  let path (s : ℝ) := x+s • h
  let w (s : ℝ) := fderiv ℝ v (path s) h
  have hw : Continuous w := ((hv.fderiv_right (m := 0) (by simp)).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hd (s : ℝ) : HasDerivAt (fun r => v (path r)) (w s) s :=
    ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa [path] using ((hasDerivAt_id s).smul_const h).const_add x))
  have ft : ∫ s, w s ∂segment = v (x+h)-v x := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    simpa [path] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) (hw.intervalIntegrable (μ := volume) 0 1)
  have cg := gradientSquare_cont hv
  have int {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (cf : Continuous f) : Integrable f segment :=
    (cf.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have cv : ConvexOn ℝ univ (fun y : X => ‖y‖^2) := (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  rw [← ft]
  apply (cv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => trivial) (int hw) (int (hw.norm.pow 2))).trans
  apply integral_mono (int (hw.norm.pow 2)) (int (continuous_const.mul (cg.comp
    (continuous_const.add (continuous_id.smul continuous_const)))))
  exact fun s => derivative_sq v (path s) h

/-- Spatial translations in ordinary local L² are uniformly small for bounded
cell gradient energy, whenever the translated segments stay inside the cell. -/
theorem square_translation_bound {R : ℝ} {K : Set X} (hK : IsCompact K) {v : Field}
    (hv : ContDiff ℝ ∞ v) (h : X) (inside : ∀ x ∈ K, ∀ s ∈ Icc (0:ℝ) 1, x+s • h ∈ cell R) :
    (∫ x in K, ‖v (x+h)-v x‖^2) ≤ ‖h‖^2 * ∫ x in cell R, gradientSquare v x := by
  let G := gradientSquare v
  have cg : Continuous G := gradientSquare_cont hv
  let μ := (volume : Measure X).restrict K
  let f (x : X) (s : ℝ) := ‖h‖^2 * G (x+s • h)
  have hi : Integrable (Function.uncurry f) (μ.prod segment) := by
    change Integrable _ ((volume.restrict K).prod (volume.restrict (Ioc 0 1)))
    rw [Measure.prod_restrict]
    have cf : Continuous (Function.uncurry f) := continuous_const.mul (cg.comp
      (continuous_fst.add (continuous_snd.smul continuous_const)))
    exact (cf.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Subset.rfl) Ioc_subset_Icc_self)
  calc
    _ ≤ ∫ x, ∫ s, f x s ∂segment ∂μ := by
      apply integral_mono _ hi.integral_prod_left
      · exact fun x => translation_step hv x h
      · exact ((hv.continuous.comp (continuous_id.add continuous_const)).sub hv.continuous).norm.continuousOn.pow 2 |>.integrableOn_compact hK
    _ = ∫ s, ∫ x, f x s ∂μ ∂segment := integral_integral_swap hi
    _ ≤ ∫ _s, (‖h‖^2 * ∫ y in cell R, G y) ∂segment := by
      apply integral_mono_ae hi.swap.integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with s hs
      change (∫ x in K, ‖h‖^2 * G (x+s • h)) ≤ _
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      let e := (Homeomorph.addRight (s • h)).toMeasurableEquiv
      have tr := (measurePreserving_add_right (volume : Measure X) (s • h)).setIntegral_image_emb
        e.measurableEmbedding G K
      rw [← tr]
      apply setIntegral_mono_set (cg.continuousOn.integrableOn_compact (compact_cell R))
        (ae_of_all _ (fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact (show (fun x : X => x+s • h) '' K ⊆ cell R from
        fun _ ⟨x,hx,he⟩ => he ▸ inside x hx s ⟨hs.1.le,hs.2⟩).eventuallyLE
    _ = _ := by simp [segment, Measure.real,G]

#print axioms square_translation_bound
private theorem compact_shift {u : ℝ → Physical.Velocity 2} {E : ℝ}
    (smooth : ∀ R (t : ℝ), 0 ≤ t → ContDiff ℝ ∞ (squareVelocity R (u R) t))
    (energy : ∀ R ≥ 1, ∀ t ≥ 0, let v := squareVelocity R (u R) t
      (∫ x in cell R, ‖v x‖^2) + (∫ x in cell R, gradientSquare v x) ≤ E)
    (K : Set X) (hK : IsCompact K) : ∃ A : ℝ, ∀ R ≥ A, ∀ t ≥ 0, ∀ h : X, ‖h‖ ≤ 1 →
      let v := squareVelocity R (u R) t
      (∫ x in K, ‖v (x+h)-v x‖^2) ≤ ‖h‖^2*E := by
  let larger := (fun z : X × X => z.1+z.2) '' (K ×ˢ Metric.closedBall 0 1)
  have compact : IsCompact larger := (hK.prod (isCompact_closedBall _ _)).image continuous_add
  obtain ⟨A,hA,hK'⟩ := contains_compact compact
  refine ⟨A,?_⟩
  intro R hR t ht h hh
  let v := squareVelocity R (u R) t
  have H := energy R (hA.trans hR) t ht
  have grad : (∫ x in cell R, gradientSquare v x) ≤ E :=
    (le_add_of_nonneg_left (integral_nonneg (μ := volume.restrict (cell R)) (fun x => sq_nonneg ‖v x‖))).trans H
  apply (square_translation_bound hK (smooth R t ht) h ?_).trans (mul_le_mul_of_nonneg_left grad (sq_nonneg _))
  intro x hx s hs
  apply hK' R hR
  refine ⟨(x,s • h),⟨hx,?_⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact mul_le_one₀ hs.2 (norm_nonneg _) hh

/-- For any countable list of compact solenoidal tests and finite time windows,
one subsequence of expanding squares gives uniform convergence of every listed
velocity pairing on its window. The same solutions retain the physical H¹ bound and a uniform local L² translation estimate. -/
theorem expanding_square_test_subsequence {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ (u : ℝ → Physical.Velocity 2) (p : ℝ → Periodic.Pressure 2) (E : ℝ),
      (∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T) ∧
      TendstoLocallyUniformly (fun R => squareVelocity R (u R) 0) a.value atTop ∧
      (∀ R ≥ 1, ∀ t ≥ 0, let v := squareVelocity R (u R) t
        (∫ x in cell R, ‖v x‖^2) + (∫ x in cell R, gradientSquare v x) ≤ E) ∧
      (∀ K : Set X, IsCompact K → ∃ A : ℝ, ∀ R ≥ A, ∀ t ≥ 0, ∀ h : X, ‖h‖ ≤ 1 →
        let v := squareVelocity R (u R) t
        (∫ x in K, ‖v (x+h)-v x‖^2) ≤ ‖h‖^2*E) ∧
      ∀ (φ : ℕ → Field) (H : ℕ → ℝ), (∀ i, ContDiff ℝ ∞ (φ i)) →
        (∀ i, HasCompactSupport (φ i)) → (∀ i x, Euclidean.divergence (φ i) x = 0) →
        ∃ (m : ℕ → ℕ), StrictMono m ∧ ∃ g : ∀ i, C(Icc 0 (H i),ℝ), ∀ i,
          TendstoUniformly (fun n (t : Icc 0 (H i)) =>
            velocityPair (squareVelocity (m n + 1 : ℝ) (u (m n + 1 : ℝ)) t) (φ i)) (g i) atTop ∧
          ∀ h : 0 ≤ H i, g i ⟨0,le_rfl,h⟩ = velocityPair a.value (φ i) := by
  obtain ⟨u,p,E,front,lim,energy,tests⟩ := expanding_square_test_bounds hν a
  refine ⟨u,p,E,front,lim,energy,?_,?_⟩
  · intro K hK
    exact compact_shift (fun R t ht => (slices (R := R) (front R) ht).1) energy K hK
  intro φ H sm k div
  let F (i n : ℕ) (t : ℝ) := velocityPair (squareVelocity (n+1 : ℝ) (u (n+1 : ℝ)) t) (φ i)
  obtain ⟨m,hm,g,hg⟩ := trace_subsequence H F (by
    intro i
    obtain ⟨A,B,h⟩ := tests (φ i) (sm i) (k i) (div i)
    obtain ⟨N,hN⟩ := exists_nat_gt A
    refine ⟨N,B,fun n hn => h _ ?_⟩
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  refine ⟨m,hm,g,fun i => ⟨hg i,?_⟩⟩
  intro h
  have rad : Tendsto (fun n => (m n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show (m n : ℝ) ≤ m n + 1 by linarith) (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
  have initial := (velocityPair_tendsto_locallyUniformly lim (fun R =>
    (slices (R := R) (front R) (le_rfl : 0 ≤ (0:ℝ))).1.continuous)
    (a.value.smooth ⊤).continuous (sm i) (k i)).comp rad
  exact tendsto_nhds_unique ((hg i).tendsto_at ⟨0,le_rfl,h⟩) initial

#print axioms expanding_square_test_subsequence


private noncomputable abbrev Hvel := Lp X 2 (volume : Measure X)

private theorem mem_cell_slice {R : ℝ} {v : Field} (hv : Continuous v) :
    MemLp ((cell R).indicator v) 2 volume := by
  rw [memLp_indicator_iff_restrict (compact_cell R).measurableSet,
    memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable]
  exact (hv.norm.pow 2).continuousOn.integrableOn_compact (compact_cell R)

private theorem norm_cell_slice {R : ℝ} {v : Field} (hv : Continuous v) :
    ‖(mem_cell_slice (R := R) hv).toLp _‖^2 = ∫ x in cell R, ‖v x‖^2 := by
  let z := (mem_cell_slice (R := R) hv).toLp _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  rw [← integral_indicator (compact_cell R).measurableSet]
  apply integral_congr_ae
  filter_upwards [(mem_cell_slice (R := R) hv).coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  by_cases h : x ∈ cell R <;> simp [h]

private theorem inner_cell_test {R : ℝ} {v φ : Field} (hv : Continuous v) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) (sub : tsupport φ ⊆ cell R) :
    inner ℝ ((mem_cell_slice (R := R) hv).toLp _) ((hφ.continuous.memLp_of_hasCompactSupport kφ).toLp φ) =
      velocityPair v φ := by
  rw [L2.inner_def]
  let g (i : Fin 2) (x : X) := v x i * φ x i
  have int (i : Fin 2) : Integrable (g i) := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact ((L.continuous.comp hv).mul (L.continuous.comp hφ.continuous)).integrable_of_hasCompactSupport
      (kφ.comp_left (g := L) (map_zero L)).mul_left
  change _ = ∑ i, ∫ x, g i x
  rw [← integral_finsetSum _ (fun i _ => int i)]
  apply integral_congr_ae
  filter_upwards [(mem_cell_slice (R := R) hv).coeFn_toLp,
    (hφ.continuous.memLp_of_hasCompactSupport kφ (p := 2) (μ := volume)).coeFn_toLp] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ cell R
  · simp [Set.indicator_of_mem h,PiLp.inner_apply,g,mul_comm]
  · have hz := image_eq_zero_of_notMem_tsupport (fun hm => h (sub hm))
    simp [h,hz,g]


private theorem compact_gradient {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (Euclidean.gradient ψ) ∧ HasCompactSupport (Euclidean.gradient ψ) := by
  constructor
  · apply (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp
    exact contDiff_pi.mpr fun i => (hψ.fderiv_right (by simp)).clm_apply (contDiff_const (c := Euclidean.basis i))
  · exact (kψ.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : X →L[ℝ] ℝ => WithLp.toLp 2 (fun i : Fin 2 => L (Euclidean.basis i))) rfl

private theorem laplacian_slices {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2)
    {u : ℝ → Physical.Velocity 2} {p : ℝ → Periodic.Pressure 2}
    (front : ∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T)
    {f : Ultrafilter ℕ} (rad : Tendsto (fun n : ℕ => (n:ℝ)+1) f atTop)
    {U : Ici (0:ℝ) → Hvel}
    (measure : ∀ (t : Ici (0:ℝ)) (φ : Field), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n : ℕ => velocityPair (squareVelocity (n+1 : ℝ) (u (n+1 : ℝ)) t) φ)
        f (𝓝 (∫ x, inner ℝ (U t x) (φ x)))) :
    ∃ D : Ici (0:ℝ) → Hvel,
      (∀ T ≥ 0, ∃ B : ℝ, ∀ t : Ici (0:ℝ), t.val ≤ T → ‖D t‖ ≤ B) ∧
      ∀ t (φ : Field), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, inner ℝ (D t x) (φ x)) = ∫ x, inner ℝ (U t x) (Euclidean.laplacian φ x) := by
  let r (n : ℕ) := (n:ℝ)+1
  let v (n : ℕ) (t : Ici (0:ℝ)) := squareVelocity (r n) (u (r n)) t
  have sm (n : ℕ) (t : Ici (0:ℝ)) := (slices (R := r n) (front (r n)) t.property).1
  have cl (n : ℕ) (t : Ici (0:ℝ)) : Continuous (Euclidean.laplacian (v n t)) := by
    apply ContDiff.continuous (n := (∞ : ℕ∞ω)) (𝕜 := ℝ)
    apply ContDiff.sum
    intro i _
    exact (planarD_smooth (planarD_smooth (sm n t) i) i)
  let L (n : ℕ) (t : Ici (0:ℝ)) := (mem_cell_slice (R := r n) (cl n t)).toLp _
  have bound (T : ℝ) (hT : 0 ≤ T) : ∃ B : ℝ, ∀ t : Ici (0:ℝ), t.val ≤ T → ∀ n, ‖L n t‖ ≤ B := by
    obtain ⟨B,hB⟩ := square_laplacian_window_bound hν a T hT
    refine ⟨Real.sqrt B,?_⟩
    intro t ht n
    exact Real.le_sqrt_of_sq_le ((norm_cell_slice (R := r n) (cl n t)).le.trans
      (hB _ (by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]) (front _) _ ⟨t.property,ht⟩))
  have weak (t : Ici (0:ℝ)) : ∃ z : Hvel, ∀ y : Hvel,
      Tendsto (fun n => inner ℝ (L n t) y) f (𝓝 (inner ℝ z y)) := by
    obtain ⟨B,b⟩ := bound t t.property
    obtain ⟨z,_,hz⟩ := PlanarLaplacianLimit.weak_slice (f := f) (fun n => L n t) B (b t le_rfl)
    exact ⟨z,hz⟩
  choose D wk using weak
  refine ⟨D,?_,?_⟩
  · intro T hT
    obtain ⟨B,b⟩ := bound T hT
    refine ⟨max B 0,?_⟩
    intro t ht
    have H := le_of_tendsto (wk t (D t)) (Eventually.of_forall (fun n =>
      (real_inner_le_norm (L n t) (D t)).trans (mul_le_mul_of_nonneg_right
        ((b t ht n).trans (le_max_left B 0)) (norm_nonneg _))))
    rw [real_inner_self_eq_norm_sq] at H
    rcases (norm_nonneg (D t)).eq_or_lt with hz|hz
    · rw [← hz]; exact le_max_right _ _
    · rw [pow_two] at H
      exact le_of_mul_le_mul_right H hz
  · intro t φ hφ kφ
    let z := (hφ.continuous.memLp_of_hasCompactSupport kφ (p := 2) (μ := volume)).toLp φ
    have eq : inner ℝ (D t) z = ∫ x, inner ℝ (D t x) (φ x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hφ.continuous.memLp_of_hasCompactSupport kφ (p := 2) (μ := volume)).coeFn_toLp] with x hx
      rw [show z x = φ x from hx]
    rw [← eq]
    obtain ⟨cψ,kψ⟩ := TimeLimit.laplacian_test hφ kφ
    apply tendsto_nhds_unique (wk t z)
    apply (measure t _ cψ kψ).congr'
    obtain ⟨A,_,hA⟩ := contains_compact kφ
    filter_upwards [rad (eventually_ge_atTop A)] with n hn
    change velocityPair (v n t) (Euclidean.laplacian φ) = inner ℝ (L n t) z
    exact ((inner_cell_test (cl n t) hφ kφ (hA _ hn)).trans (laplacian_pair (sm n t) hφ kφ)).symm

set_option maxHeartbeats 800000 in
/-- A common filter of expanding radii gives a whole-space L² velocity at
every nonnegative time, with local strong L² velocity and L¹ tensor convergence.
Its spatial Laplacian belongs to L² on spacetime and has a spatial L² representative at every time, uniformly bounded on finite windows. It is distributionally solenoidal, has the prescribed
initial trace, and its compact solenoidal measurements are Lipschitz in time. -/
theorem expanding_square_weak_velocity {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ (u : ℝ → Physical.Velocity 2) (p : ℝ → Periodic.Pressure 2) (U : Ici (0:ℝ) → Lp X 2 volume)
      (E : ℝ) (f : Ultrafilter ℕ), (f : Filter ℕ) ≤ atTop ∧
      (∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T) ∧
      (∀ t, ‖U t‖ ≤ Real.sqrt E) ∧
      (∀ (t : Ici (0:ℝ)) (z : Lp X 2 volume), Tendsto (fun n : ℕ => ∫ x in cell (n+1 : ℝ),
        inner ℝ (squareVelocity (n+1 : ℝ) (u (n+1 : ℝ)) t x) (z x)) f (𝓝 (inner ℝ (U t) z))) ∧
      (∀ (t : Ici (0:ℝ)) (K : Set X), IsCompact K →
        let V (n : ℕ) := squareVelocity (n+1 : ℝ) (u (n+1 : ℝ)) t
        Tendsto (fun n => ∫ x in K, ‖V n x - U t x‖^2) f (𝓝 0) ∧
        ∀ i j : Fin 2, Tendsto (fun n => ∫ x in K, |V n x i * V n x j - U t x i * U t x j|) f (𝓝 0)) ∧
      (∀ (t : Ici (0:ℝ)) (K : Set X), IsCompact K →
        let V (k : ℕ × Ici (0:ℝ)) := squareVelocity (k.1+1 : ℝ) (u (k.1+1 : ℝ)) k.2
        let q := (f : Filter ℕ) ×ˢ 𝓝 t
        Tendsto (fun k => ∫ x in K, ‖V k x - U t x‖^2) q (𝓝 0) ∧
        ∀ i j : Fin 2, Tendsto (fun k => ∫ x in K, |V k x i * V k x j - U t x i * U t x j|) q (𝓝 0)) ∧
      (∀ (s t : Ici (0:ℝ)), s < t → ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ x, Euclidean.divergence φ x = 0) →
        (∫ x, inner ℝ (U t x) (φ x)) - (∫ x, inner ℝ (U s x) (φ x)) =
          ∫ r in s.val..t.val, momentumRate ν (fun x => U ⟨max r 0,le_max_right r 0⟩ x) φ) ∧
      (∃ (B : ℝ) (W : Lp X 2 (volume : Measure (ℝ × X))), ‖W‖^2 ≤ B ∧
        (∀ R ≥ 1, ∀ T ≥ 0, (∫ t in 0..T, ∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R (u R) t) x‖^2) ≤ B) ∧
        ∀ T ≥ 0, ∀ η : ℝ → ℝ, Continuous η → tsupport η ⊆ Icc 0 T →
        ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z : ℝ × X, η z.1 * inner ℝ (W z) (φ z.2)) =
          ∫ t in 0..T, η t * ∫ x, inner ℝ (U ⟨max t 0,le_max_right t 0⟩ x) (Euclidean.laplacian φ x)) ∧
      (∃ D : Ici (0:ℝ) → Lp X 2 volume,
        (∀ T ≥ 0, ∃ B : ℝ, ∀ t : Ici (0:ℝ), t.val ≤ T → ‖D t‖ ≤ B) ∧
        ∀ t (φ : Field), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ x, inner ℝ (D t x) (φ x)) = ∫ x, inner ℝ (U t x) (Euclidean.laplacian φ x)) ∧
      (∀ (t : Ici (0:ℝ)) (ψ : X → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ x, inner ℝ (U t x) (Euclidean.gradient ψ x)) = 0) ∧
      (∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, inner ℝ (U ⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩ x) (φ x)) = velocityPair a.value φ) ∧
      ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, Euclidean.divergence φ x = 0) →
        ∃ B : ℝ≥0, LipschitzWith B (fun t => ∫ x, inner ℝ (U t x) (φ x)) := by
  obtain ⟨u,p,E,front,lim,energy,tests⟩ := expanding_square_test_bounds hν a
  let f := Ultrafilter.of (atTop : Filter ℕ)
  let r (n : ℕ) := (n:ℝ)+1
  let v (n : ℕ) (t : Ici (0:ℝ)) := squareVelocity (r n) (u (r n)) t
  have rad : Tendsto r f atTop := (tendsto_atTop_mono
    (fun (n : ℕ) => show (n:ℝ) ≤ r n by dsimp [r]; linarith) tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)
  have sm (n : ℕ) (t : Ici (0:ℝ)) : ContDiff ℝ ∞ (v n t) := (slices (R := r n) (front _) t.property).1
  let cut (t : Ici (0:ℝ)) (n : ℕ) : Hvel := (mem_cell_slice (R := r n) (sm n t).continuous).toLp _
  have bound (t : Ici (0:ℝ)) (n : ℕ) : ‖cut t n‖ ≤ Real.sqrt E := by
    have h := energy (r n) (by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]) t t.property
    have pos : 0 ≤ ∫ x in cell (r n), gradientSquare (v n t) x :=
      integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have H := (le_add_of_nonneg_right pos).trans h
    apply Real.le_sqrt_of_sq_le
    exact (norm_cell_slice (R := r n) (sm n t).continuous).le.trans H
  choose U hU hlim using fun t => PlanarLaplacianLimit.weak_slice (f := f) (cut t) _ (bound t)
  have sliceTest {ι : Type} {q : Filter ι} (index : ι → ℕ) (time : ι → Ici (0:ℝ))
      (rr : Tendsto (fun k => r (index k)) q atTop) {W : Hvel}
      (wk : ∀ z : Hvel, Tendsto (fun k => inner ℝ (cut (time k) (index k)) z) q (𝓝 (inner ℝ W z))) (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) :
      Tendsto (fun k => velocityPair (v (index k) (time k)) φ) q (𝓝 (∫ x, inner ℝ (W x) (φ x))) := by
    let z := (hφ.continuous.memLp_of_hasCompactSupport kφ (p := 2) (μ := volume)).toLp φ
    have eq : inner ℝ W z = ∫ x, inner ℝ (W x) (φ x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hφ.continuous.memLp_of_hasCompactSupport kφ (p := 2) (μ := volume)).coeFn_toLp] with x hx
      rw [show z x = φ x from hx]
    rw [← eq]
    apply (wk z).congr'
    obtain ⟨A,_,hA⟩ := contains_compact kφ
    filter_upwards [rr (eventually_ge_atTop A)] with k hn
    exact inner_cell_test (sm (index k) (time k)).continuous hφ kφ (hA _ hn)
  have measurement (t : Ici (0:ℝ)) := sliceTest id (fun _ => t) rad (hlim t)
  have divLimit (t : Ici (0:ℝ)) (ψ : X → ℝ) (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ) :
      (∫ x, inner ℝ (U t x) (Euclidean.gradient ψ x)) = 0 := by
    obtain ⟨cg,kg⟩ := compact_gradient hψ kψ
    apply tendsto_nhds_unique (measurement t _ cg kg)
    have hz (n : ℕ) := solenoidal_gradient_test (sm n t)
      (fun x => (square_physical_equation (R := r n) (front _) t.property x).1) hψ kψ
    simpa only [hz] using (tendsto_const_nhds (x := (0:ℝ)) (f := (f : Filter ℕ)))
  let J := ℕ × Ici (0:ℝ)
  let flow (k : J) := cut k.2 k.1
  let phys (k : J) := v k.1 k.2
  have joint (t : Ici (0:ℝ)) (z : Hvel) : Tendsto (fun k : J => inner ℝ (flow k) z)
      ((f : Filter ℕ) ×ˢ 𝓝 t) (𝓝 (inner ℝ (U t) z)) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro q hq
    have fst : Tendsto (Prod.fst : J → ℕ) q f := tendsto_fst.mono_left hq
    have snd : Tendsto (Prod.snd : J → Ici (0:ℝ)) q (𝓝 t) := tendsto_snd.mono_left hq
    have rr := rad.comp fst
    obtain ⟨W,_,wk⟩ := PlanarLaplacianLimit.weak_slice (f := q) flow _ (fun k => bound k.2 k.1)
    have wt := sliceTest Prod.fst Prod.snd rr wk
    have eq : W = U t := by
      refine PlanarTests.eq_of_solenoidal_tests ?_ (divLimit t) ?_
      · intro ψ smψ kψ
        obtain ⟨cg,kg⟩ := compact_gradient smψ kψ
        apply tendsto_nhds_unique (wt _ cg kg)
        apply tendsto_const_nhds.congr
        intro k
        exact (solenoidal_gradient_test (sm k.1 k.2)
          (fun x => (square_physical_equation (R := r k.1) (front _) k.2.property x).1) smψ kψ).symm
      · intro φ hφ kφ dφ
        obtain ⟨A,B,H⟩ := tests φ hφ kφ dφ
        let F (k : J) := velocityPair (phys k) φ
        let G (k : J) := velocityPair (v k.1 t) φ
        have bd : ∀ᶠ k in (q : Filter J), dist (F k) (G k) ≤ (B:ℝ)*dist k.2.val t.val := by
          filter_upwards [rr (eventually_ge_atTop A)] with k hk
          exact (H _ hk).2.dist_le_mul _ k.2.property _ t.property
        have ds : Tendsto (fun k : J => dist (F k) (G k)) q (𝓝 0) := by
          apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) bd
          simpa using (((continuous_subtype_val.tendsto t).comp snd).dist (tendsto_const_nhds (x := t.val))).const_mul (B:ℝ)
        have g := (measurement t φ hφ kφ).comp fst
        have ds' := (wt φ hφ kφ).dist g
        exact dist_eq_zero.mp (tendsto_nhds_unique ds' ds)
    simpa only [eq] using wk z
  have localized (t : Ici (0:ℝ)) (K : Set X) (hK : IsCompact K) :
      let q := (f : Filter ℕ) ×ˢ 𝓝 t
      (∀ᶠ k in q, ∀ᵐ x ∂volume.restrict K, flow k x = phys k x) ∧
      Tendsto (fun k : J => PlanarCompactness.restrictLp hK.measurableSet (flow k)) q
        (𝓝 (PlanarCompactness.restrictLp hK.measurableSet (U t))) := by
    let q := (f : Filter ℕ) ×ˢ 𝓝 t
    have fst : Tendsto (Prod.fst : J → ℕ) q f := tendsto_fst
    have rr := rad.comp fst
    have agree (S : Set X) (hS : IsCompact S) :
        ∀ᶠ k in q, ∀ᵐ x ∂volume.restrict S, flow k x = phys k x := by
      obtain ⟨A,_,hA⟩ := contains_compact hS
      filter_upwards [rr (eventually_ge_atTop A)] with k hn
      have eq : ∀ᵐ x ∂volume.restrict S, flow k x = (cell (r k.1)).indicator (phys k) x :=
        ae_restrict_of_ae ((mem_cell_slice (R := r k.1) (sm k.1 k.2).continuous).coeFn_toLp)
      filter_upwards [eq,ae_restrict_mem (μ := volume) hS.measurableSet] with x hx hSx
      exact hx.trans (Set.indicator_of_mem (hA _ hn hSx) _)
    obtain ⟨A,hA⟩ := compact_shift (fun R t ht => (slices (R := R) (front R) ht).1) energy K hK
    have shift : ∀ᶠ k in q, ∀ h : X, ‖h‖ ≤ 1 →
        (∫ x in K, ‖phys k (x+h)-phys k x‖^2) ≤ ‖h‖^2*(max E 0) := by
      filter_upwards [rr (eventually_ge_atTop A)] with k hn
      intro h hh
      exact (hA _ hn k.2 k.2.property h hh).trans (mul_le_mul_of_nonneg_left (le_max_left E 0) (sq_nonneg _))
    haveI : q.NeBot := inferInstanceAs (((f : Filter ℕ) ×ˢ 𝓝 t).NeBot)
    have loc := PlanarCompactness.local_strong_of_translations (l := q) (w := flow) (v := phys) (U := U t)
      (K := K) (E := max E 0) (fun k => (sm k.1 k.2).continuous) (joint t) agree hK (le_max_right E 0) shift
    exact ⟨agree K hK,loc⟩
  have strong (t : Ici (0:ℝ)) (K : Set X) (hK : IsCompact K) :
      let q := (f : Filter ℕ) ×ˢ 𝓝 t
      Tendsto (fun k : J => ∫ x in K, ‖phys k x - U t x‖^2) q (𝓝 0) ∧
      ∀ i j : Fin 2, Tendsto (fun k : J => ∫ x in K, |phys k x i * phys k x j - U t x i * U t x j|) q (𝓝 0) := by
    let q := (f : Filter ℕ) ×ˢ 𝓝 t
    obtain ⟨agree,loc⟩ := localized t K hK
    exact PlanarCompactness.local_errors_of_strong (l := q) (w := flow) (v := phys) (U := U t)
      hK.measurableSet loc agree
  refine ⟨u,p,U,E,f,Ultrafilter.of_le _,front,hU,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t z
    apply (hlim t z).congr
    intro n
    rw [L2.inner_def,← integral_indicator (compact_cell _).measurableSet]
    apply integral_congr_ae
    filter_upwards [(mem_cell_slice (R := r n) (sm n t).continuous).coeFn_toLp] with x hx
    rw [show cut t n x = _ from hx]
    by_cases h : x ∈ cell (r n) <;> simp [r,v] at h ⊢ <;> simp [h]
  · intro t K hK
    have fixed : Tendsto (fun n : ℕ => (n,t)) (f : Filter ℕ) ((f : Filter ℕ) ×ˢ 𝓝 t) :=
      tendsto_id.prodMk tendsto_const_nhds
    let Z (k : J) := ∫ x in K, ‖phys k x - U t x‖^2
    let A (i j : Fin 2) (k : J) := ∫ x in K, |phys k x i * phys k x j - U t x i * U t x j|
    have L : Tendsto Z ((f : Filter ℕ) ×ˢ 𝓝 t) (𝓝 0) := (strong t K hK).1
    have Q (i j : Fin 2) : Tendsto (A i j) ((f : Filter ℕ) ×ˢ 𝓝 t) (𝓝 0) := (strong t K hK).2 i j
    change Tendsto (Z ∘ (fun n : ℕ => (n,t))) (f : Filter ℕ) (𝓝 0) ∧
      ∀ i j, Tendsto (A i j ∘ (fun n : ℕ => (n,t))) (f : Filter ℕ) (𝓝 0)
    exact ⟨L.comp fixed,fun i j => (Q i j).comp fixed⟩
  · exact strong
  · intro s t hst φ hφ kφ dφ
    let time (y : ℝ) : Ici (0:ℝ) := ⟨max y 0,le_max_right y 0⟩
    have ct : Continuous time := (continuous_id.max continuous_const).subtype_mk _
    let F (n : ℕ) (y : ℝ) := momentumRate ν (squareVelocity (r n) (u (r n)) y) φ
    let G (y : ℝ) := momentumRate ν (fun x => U (time y) x) φ
    have inc (n : ℕ) := tested_increment (R := r n) (front (r n)) s.property (show s.val < t.val from hst) hφ kφ dφ
    have limInt : Tendsto (fun n => ∫ y in s.val..t.val, F n y) f (𝓝 (∫ y in s.val..t.val, G y)) := by
      apply TimeLimit.interval_integral_of_joint (Eventually.of_forall (fun n => (inc n).1))
      intro y hy
      let S := uIcc s.val t.val
      have pos (b : ℝ) (hb : b ∈ S) : 0 ≤ b := by
        have hb' : b ∈ Icc s.val t.val := by simpa only [S,uIcc_of_le (show s.val ≤ t.val from hst.le)] using hb
        exact s.property.trans hb'.1
      obtain ⟨agree,loc⟩ := localized (time y) _ kφ
      have rate := TimeLimit.tendsto_rate (q := (f : Filter ℕ) ×ˢ 𝓝 (time y)) (w := flow) (V := phys)
        (U := U (time y)) ν hφ kφ agree loc
      let q := (f : Filter ℕ) ×ˢ 𝓝[S] y
      have snd : Tendsto (Prod.snd : ℕ × ℝ → ℝ) q (𝓝[S] y) := tendsto_snd
      have lift : Tendsto (fun p : ℕ × ℝ => (p.1,time p.2)) q ((f : Filter ℕ) ×ˢ 𝓝 (time y)) :=
        tendsto_fst.prodMk ((ct.continuousWithinAt.tendsto).comp snd)
      apply (rate.comp lift).congr'
      filter_upwards [snd self_mem_nhdsWithin] with z hz
      change momentumRate ν (squareVelocity (r z.1) (u (r z.1)) (max z.2 0)) φ = _
      rw [max_eq_left (pos _ hz)]
    have ends := (measurement t φ hφ kφ).sub (measurement s φ hφ kφ)
    apply tendsto_nhds_unique ends
    exact limInt.congr (fun n => (inc n).2.symm)
  · obtain ⟨B,hB⟩ := PlanarLaplacianLimit.global_laplacian hν a
    refine ⟨B,hB front (Ultrafilter.of_le _) ?_ ?_⟩
    · intro K hK
      obtain ⟨A,_,hA⟩ := contains_compact hK
      filter_upwards [rad (eventually_ge_atTop A)] with n hn
      exact hA (r n) hn
    · intro t φ hφ kφ
      exact sliceTest Prod.fst Prod.snd (rad.comp tendsto_fst) (joint t) φ hφ kφ
  · exact laplacian_slices hν a front rad measurement
  · exact divLimit
  · intro φ hφ kφ
    apply tendsto_nhds_unique (measurement ⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩ φ hφ kφ)
    exact (velocityPair_tendsto_locallyUniformly lim (fun R =>
      (slices (R := R) (front R) (le_rfl : 0 ≤ (0:ℝ))).1.continuous)
      (a.value.smooth ⊤).continuous hφ kφ).comp rad
  · intro φ hφ kφ dφ
    obtain ⟨A,B,H⟩ := tests φ hφ kφ dφ
    refine ⟨B,LipschitzWith.of_dist_le_mul ?_⟩
    intro t s
    apply le_of_tendsto ((measurement t φ hφ kφ).dist (measurement s φ hφ kφ))
    filter_upwards [rad (eventually_ge_atTop A)] with n hn
    exact (H (r n) hn).2.dist_le_mul _ t.property _ s.property

#print axioms expanding_square_weak_velocity
/-- A spatial component bound survives convergence in local L². The null set
can depend on the time slice. -/
private theorem component_bound_of_local_L2 {f : Filter ℕ} [f.NeBot]
    {v : ℕ → Field} {U : Lp X 2 volume} {C : ℝ}
    (hv : ∀ n, Continuous (v n)) (i : Fin 2) (hb : ∀ n x, |v n x i| ≤ C)
    (loc : ∀ K : Set X, IsCompact K →
      Tendsto (fun n => ∫ x in K, ‖v n x - U x‖^2) f (𝓝 0)) :
    ∀ᵐ x ∂volume, |U x i| ≤ C := by
  let excess (x : X) := (max (|U x i| - C) 0)^2
  have pos (x : X) : 0 ≤ excess x := sq_nonneg _
  have bound (n : ℕ) (x : X) : excess x ≤ ‖v n x - U x‖^2 := by
    apply pow_le_pow_left₀ (le_max_right _ _) _ 2
    apply max_le _ (norm_nonneg _)
    have coord : |v n x i - U x i| ≤ ‖v n x - U x‖ := by
      simpa using PiLp.norm_apply_le (v n x - U x) i
    have triangle := abs_add_le (v n x i) (U x i - v n x i)
    rw [add_sub_cancel,abs_sub_comm (U x i)] at triangle
    linarith [hb n x]
  have balls (m : ℕ) : ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0:X) (m:ℝ) → |U x i| ≤ C := by
    let K := Metric.closedBall (0:X) (m:ℝ)
    have kK : IsCompact K := isCompact_closedBall _ _
    have difference (n : ℕ) : IntegrableOn (fun x => ‖v n x - U x‖^2) K := by
      have vn : MemLp (v n) 2 (volume.restrict K) :=
        (memLp_two_iff_integrable_sq_norm (hv n).aestronglyMeasurable).mpr
          (((hv n).norm.pow 2).continuousOn.integrableOn_compact kK)
      have un := (Lp.memLp U).mono_measure (Measure.restrict_le_self (s := K))
      exact (memLp_two_iff_integrable_sq_norm (vn.sub un).aestronglyMeasurable).mp (vn.sub un)
    have meas : AEStronglyMeasurable excess (volume.restrict K) := by
      have comp := (show X →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).continuous.comp_aestronglyMeasurable
        ((Lp.memLp U).aestronglyMeasurable.mono_measure (Measure.restrict_le_self (s := K)))
      exact ((comp.norm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const).pow 2
    have ie : IntegrableOn excess K := (difference 0).mono' meas (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pos x)]
      exact bound 0 x)
    have small : (∫ x in K, excess x) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (loc K kK)
      (Eventually.of_forall fun n => integral_mono ie (difference n) (bound n))
    have zero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall pos) ie).mp
      (le_antisymm small (integral_nonneg pos))
    apply (ae_restrict_iff' kK.measurableSet).mp
    filter_upwards [zero] with x hx
    change (max (|U x i| - C) 0)^2 = 0 at hx
    nlinarith [le_max_left (|U x i| - C) 0, le_max_right (|U x i| - C) 0]
  filter_upwards [ae_all_iff.mpr balls] with x hx
  obtain ⟨m,hm⟩ := exists_nat_ge ‖x‖
  exact hx m (by simpa [Metric.mem_closedBall] using hm)

/-- Every velocity limit of the expanding-square approximants in local L²
has an essential component bound uniform on each closed time window. -/
theorem weak_velocity_window_sup {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2)
    {u : ℝ → Physical.Velocity 2} {p : ℝ → Periodic.Pressure 2}
    (front : ∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T)
    {U : Ici (0:ℝ) → Lp X 2 volume} {f : Filter ℕ} [f.NeBot]
    (loc : ∀ (t : Ici (0:ℝ)) (K : Set X), IsCompact K →
      Tendsto (fun n : ℕ => ∫ x in K, ‖squareVelocity (n+1 : ℝ) (u (n+1 : ℝ)) t x - U t x‖^2) f (𝓝 0)) :
    ∀ H ≥ 0, ∃ C : ℝ, ∀ t : Ici (0:ℝ), t.val ≤ H → ∀ i : Fin 2,
      ∀ᵐ x ∂volume, |U t x i| ≤ C := by
  intro H hH
  obtain ⟨B,hB⟩ := square_fourier_window_sup hν a H hH
  refine ⟨Real.sqrt B,?_⟩
  intro t ht i
  apply component_bound_of_local_L2 (f := f) (C := Real.sqrt B)
    (fun n : ℕ => (slices (R := (n:ℝ)+1) (front _) t.property).1.continuous) i _ (loc t)
  intro n x
  have hn : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact Real.le_sqrt_of_sq_le ((hB _ hn (front _) t ⟨t.property,ht⟩ i).2.2 x)

#print axioms weak_velocity_window_sup

/-- For the whole-plane velocity solving the weak momentum equation, the
quadratic stress lies in spatial L² at each time with a uniform finite-window
bound on its squared norm. -/
theorem expanding_square_weak_stress {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ U : Ici (0:ℝ) → Lp X 2 volume,
      (∀ H ≥ 0, ∃ C B : ℝ, ∀ t : Ici (0:ℝ), t.val ≤ H → ∀ i j : Fin 2,
        (∀ᵐ x ∂volume, |U t x i| ≤ C) ∧
        MemLp (fun x => U t x i * U t x j) 2 volume ∧
        (∫ x, (U t x i * U t x j)^2) ≤ B) ∧
      (∀ (t : Ici (0:ℝ)) (ψ : X → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ x, inner ℝ (U t x) (Euclidean.gradient ψ x)) = 0) ∧
      (∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, inner ℝ (U ⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩ x) (φ x)) = velocityPair a.value φ) ∧
      ∀ (s t : Ici (0:ℝ)), s < t → ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ x, Euclidean.divergence φ x = 0) →
        (∫ x, inner ℝ (U t x) (φ x)) - (∫ x, inner ℝ (U s x) (φ x)) =
          ∫ r in s.val..t.val, momentumRate ν (fun x => U ⟨max r 0,le_max_right r 0⟩ x) φ := by
  obtain ⟨u,p,U,E,f,_,front,en,_,loc,_,mom,_,_,div,init,_⟩ := expanding_square_weak_velocity hν a
  refine ⟨U,?_,div,init,mom⟩
  intro H hH
  obtain ⟨C,hC⟩ := weak_velocity_window_sup hν a front
    (f := (f : Filter ℕ)) (fun t K hK => (loc t K hK).1) H hH
  refine ⟨C,C^2*(Real.sqrt E)^2,?_⟩
  intro t ht i j
  let V := U t
  have coord (l : Fin 2) := (show X →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 2 => ℝ) l).continuous
    |>.comp_aestronglyMeasurable (Lp.memLp V).aestronglyMeasurable
  have scalar : AEStronglyMeasurable (fun x => V x i * V x j) volume := (coord i).mul (coord j)
  have vel := (memLp_two_iff_integrable_sq_norm (Lp.memLp V).aestronglyMeasurable).mp (Lp.memLp V)
  have point : ∀ᵐ x ∂volume, (V x i * V x j)^2 ≤ C^2 * ‖V x‖^2 := by
    filter_upwards [hC t ht i] with x hx
    have right : |V x j| ≤ ‖V x‖ := by simpa using PiLp.norm_apply_le (V x) j
    rw [mul_pow,← sq_abs (V x i),← sq_abs (V x j)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 2) (pow_le_pow_left₀ (abs_nonneg _) right 2)
      (sq_nonneg _) (sq_nonneg _)
  have prodInt : Integrable (fun x => (V x i * V x j)^2) volume :=
    (vel.const_mul (C^2)).mono' (scalar.pow 2) (point.mono fun x hx => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (V x i * V x j))] using hx)
  refine ⟨hC t ht i,memLp_two_iff_integrable_sq scalar |>.mpr prodInt,?_⟩
  calc
    (∫ x, (V x i * V x j)^2) ≤ ∫ x, C^2 * ‖V x‖^2 := integral_mono_ae prodInt (vel.const_mul _) point
    _ = C^2*‖V‖^2 := by simp only [integral_const_mul,← real_inner_self_eq_norm_sq,L2.inner_def]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (en t) 2) (sq_nonneg _)

#print axioms expanding_square_weak_stress

end D1Transfer.PlanarLimit
