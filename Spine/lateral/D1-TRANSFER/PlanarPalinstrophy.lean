import PlanarFourierControl
import PlanarInitialDerivatives

namespace D1Transfer.PlanarSquares
open ModifiedNSE MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

private abbrev X := Euclidean.Space 2
private abbrev Vel := Physical.Velocity 2
private noncomputable abbrev w := planarPeriodicVort
private noncomputable abbrev V := planarPeriodicComp
private noncomputable abbrev d := @planarD ℝ _ _
private noncomputable abbrev lap := @planarLap ℝ _ _
private noncomputable abbrev k := 2 * Real.pi
private noncomputable abbrev rhs (ν : ℝ) (u : Vel) (t : ℝ) (x : X) :=
  ν * lap (w u t) x - V u 0 t x * d 0 (w u t) x - V u 1 t x * d 1 (w u t) x
private noncomputable def pal (u : Vel) (t : ℝ) :=
  planarCellIntegral (fun x => (d 0 (w u t) x)^2 + (d 1 (w u t) x)^2)
private noncomputable def rate (ν : ℝ) (u : Vel) (t : ℝ) :=
  planarCellIntegral (fun x => -2 * (lap (w u t) x * rhs ν u t x))

private theorem slab {ν T : ℝ} {a : Physical.Field 2} {u : Vel} {p : Periodic.Pressure 2}
    (fr : Periodic.ClassicalOn ν a u p T) {J : Set ℝ} (hj : UniqueDiffOn ℝ J) (sub : J ⊆ Ico 0 T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => w u z.1 z.2) (J ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => lap (w u z.1) z.2) (J ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => rhs ν u z.1 z.2) (J ×ˢ univ) := by
  have sv (i : Fin 2) : ContDiffOn ℝ ∞ (fun z : ℝ × X => V u i z.1 z.2) (J ×ˢ univ) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (fr.smooth_velocity.mono (prod_mono_left sub))
  have sw : ContDiffOn ℝ ∞ (fun z : ℝ × X => w u z.1 z.2) (J ×ˢ univ) :=
    (planar_spatial_derivative_on_slab hj (sv 1) 0).sub (planar_spatial_derivative_on_slab hj (sv 0) 1)
  have sd (i : Fin 2) := planar_spatial_derivative_on_slab hj sw i
  have sl : ContDiffOn ℝ ∞ (fun z : ℝ × X => lap (w u z.1) z.2) (J ×ˢ univ) :=
    (planar_spatial_derivative_on_slab hj (sd 0) 0).add (planar_spatial_derivative_on_slab hj (sd 1) 1)
  exact ⟨sw,sl,(((contDiffOn_const (c := ν)).mul sl).sub ((sv 0).mul (sd 0))).sub ((sv 1).mul (sd 1))⟩

private theorem pull {J : Set ℝ} {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f (J ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f (z.1,planarPoint z.2.1 z.2.2)) (J ×ˢ univ) :=
  hf.continuousOn.comp (continuous_fst.prodMk (planarPoint_continuous.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1,trivial⟩)

private theorem pal_cont {ν T H : ℝ} {a : Physical.Field 2} {u : Vel} {p : Periodic.Pressure 2}
    (fr : Periodic.ClassicalOn ν a u p T) (hh : 0 < H) (hT : H < T) :
    ContinuousOn (pal u) (Icc 0 H) ∧ ContinuousOn (rate ν u) (Icc 0 H) := by
  have hj := uniqueDiffOn_Icc hh
  obtain ⟨sw,sl,sr⟩ := slab fr hj (Icc_subset_Ico_right hT)
  have hd (j : Fin 2) := pull (planar_spatial_derivative_on_slab hj sw j)
  exact ⟨planar_square_integral_continuousOn _ (((hd 0).pow 2).add ((hd 1).pow 2)),
    planar_square_integral_continuousOn _ (continuousOn_const.mul ((pull sl).mul (pull sr)))⟩

private theorem pal_deriv {ν T t : ℝ} {a : Physical.Field 2} {u : Vel} {p : Periodic.Pressure 2}
    (fr : Periodic.ClassicalOn ν a u p T) (ht : 0 < t) (hT : t < T) :
    HasDerivAt (pal u) (rate ν u t) t := by
  let I := Ioo (0:ℝ) T
  have op : IsOpen I := isOpen_Ioo
  have jt : t ∈ I := ⟨ht,hT⟩
  have sub : I ⊆ Ico 0 T := Ioo_subset_Ico_self
  have hj := op.uniqueDiffOn (𝕜 := ℝ)
  obtain ⟨sw,sl,sr⟩ := slab fr hj sub
  have sd (j : Fin 2) := planar_spatial_derivative_on_slab hj sw j
  have rd (j : Fin 2) := planar_spatial_derivative_on_slab hj sr j
  have slice {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) :
      ContDiff ℝ ∞ (fun x => f (t,x)) := contDiffOn_univ.mp
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨jt,trivial⟩))
  have mult (s : ℝ) (hs : s ∈ I) (j : Fin 2) (x : X) : HasDerivAt (fun r => d j (w u r) x)
      (d j (rhs ν u s) x) s := by
    have eq : (fun y => planarTimeD (fun z : ℝ × X => w u z.1 z.2) (s,y)) = rhs ν u s := by
      funext y
      have ha : ContDiffAt ℝ ∞ (fun z : ℝ × X => w u z.1 z.2) (s,y) := sw.contDiffAt ((op.prod isOpen_univ).mem_nhds ⟨hs,mem_univ y⟩)
      exact (planar_time_slice_hasDerivAt (ha.differentiableAt (by simp))).unique
        (planar_periodic_vorticity fr hs.1 hs.2 y)
    exact eq ▸ planar_time_space_commute op sw hs x j
  let f (s : ℝ) (j : Fin 2) (x : X) := d j (w u s) x * d j (rhs ν u s) x
  have h := planar_square_hasDerivAt_integral op jt
    (fun s z => (d 0 (w u s) (planarPoint z.1 z.2))^2 + (d 1 (w u s) (planarPoint z.1 z.2))^2)
    (fun s z => 2 * (f s 0 (planarPoint z.1 z.2) + f s 1 (planarPoint z.1 z.2)))
    (((pull (sd 0)).pow 2).add ((pull (sd 1)).pow 2))
    (continuousOn_const.mul (((pull (sd 0)).mul (pull (rd 0))).add ((pull (sd 1)).mul (pull (rd 1)))))
    (by intro s hs z; apply (((mult s hs 0 (planarPoint z.1 z.2)).pow 2).add ((mult s hs 1 (planarPoint z.1 z.2)).pow 2)).congr_deriv; dsimp [f]; ring)
  have wr (s : ℝ) (hs : s ∈ I) : PlanarPeriodic (w u s) := by
    have sm : ContDiff ℝ ∞ (fun x : X => u s (Periodic.quotientPoint x)) :=
      contDiffOn_univ.mp (fr.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨sub hs,trivial⟩))
    change PlanarPeriodic (vorticity (fun x : X => u s (Periodic.quotientPoint x)))
    rw [← curl_lift _ sm]
    exact planar_torus_pullback_periodic _
  have pr : PlanarPeriodic (rhs ν u t) := by
    have eq (x : X) : rhs ν u t x = deriv (fun s => w u s x) t :=
      (planar_periodic_vorticity fr ht hT x).deriv.symm
    constructor
    · intro y x
      change rhs ν u t (planarPoint (x+1) y) = rhs ν u t (planarPoint x y)
      rw [eq,eq]
      exact Filter.EventuallyEq.deriv_eq (by filter_upwards [op.mem_nhds jt] with s hs; exact (wr s hs).1 y x)
    · intro x y
      change rhs ν u t (planarPoint x (y+1)) = rhs ν u t (planarPoint x y)
      rw [eq,eq]
      exact Filter.EventuallyEq.deriv_eq (by filter_upwards [op.mem_nhds jt] with s hs; exact (wr s hs).2 x y)
  let g (j : Fin 2) (x : X) := d j (d j (w u t)) x * rhs ν u t x
  have cf (j : Fin 2) : Continuous (f t j) := (slice (sd j)).continuous.mul (slice (rd j)).continuous
  have cg (j : Fin 2) : Continuous (g j) :=
    (planarD_smooth (slice (sd j)) j).continuous.mul (slice sr).continuous
  have ibp (j : Fin 2) : planarCellIntegral (f t j) = -planarCellIntegral (g j) :=
    planar_periodic_integral_mul_D _ _ (slice (sd j)) (slice sr)
      ((wr t jt).D ((slice sw).differentiable (by simp)) j) pr j
  change HasDerivAt (pal u) (∫ z, 2 * (f t 0 (planarPoint z.1 z.2) + f t 1 (planarPoint z.1 z.2)) ∂planarSquareMeasure) t at h
  convert h using 1
  unfold rate planarCellIntegral
  simp only [planarLap,add_mul,integral_const_mul]
  change -2 * planarCellIntegral (fun x => g 0 x + g 1 x) = 2 * planarCellIntegral (fun x => f t 0 x + f t 1 x)
  rw [planarCellIntegral_add (cg 0) (cg 1),planarCellIntegral_add (cf 0) (cf 1),ibp,ibp]
  ring

private theorem pal_rate_le {ν T t M : ℝ} {a : Physical.Field 2} {u : Vel} {p : Periodic.Pressure 2}
    (fr : Periodic.ClassicalOn ν a u p T) (ht : t ∈ Ico 0 T)
    (bound : ∀ i x, |V u i t x|^2 ≤ M) :
    ν * rate ν u t ≤ M * pal u t := by
  obtain ⟨sw,sl,sr⟩ := slab fr (J := Ico 0 T) (uniqueDiffOn_Ico 0 T) Subset.rfl
  have slice {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ univ)) :
      Continuous (fun x => f (t,x)) := continuousOn_univ.mp
    (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht,trivial⟩))
  have sd (j : Fin 2) := slice (planar_spatial_derivative_on_slab (uniqueDiffOn_Ico 0 T) sw j)
  unfold rate pal planarCellIntegral
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (planarCellIntegral_integrable (continuous_const.mul
    (continuous_const.mul ((slice sl).mul (slice sr)))))
    (planarCellIntegral_integrable (continuous_const.mul ((sd 0).pow 2 |>.add ((sd 1).pow 2))))
  intro z
  let x := planarPoint z.1 z.2
  let a := V u 0 t x
  let b := V u 1 t x
  let p := d 0 (w u t) x
  let q := d 1 (w u t) x
  let l := lap (w u t) x
  change ν * (-2 * (l * (ν*l-a*p-b*q))) ≤ M * (p^2+q^2)
  have ha : a^2 ≤ M := by simpa [a] using bound 0 x
  have hb : b^2 ≤ M := by simpa [b] using bound 1 x
  nlinarith only [sq_nonneg (2*ν*l-a*p-b*q), sq_nonneg (a*q-b*p),
    mul_le_mul_of_nonneg_right (add_le_add ha hb) (add_nonneg (sq_nonneg p) (sq_nonneg q))]

private theorem physical_pal {ν R : ℝ} (hR : 0 < R) {a : Physical.Field 2} {u : Vel}
    {p : Periodic.Pressure 2} (fr : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u t) x‖^2) =
      (k*R)⁻¹^4 * pal u ((k*R)⁻¹^2*t) := by
  let c := (k*R)⁻¹
  let s := c^2*t
  have sm := smooth_slice fr (mul_nonneg (sq_nonneg c) ht)
  let U := squareVelocity R u
  have ss : ContDiff ℝ ∞ (U t) :=
    (contDiff_const (c := c)).smul (sm.comp ((contDiff_const (c := c)).smul contDiff_id))
  change (∫ x in cell R, ‖Euclidean.laplacian (U t) x‖^2) = _
  simp_rw [laplacian_sq_curl _ ss (fun x => (square_physical_equation fr ht x (R := R)).1)]
  have scaled := rescaled_palinstrophy hR _ sm
  apply scaled.trans
  apply congrArg (fun z : ℝ => c^4 * z)
  unfold torusPalinstrophy
  rw [← pair_integral]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro z
  have der (i : Fin 2) (x : X) : Periodic.coordinateDerivative (torusCurl (u s)) i (Periodic.quotientPoint x) =
      d i (w u s) x := by
    have sc : ContDiff ℝ ∞ (fun x : X => torusCurl (u s) (Periodic.quotientPoint x)) := by
      rw [curl_lift _ sm]
      exact (planarD_smooth ((EuclideanSpace.proj 1 : X →L[ℝ] ℝ).contDiff.comp sm) 0).sub
        (planarD_smooth ((EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff.comp sm) 1)
    rw [planar_coordinateDerivative_eq_fderiv _ _ _ (sc.differentiable (by simp) _),curl_lift _ sm]
    rfl
  change _ = (d 0 (w u s) (planarPoint z.1 z.2))^2 + (d 1 (w u s) (planarPoint z.1 z.2))^2
  rw [der,der]
  rfl

private theorem lap_component_bound (v : X → X) (sm : ContDiff ℝ ∞ v) (i : Fin 2) (x : X) :
    |Euclidean.laplacian v x i| ≤ 2 * ‖iteratedFDeriv ℝ 2 (fun y => v y i) x‖ := by
  let f (y : X) := v y i
  have sf : ContDiff ℝ ∞ f := (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp sm
  have comp {g : X → X} (sg : ContDiff ℝ ∞ g) (j : Fin 2) :
      d j (fun y => g y i) = fun y => Euclidean.spatialDerivative g j y i := by
    funext y
    exact congrArg (fun L : X →L[ℝ] ℝ => L (Euclidean.basis j))
      (((EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp y (sg.differentiable (by simp) y).hasFDerivAt).fderiv)
  have he (j : Fin 2) : d j (d j f) x = Euclidean.spatialDerivative (Euclidean.spatialDerivative v j) j x i := by
    change d j (d j (fun y => v y i)) x = _
    rw [comp sm j]
    exact congrFun (comp (g := Euclidean.spatialDerivative v j) (planarD_smooth sm j) j) x
  have h (j : Fin 2) : |d j (d j f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
    let e := Euclidean.basis j
    have dn := ((sf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt
    have id : d j (d j f) x = iteratedFDeriv ℝ 2 f x (fun _ => e) := by
      rw [iteratedFDeriv_two_apply]
      have eq := congrArg (fun L : X →L[ℝ] ℝ => L e)
        (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x dn).fderiv)
      exact eq
    rw [id,← Real.norm_eq_abs]
    simpa [e,Euclidean.basis,EuclideanSpace.single,PiLp.norm_single] using
      (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ => e)
  simp only [Euclidean.laplacian,Fin.sum_univ_two,PiLp.add_apply]
  change |Euclidean.spatialDerivative (Euclidean.spatialDerivative v 0) 0 x i +
    Euclidean.spatialDerivative (Euclidean.spatialDerivative v 1) 1 x i| ≤ _
  rw [← he 0,← he 1]
  exact (abs_add_le ..).trans ((add_le_add (h 0) (h 1)).trans_eq (two_mul _).symm)

set_option maxHeartbeats 800000 in
private theorem initial_laplacian (a : Euclidean.Datum 2) : ∃ C : ℝ, ∀ R ≥ 1,
    (∫ x in cell R, ‖Euclidean.laplacian (physicalDatum R a) x‖^2) ≤ C := by
  choose B hB hb using fun i => square_initial_derivatives a i 2
  refine ⟨4 * ∑ i, (B i).toReal,?_⟩
  intro R hR
  let v := physicalDatum R a
  let c := (k*R)⁻¹
  have sm : ContDiff ℝ ∞ v := (contDiff_const (c := c)).smul
    ((squareDatum_admissible R a).1.comp ((contDiff_const (c := c)).smul contDiff_id))
  let F (i : Fin 2) (x : X) := ‖iteratedFDeriv ℝ 2 (fun y => v y i) x‖^2
  have cf (i : Fin 2) : Continuous (F i) :=
    ((((EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp (sm.of_le (by decide)) : ContDiff ℝ 2 _).continuous_iteratedFDeriv le_rfl).norm.pow 2)
  have ic (i : Fin 2) := (cf i).continuousOn.integrableOn_compact (μ := volume) (compact_cell R)
  have cl : Continuous (Euclidean.laplacian v) :=
    ((planarD_smooth (planarD_smooth sm 0) 0).add (planarD_smooth (planarD_smooth sm 1) 1)).continuous.congr
      (fun x => by simp [Euclidean.laplacian,Fin.sum_univ_two,Euclidean.spatialDerivative,planarD]; rfl)
  calc
    _ ≤ 4 * ∫ x in cell R, ∑ i, F i x := by
      rw [← integral_const_mul]
      apply integral_mono ((cl.norm.pow 2).continuousOn.integrableOn_compact (compact_cell R))
        ((integrable_finsetSum _ (fun i _ => ic i)).const_mul _)
      intro x
      change ‖Euclidean.laplacian v x‖^2 ≤ 4 * ∑ i, F i x
      rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (abs_nonneg _) (lap_component_bound v sm i x) 2
      simpa only [Real.norm_eq_abs, mul_pow, show (2:ℝ)^2=4 by norm_num,F] using h
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => ic i)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => integral_of_envelope (cf i) (fun _ => sq_nonneg _) (hB i) (hb i R hR)

/-- Integral Gronwall estimate when the logarithmic derivative is controlled by an
integrable majorant. The continuous rate supplies the endpoint form of the FTC. -/
private theorem log_bound {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H) (P F G : ℝ → ℝ)
    (pc : ContinuousOn P (Icc 0 H)) (fc : ContinuousOn F (Icc 0 H))
    (pn : ∀ t ∈ Icc 0 H, 0 ≤ P t)
    (hd : ∀ t ∈ Ioo 0 H, HasDerivAt P (F t) t)
    (gr : ∀ t ∈ Icc 0 H, ν * F t ≤ G t * P t ∧ 0 ≤ G t)
    (ig : IntervalIntegrable G volume 0 H) :
    P H ≤ Real.exp (Real.log (1+P 0) + (∫ t in 0..H, G t)/ν) := by
  let Q t := 1+P t
  have qp (t) (ht : t ∈ Icc 0 H) : 0 < Q t := by dsimp [Q]; linarith [pn t ht]
  have qc : ContinuousOn Q (Icc 0 H) := continuousOn_const.add pc
  have ff : ContinuousOn (fun t => F t / Q t) (Icc 0 H) := fc.div qc (fun t ht => (qp t ht).ne')
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH
    (qc.log (fun t ht => (qp t ht).ne')) (fun t ht =>
      (show HasDerivAt Q (F t) t by simpa [Q] using (hd t ht).const_add 1).log
        (qp t ⟨ht.1.le,ht.2.le⟩).ne') (ff.intervalIntegrable_of_Icc hH)
  have le := intervalIntegral.integral_mono_on hH (ff.intervalIntegrable_of_Icc hH) (ig.div_const ν)
    (show ∀ t ∈ Icc 0 H, F t / Q t ≤ G t / ν from fun t ht => by
      rw [div_le_div_iff₀ (qp t ht) hν]
      have h := gr t ht
      dsimp only [Q]
      nlinarith only [h.1,h.2])
  rw [eq,intervalIntegral.integral_div] at le
  have pos := qp H ⟨hH,le_rfl⟩
  have hh := Real.exp_le_exp.mpr (show Real.log (Q H) ≤ Real.log (Q 0) + (∫ t in 0..H, G t)/ν by linarith)
  rw [Real.exp_log pos] at hh
  exact (by dsimp only [Q]; linarith : P H ≤ Q H).trans hh

/-- Uniform-in-radius control of the physical velocity Laplacian at every time on
a finite window, for all native solutions of the folded Schwartz datum. -/
theorem square_laplacian_window_bound {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ B : ℝ, ∀ R ≥ 1, ∀ {u : Vel} {p : Periodic.Pressure 2},
      (∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) u p T) →
      ∀ t ∈ Icc 0 H, (∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u t) x‖^2) ≤ B := by
  obtain ⟨A,hA⟩ := initial_laplacian a
  obtain ⟨E,D,hG⟩ := square_fourier_window_budget hν a
  refine ⟨Real.exp (Real.log (1+A) + (max E 0*H+D)/ν),?_⟩
  intro R hR u p front t ht
  obtain ⟨G,ig,vg⟩ := hG R hR front
  let c := (k*R)⁻¹
  have pos : 0 < R := by linarith
  have hc : 0 < c := by dsimp [c,k]; positivity
  let P (s : ℝ) := c^4 * pal u (c^2*s)
  let F (s : ℝ) := c^6 * rate ν u (c^2*s)
  let S := c^2*t+1
  have hs : 0 < S := by dsimp [S]; linarith [mul_nonneg (sq_nonneg c) ht.1]
  have fr := front (S+1) (by linarith)
  have st {s : ℝ} (hs' : s ∈ Icc 0 t) : c^2*s ∈ Icc 0 S :=
    ⟨mul_nonneg (sq_nonneg c) hs'.1,(mul_le_mul_of_nonneg_left hs'.2 (sq_nonneg c)).trans (by dsimp [S]; linarith)⟩
  obtain ⟨pc,fc⟩ := pal_cont fr hs (by linarith)
  have cc : Continuous (fun s : ℝ => c^2*s) := continuous_const.mul continuous_id
  have pcont : ContinuousOn P (Icc 0 t) := continuousOn_const.mul (pc.comp cc.continuousOn (fun s h => st h))
  have fcont : ContinuousOn F (Icc 0 t) := continuousOn_const.mul (fc.comp cc.continuousOn (fun s h => st h))
  have pn (s : ℝ) (sh : 0 ≤ s) : 0 ≤ P s := by
    change 0 ≤ c^4 * ∫ z, _ ∂planarSquareMeasure
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have deriv (s : ℝ) (sh : s ∈ Ioo 0 t) : HasDerivAt P (F s) s := by
    have mem := st ⟨sh.1.le,sh.2.le⟩
    have der := pal_deriv fr (mul_pos (sq_pos_of_pos hc) sh.1) (lt_of_le_of_lt mem.2 (by linarith))
    apply ((der.comp s ((hasDerivAt_id s).const_mul (c^2))).const_mul (c^4)).congr_deriv
    dsimp only [F]
    ring
  have gr (s : ℝ) (sh : s ∈ Icc 0 t) : ν * F s ≤ G s * P s ∧ 0 ≤ G s := by
    have bound (i : Fin 2) (y : X) : |V u i (c^2*s) y|^2 ≤ G s / c^2 := by
      have hh := (vg s sh.1 i).2.2 (c⁻¹ • y)
      change |c * u (c^2*s) (Periodic.quotientPoint (c • c⁻¹ • y)) i|^2 ≤ G s at hh
      rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul,abs_mul,abs_of_pos hc,mul_pow] at hh
      exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa only [V,planarPeriodicComp,mul_comm] using hh)
    have h := pal_rate_le fr ⟨(st sh).1, (st sh).2.trans_lt (by linarith)⟩ bound
    have nn := (sq_nonneg _).trans ((vg s sh.1 0).2.2 (0:X))
    refine ⟨?_,nn⟩
    change ν * (c^6 * _) ≤ G s * (c^4 * _)
    calc
      _ = c^6 * (ν * rate ν u (c^2*s)) := by ring
      _ ≤ c^6 * (G s / c^2 * pal u (c^2*s)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  have pcl (s : ℝ) (sh : 0 ≤ s) : (∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u s) x‖^2) = P s := physical_pal pos front sh
  have ini : P 0 ≤ A := by
    rw [← pcl 0 le_rfl]
    have eq : squareVelocity R u 0 = physicalDatum R a := by
      change squareSlice R (u (c^2*0)) = physicalDatum R a
      rw [mul_zero,(front 1 one_pos).initial]
      rfl
    rw [eq]
    exact hA R hR
  have pp := log_bound hν ht.1 P F G pcont fcont (fun s h => pn s h.1) deriv gr (ig t ht.1).1
  rw [pcl t ht.1]
  apply pp.trans
  apply Real.exp_le_exp.mpr
  apply add_le_add (Real.log_le_log (by linarith [pn 0 le_rfl]) (by linarith))
  apply div_le_div_of_nonneg_right _ hν.le
  exact (ig t ht.1).2.trans (add_le_add (mul_le_mul (le_max_left E 0) ht.2 ht.1 (le_max_right E 0)) le_rfl)

#print axioms square_laplacian_window_bound

/-- On every finite time window the rescaled absolute Fourier sums and the
physical velocities are bounded uniformly in radius, time, and space. -/
theorem square_fourier_window_sup {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ B : ℝ, ∀ R ≥ 1, ∀ {u : Vel} {p : Periodic.Pressure 2},
      (∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) u p T) →
      ∀ t ∈ Icc 0 H, ∀ i : Fin 2,
        let c := (k*R)⁻¹
        let v := u (c^2*t)
        Summable (fun m => ‖Physical.coeff v m i‖) ∧
          (c * ∑' m, ‖Physical.coeff v m i‖)^2 ≤ B ∧
          ∀ x : X, |squareVelocity R u t x i|^2 ≤ B := by
  obtain ⟨C,hC⟩ := initial_H1 a
  obtain ⟨D,hD⟩ := square_laplacian_window_bound hν a H hH
  refine ⟨(128/k^2)*(C+D),?_⟩
  intro R hR u p front t ht i
  let c := (k*R)⁻¹
  have pos : 0 < R := by linarith
  have sm := smooth_slice front (mul_nonneg (sq_nonneg c) ht.1)
  have en := (square_energy_le_initial hν pos front ht.1).trans (le_trans
    (le_add_of_nonneg_right (show 0 ≤ ∫ x in cell R, gradientSquare (squareSlice R (squareDatum R a)) x from
      integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hC R hR))
  apply square_slice_absolute_bound pos sm i
  intro s
  exact (square_slice_fourier_bound hR sm i s).trans (mul_le_mul_of_nonneg_left
    (add_le_add en (hD R hR front t ht)) (by positivity))

#print axioms square_fourier_window_sup

end D1Transfer.PlanarSquares
