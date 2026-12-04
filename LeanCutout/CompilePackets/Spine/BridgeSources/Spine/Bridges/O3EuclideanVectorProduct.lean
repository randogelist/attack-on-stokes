import Spine.Bridges.O3EuclideanProductReadout
import Spine.Bridges.QFAAdmissionGradient
import Spine.Bridges.HomogeneousDiagonal

/-!
# O3.4: Euclidean vector product and actual weak-gradient calibration

The newly available O1 gradient readout is reused at its exact
physical L² transform. The scalar transforms in the product theorem
are the coordinates of that vector transform, by dense Schwartz
commutation with the complex-linear coordinate projection.

No independent fractional embedding, higher weak regularity,
or change of physical gradient is required. The bounded reference
slice is still supplied by the eventual graph realization.

Source candidate only; no native compilation receipt.
-/
namespace AttackOnStokes.Bridges.O3EuclideanVectorProduct

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O3EuclideanProductReadout SobolevProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev CVec (d : ℕ) := EuclideanSpace ℂ (Fin d)

private def coord (d : ℕ) (i : Fin d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)

def coordinate (d : ℕ) (u : Field (euclidean d)) (i : Fin d) : Scalar d :=
  (coord d i).compLp u

theorem coordinate_ae (d : ℕ) (u : Field (euclidean d)) (i : Fin d) :
    (fun x => coordinate d u i x) =ᵐ[volume] fun x => (u x i : ℂ) :=
  (coord d i).coeFn_compLp u

private def proj (d : ℕ) (i : Fin d) : CVec d →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin d => ℂ) i

private theorem toLp_postcomp {d : ℕ} (L : CVec d →L[ℂ] ℂ)
    (f : 𝓢(Vec d,CVec d)) :
    L.compLp (f.toLp 2) = (f.postcompCLM L).toLp 2 := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (f.toLp 2),f.coeFn_toLp 2,
    (f.postcompCLM L).coeFn_toLp 2] with x h1 h2 h3
  rw [h1,h2,h3]
  rfl

private theorem core_fourier_postcomp {d : ℕ} (L : CVec d →L[ℂ] ℂ)
    (f : 𝓢(Vec d,CVec d)) :
    𝓕 (f.postcompCLM L) = (𝓕 f).postcompCLM L := by
  apply SchwartzMap.ext
  intro z
  simp only [SchwartzMap.fourier_coe,SchwartzMap.postcompCLM_apply,Real.fourier_eq]
  rw [← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff z).mpr f.integrable)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]

/-- Every bounded complex-linear output map commutes with the
native Plancherel transform. The closure is in the actual L²
space, not a spectral sequence topology. -/
theorem fourier_postcomp {d : ℕ} (L : CVec d →L[ℂ] ℂ)
    (f : Lp (CVec d) 2 (volume : Measure (Vec d))) :
    (𝓕 (L.compLp f) : Scalar d) =
      L.compLp (𝓕 f : Lp (CVec d) 2 (volume : Measure (Vec d))) := by
  let X := Lp (CVec d) 2 (volume : Measure (Vec d))
  let C := L.compLpL 2 (volume : Measure (Vec d))
  let F := Lp.fourierTransformₗᵢ (Vec d) (CVec d)
  let G := Lp.fourierTransformₗᵢ (Vec d) ℂ
  have hd := SchwartzMap.denseRange_toLpCLM
    (E:=Vec d) (F:=CVec d) (μ:=volume) (p:=2) ENNReal.ofNat_ne_top
  apply DenseRange.induction_on (p:=fun f : X => G (C f) = C (F f)) hd f
  · exact isClosed_eq (G.continuous.comp C.continuous) (C.continuous.comp F.continuous)
  · intro phi
    change 𝓕 (L.compLp (phi.toLp 2)) =
      L.compLp ((𝓕 (phi.toLp 2) : X))
    rw [toLp_postcomp,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq,
      core_fourier_postcomp,toLp_postcomp]

private theorem coordinate_complexify (d : ℕ) (u : Field (euclidean d)) (i : Fin d) :
    coordinate d u i = (proj d i).compLp ((complexify d).compLp u) := by
  apply Lp.ext
  filter_upwards [coordinate_ae d u i,
    (proj d i).coeFn_compLp ((complexify d).compLp u),
    (complexify d).coeFn_compLp u] with x hx hy hz
  rw [hx,hy,hz]
  rfl

theorem coordinate_fourier_ae (d : ℕ) (u : Field (euclidean d)) (i : Fin d) :
    (fun k => (𝓕 (coordinate d u i) : Scalar d) k) =ᵐ[volume]
      (fun k => (wholeFourier d u k) i) := by
  rw [coordinate_complexify,fourier_postcomp]
  exact (proj d i).coeFn_compLp (wholeFourier d u)

private theorem rho_nonneg {d : ℕ} (k : Vec d) : 0 ≤ CriticalKernel.length k := by
  unfold CriticalKernel.length
  positivity

private theorem factor_sq (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    factor m r ^ 2 = ENNReal.ofReal (r^m) := by
  rw [factor,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg hr _)]

/-- The native MMSM charge has exactly the homogeneous product
weight, including low frequencies on the whole space. -/
theorem vector_charge (d m : ℕ) (u : Field (euclidean d)) :
    energy volume CriticalKernel.length m (fun k => ‖wholeFourier d u k‖ₑ) =
      wholeSq d m u := by
  unfold energy wholeSq
  apply lintegral_congr
  intro k
  rw [mul_pow,factor_sq _ (rho_nonneg k),
    ← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (rho_nonneg k) _)]
  rfl

theorem coordinate_charge_le (d m : ℕ) (u : Field (euclidean d)) (i : Fin d) :
    energy volume CriticalKernel.length m
      (fun k => ‖(𝓕 (coordinate d u i) : Scalar d) k‖ₑ) ≤ wholeSq d m u := by
  rw [← vector_charge d m u]
  unfold energy
  apply lintegral_mono_ae
  filter_upwards [coordinate_fourier_ae d u i] with k hk
  rw [hk]
  apply pow_le_pow_left'
  apply mul_le_mul_left
  simpa only [← ofReal_norm] using
    ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (wholeFourier d u k) i)

/-- Measurable Fourier representatives may be used for interpolation
without losing any physical charge. -/
theorem half_interpolation (d : ℕ) (u : Field (euclidean d)) :
    (wholeSq d 1 u)^2 ≤ wholeSq d 0 u*wholeSq d 2 u := by
  let b := wholeFourier d u
  let a := (Lp.aestronglyMeasurable b).mk b
  have ha : Measurable a := (Lp.aestronglyMeasurable b).stronglyMeasurable_mk.measurable
  have read (m : ℕ) :
      energy volume CriticalKernel.length m (fun k => ‖a k‖ₑ) = wholeSq d m u := by
    rw [← vector_charge d m u]
    unfold energy
    apply lintegral_congr_ae
    filter_upwards [(Lp.aestronglyMeasurable b).ae_eq_mk] with k hk
    rw [show b k=a k from hk]
  have hi := HomogeneousDiagonal.interpolation (volume : Measure (Vec d))
    CriticalKernel.length (measurable_const.mul measurable_norm) rho_nonneg
    0 (fun k => ‖a k‖ₑ) ha.enorm
  rw [read 1,read 0,read 2] at hi
  exact hi

/-- O1 supplies the first-derivative charge of the very same weak
gradient. Together with interpolation it gives the error half-order
bound in all finite dimensions, not only d=4. -/
theorem half_charge (d : ℕ) (u : Field (euclidean d)) (w : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d) (G : Fin d → Field (euclidean d))
    (hu : (fun x => u x) =ᵐ[volume] w)
    (hG : ∀ i, (fun x => G i x) =ᵐ[volume] g i)
    (weak : weakGradient (euclidean d) w g) :
    (wholeSq d 1 u)^2 ≤
      ENNReal.ofReal (‖u‖^2)*ENNReal.ofReal (∫ x, ∑ i, ‖g i x‖^2) := by
  have hi := half_interpolation d u
  rw [QFAAdmissionGradient.wholeSq_zero,
    QFAAdmissionGradient.wholeSq_two_of_weakGradient u w g G hu hG weak] at hi
  exact hi

/-- Full physical vector product in Euclidean space, with the same
nonsharp finite-dimensional aggregation as the periodic case. -/
theorem vector_product (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ w v : Field (euclidean (n+2)),
        MemLp (fun x => v x) ∞ volume →
        MemLp (fun x => ‖w x‖*‖v x‖) 2 volume ∧
        ENNReal.ofReal (∫ x, ‖w x‖^2*‖v x‖^2) ≤
          K*wholeSq (n+2) 1 w*wholeSq (n+2) (n+1) v := by
  obtain ⟨K,hK,H⟩ := euclidean_scalar_product n
  let d := n+2
  refine ⟨(d:ℝ≥0∞)^2*K,by finiteness,?_⟩
  intro w v bounded
  have bc (j : Fin d) : MemLp (fun x => coordinate d v j x) ∞ volume := by
    apply (bounded.continuousLinearMap_comp (coord d j)).ae_eq
    exact (coordinate_ae d v j).symm
  have comp (i j : Fin d) :
      MemLp (fun x => coordinate d w i x*coordinate d v j x) 2 volume ∧
      ENNReal.ofReal (∫ x, ‖coordinate d w i x*coordinate d v j x‖^2) ≤
        K*wholeSq d 1 w*wholeSq d (n+1) v := by
    obtain ⟨hm,hb⟩ := H (coordinate d w i) (coordinate d v j) (bc j)
    exact ⟨hm,hb.trans (mul_le_mul'
      (mul_le_mul_left (coordinate_charge_le d 1 w i) K)
      (coordinate_charge_le d (n+1) v j))⟩
  have pair_mem (i j : Fin d) :
      MemLp (fun x => ‖w x i*v x j‖) 2 volume := by
    apply (comp i j).1.norm.ae_eq
    filter_upwards [coordinate_ae d w i,coordinate_ae d v j] with x hx hy
    simp only [hx,hy,← Complex.ofReal_mul,Complex.norm_real]
  have pair_int (i j : Fin d) :
      Integrable (fun x => ‖w x i*v x j‖^2) volume := by
    simpa only [norm_norm] using (pair_mem i j).integrable_norm_pow (p:=2) (by decide)
  have eq (x : Vec d) :
      ‖w x‖^2*‖v x‖^2 = ∑ i : Fin d, ∑ j : Fin d, ‖w x i*v x j‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ),
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul,mul_pow]
  have hm : MemLp (fun x => ‖w x‖*‖v x‖) 2 volume :=
    bounded.norm.mul' (Lp.memLp w).norm
  refine ⟨hm,?_⟩
  have term (i j : Fin d) :
      ENNReal.ofReal (∫ x, ‖w x i*v x j‖^2) ≤
        K*wholeSq d 1 w*wholeSq d (n+1) v := by
    have e : (∫ x, ‖w x i*v x j‖^2) =
        ∫ x, ‖coordinate d w i x*coordinate d v j x‖^2 := by
      apply integral_congr_ae
      filter_upwards [coordinate_ae d w i,coordinate_ae d v j] with x hx hy
      simp only [hx,hy,← Complex.ofReal_mul,Complex.norm_real]
    rw [e]
    exact (comp i j).2
  calc
    _ = ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ‖w x i*v x j‖^2) := by
      simp_rw [eq]
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun j _ => pair_int i j))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => pair_int i j)
    _ = ∑ i : Fin d, ∑ j : Fin d,
        ENNReal.ofReal (∫ x, ‖w x i*v x j‖^2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
        (fun j _ => integral_nonneg (fun _ => sq_nonneg _)))]
      apply Finset.sum_congr rfl
      intro i _
      exact ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg (fun _ => sq_nonneg _))
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, K*wholeSq d 1 w*wholeSq d (n+1) v :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => term i j))
    _ = _ := by simp [d,pow_two,mul_assoc]

#check @coordinate_fourier_ae
#check @half_charge
#check @vector_product
end
end AttackOnStokes.Bridges.O3EuclideanVectorProduct
