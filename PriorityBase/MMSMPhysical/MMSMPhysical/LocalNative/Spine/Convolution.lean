import MMSMPhysical.LocalNative.Spine.Heat

/-!
Derive the ordered bilinear operator in Heat from a pointwise spatial
estimate. No chosen representatives of an L² class are assumed to
respect addition. Translated null sets are handled before integrating.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace MMSMPhysical.LocalNative
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

/-- LA4 is a bound on the actual projected convolution for a pair of
inputs. The single constant is uniform in the pair. -/
structure ConvolutionEstimate (M : Chart d Ω) : Prop where
  integrable : ∀ x y, ∀ᵐ z ∂M.μ, ∀ j, Integrable (fun w => transport M x y z w j) M.μ
  bounded : ∃ D : ℝ, 0 < D ∧ ∀ x y : M.X, ∃ u : M.X,
    u.val =ᵐ[M.μ] tensorCoeff M x y ∧ ‖u‖ ≤ D * ‖x‖ * ‖y‖

def Translates (M : Chart d Ω) : Prop :=
  ∀ (z : Ω) (p : Ω → Prop), (∀ᵐ w ∂M.μ, p w) → ∀ᵐ w ∂M.μ, p (z-w)

theorem lattice_translates (d : ℕ) : Translates (lattice d) := by
  intro z p h
  exact Measure.ae_count_iff.mpr fun w => Measure.ae_count_iff.mp h (z-w)

theorem angular_translates (d : ℕ) : Translates (angular d) := by
  intro z p h
  have hc : ENNReal.ofReal (Euclidean.inverseVolumeFactor d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by unfold Euclidean.inverseVolumeFactor; positivity)).ne'
  have pres : MeasurePreserving (fun w => z-w) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure (Euclidean.Space d)) z).comp
        (Measure.measurePreserving_neg volume)
  apply Measure.ae_smul_measure _ (ENNReal.ofReal (Euclidean.inverseVolumeFactor d))
  exact pres.quasiMeasurePreserving.ae ((Measure.ae_smul_measure_iff hc).mp h)

namespace ConvolutionEstimate
variable {M : Chart d Ω} (B : ConvolutionEstimate M)

def value (x y : M.X) := M.encode (tensorCoeff M x y)

include B in
theorem value_ae (x y : M.X) : (value x y).val =ᵐ[M.μ] tensorCoeff M x y := by
  obtain ⟨u,hu,_⟩ := B.bounded.choose_spec.2 x y
  rw [value, M.encode_eq _ u hu]
  exact hu

private theorem combination (c : ℝ) (x y : M.X) :
    ∀ᵐ z ∂M.μ, ∀ j, unpack M (c • x + y) z j =
      (c : ℂ) * unpack M x z j + unpack M y z j := by
  filter_upwards [Lp.coeFn_add (c • x.val) y.val, Lp.coeFn_smul c x.val] with z ha hs
  intro j
  let r := (Real.sqrt (M.ρ z ^ (d - 1)))⁻¹
  change r • ((c • x.val + y.val : M.Full) z j) =
    (c : ℂ) * (r • (x.val z j)) + r • (y.val z j)
  rw [ha]
  simp only [Pi.add_apply, hs, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
  ring

include B in
private theorem integrate (c : ℝ) (a b x y u v : M.X)
    (ht : ∀ z, ∀ᵐ w ∂M.μ, ∀ j, transport M a b z w j =
      (c : ℂ) * transport M x y z w j + transport M u v z w j) :
    value a b = c • value x y + value u v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [B.value_ae a b, B.value_ae x y, B.value_ae u v,
    Lp.coeFn_add (c • (value x y).val) (value u v).val,
    Lp.coeFn_smul c (value x y).val, B.integrable x y, B.integrable u v]
    with z ha hx hu hplus hc hi hj
  have hz (j : Fin d) : flux M a b z j = (c : ℂ) * flux M x y z j + flux M u v z j := by
    unfold flux
    rw [integral_congr_ae ((ht z).mono (fun _ hw => hw j)),
      integral_add ((hi j).const_mul (c : ℂ)) (hj j), integral_const_mul]
  change (value a b).val z =
    (c • (value x y).val + (value u v).val : M.Full) z
  rw [hplus]
  simp only [Pi.add_apply, hc, Pi.smul_apply, ha, hx, hu]
  have dot : (∑ l, (M.k z l : ℂ) * flux M a b z l) =
      (c : ℂ) * (∑ l, (M.k z l : ℂ) * flux M x y z l) +
      (∑ l, (M.k z l : ℂ) * flux M u v z l) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [hz]
    ring
  ext j : 1
  simp only [tensorCoeff, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
    Complex.real_smul, dot]
  rw [hz j]
  simp only [div_eq_mul_inv]
  ring

include B in
theorem left (c : ℝ) (x u y : M.X) :
    value (c • x + u) y = c • value x y + value u y := by
  apply B.integrate
  intro z
  filter_upwards [combination c x u] with w hw
  intro j
  have dot : (∑ l, (M.k z l : ℂ) * unpack M (c • x + u) w l) =
      (c : ℂ) * (∑ l, (M.k z l : ℂ) * unpack M x w l) +
      (∑ l, (M.k z l : ℂ) * unpack M u w l) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [hw]
    ring
  unfold transport
  rw [dot]
  ring

include B in
theorem right (tr : Translates M) (c : ℝ) (x y v : M.X) :
    value x (c • y + v) = c • value x y + value x v := by
  apply B.integrate
  intro z
  filter_upwards [tr z _ (combination c y v)] with w hw
  intro j
  unfold transport
  rw [hw j]
  ring

private def linearize {V : Type} [AddCommGroup V] [Module ℝ V]
    (f : M.X → V) (h : ∀ (c : ℝ) x y, f (c • x + y) = c • f x + f y) :
    M.X →ₗ[ℝ] V where
  toFun := f
  map_add' x y := by simpa only [one_smul] using h 1 x y
  map_smul' c x := by
    have hz : f 0 = 0 := by
      have hh := h 1 0 0
      simp only [one_smul, zero_add] at hh
      exact (add_left_cancel ((add_zero (f 0)).trans hh)).symm
    simpa only [add_zero, hz, RingHom.id_apply] using h c x 0

def operator (tr : Translates M) (H : ConvolutionEstimate M) :
    M.X →ₗ[ℝ] M.X →ₗ[ℝ] M.X :=
  let L := fun x : M.X => linearize (M := M) (value x) (fun c y v => H.right tr c x y v)
  linearize (M := M) L (by
    intro c x u
    apply LinearMap.ext
    intro y
    exact H.left c x u y)

def tensor (tr : Translates M) (H : ConvolutionEstimate M) : Tensor M where
  N := operator tr H
  integrable := H.integrable
  coeff := H.value_ae
  D := H.bounded.choose
  pos := H.bounded.choose_spec.1
  estimate x y := by
    obtain ⟨u,hu,hb⟩ := H.bounded.choose_spec.2 x y
    change ‖M.encode (tensorCoeff M x y)‖ ≤ _
    rw [M.encode_eq _ u hu]
    exact hb

end ConvolutionEstimate

structure ProductBounds : Prop where
  periodic : ∀ d : ℕ, 2 ≤ d → ConvolutionEstimate (lattice d)
  euclidean : ∀ d : ℕ, 2 ≤ d → ConvolutionEstimate (angular d)

def ProductBounds.products (P : ProductBounds) : Products where
  periodic d hd := ConvolutionEstimate.tensor (lattice_translates d) (P.periodic d hd)
  euclidean d hd := ConvolutionEstimate.tensor (angular_translates d) (P.euclidean d hd)

end MMSMPhysical.LocalNative
end
