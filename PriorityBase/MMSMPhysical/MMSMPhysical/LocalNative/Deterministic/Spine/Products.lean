import MMSMPhysical.LocalNative.Deterministic.Spine.ProductsCharts

/-!
P1. Descend the weighted convolution to the real transverse carrier.
The a.e. formulas for the two Bessel products are retained, so
subsequent chart changes can compare actual kernels.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

variable {M : Chart d Ω} {l r o : Ω → ℝ}

namespace ProductCase

private def flipFiber (d : ℕ) : Fiber d ≃ₗᵢ[ℝ] Fiber d :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin d => Complex.conjLIE)

@[simp] private theorem flipFiber_apply (v : Fiber d) (i : Fin d) :
    flipFiber d v i = conj (v i) := rfl

private theorem flip_inner (z : Ω) (a : Fiber d) :
    ⟪wave M z,flipFiber d a⟫_ℂ = conj ⟪wave M z,a⟫_ℂ := by
  simp [wave_dot, map_sum]

private theorem flip_transport (z : Ω) (a b : Fiber d) :
    (Complex.I * ⟪-wave M z,flipFiber d a⟫_ℂ) • flipFiber d b =
    flipFiber d ((Complex.I * ⟪wave M z,a⟫_ℂ) • b) := by
  rw [inner_neg_left, flip_inner]
  ext i : 1
  simp

private theorem flip_projection (z : Ω) (a : Fiber d) :
    productProjection (-wave M z) (flipFiber d a) =
      flipFiber d (productProjection (wave M z) a) := by
  rw [productProjection_formula, productProjection_formula,
    inner_neg_left, flip_inner, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]
  ext i : 1
  simp [wave]

private theorem flip_input (x : M.X) :
    ∀ᵐ z ∂M.μ, x.val (-z) = flipFiber d (x.val z) := by
  have hg : M.good x.val := x.property
  filter_upwards [hg] with z hz
  ext i : 1
  exact hz.1 i

variable (h : ProductCase M l r o)

include h in
private theorem flip_integral (x y : M.X) (z : Ω) :
    (∫ w, productTransport M l r x y (-z) w ∂M.μ) =
      flipFiber d (∫ w, productTransport M l r x y z w ∂M.μ) := by
  letI := h.facts.mneg
  letI := h.facts.neg
  rw [← integral_neg_eq_self]
  rw [show flipFiber d (∫ w, productTransport M l r x y z w ∂M.μ) =
    ∫ w, flipFiber d (productTransport M l r x y z w) ∂M.μ from
      ((flipFiber d).toContinuousLinearEquiv.integral_comp_comm _).symm]
  apply integral_congr_ae
  filter_upwards [flip_input x, h.facts.translates z _ (flip_input y)] with w hx hy
  change productTransport M l r x y (-z) (-w) = _
  unfold productTransport inputWeight
  rw [show -z-(-w) = -(z-w) by abel, hx, hy, h.le, h.re, h.facts.odd,
    ← map_smul (flipFiber d), ← map_smul (flipFiber d)]
  exact flip_transport (M := M) z _ _

include h in
private theorem admissible (x y : M.X) (z : Ω) :
    (∀ i, productCoeff M l r o x y (-z) i = conj (productCoeff M l r o x y z i)) ∧
    (∑ i, (M.k z i : ℂ) * productCoeff M l r o x y z i) = 0 ∧
    (M.ρ z = 0 → productCoeff M l r o x y z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have eq : productCoeff M l r o x y (-z) = flipFiber d (productCoeff M l r o x y z) := by
      unfold productCoeff outputWeight
      rw [h.oe, h.facts.odd, h.flip_integral, flip_projection, map_smul]
    intro i
    exact congrArg (fun v : Fiber d => v i) eq
  · rw [← wave_dot M z (productCoeff M l r o x y z), productCoeff,
      ← Complex.coe_smul, inner_smul_right]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      ((ℂ ∙ wave M z)ᗮ.starProjection_apply_mem _), mul_zero]
  · intro h0
    have hk := norm_eq_zero.mp ((h.facts.radius z).trans h0)
    simp [productCoeff, productTransport, hk]

include h in
theorem bounded :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : M.X, ∃ u : M.X,
    u.val =ᵐ[M.μ] productCoeff M l r o x y ∧ ‖u‖ ≤ D * ‖x‖ * ‖y‖ := by
  obtain ⟨D,hD,he⟩ := h.energy
  refine ⟨D,hD,fun x y => ?_⟩
  let f := productCoeff M l r o x y
  have hm : Measurable f := h.coeff_meas x y
  have he' : (∫⁻ z, ENNReal.ofReal (‖f z‖^2) ∂M.μ) ≤
      ENNReal.ofReal ((D * ‖x‖ * ‖y‖)^2) := by
    refine le_trans (lintegral_mono fun z => ?_) (he x y)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact pow_le_pow_left' (coeff_le (l := l) (r := r) (o := o) x y z) 2
  have hm' : MemLp f 2 M.μ := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    have hp : ∀ᵐ z ∂M.μ, 0 ≤ ‖f z‖^2 := .of_forall fun _ => sq_nonneg _
    exact (hasFiniteIntegral_iff_ofReal hp).mpr (he'.trans_lt ENNReal.ofReal_lt_top)
  let v := hm'.toLp f
  have hv : v =ᵐ[M.μ] f := hm'.coeFn_toLp
  have hg : M.good v := by
    unfold Chart.good
    filter_upwards [hv, M.reflect hv] with z hz hn
    rw [hz,hn]
    exact h.admissible x y z
  let u : M.X := ⟨v,hg⟩
  refine ⟨u,hv,?_⟩
  have hu : ENNReal.ofReal (‖u‖^2) ≤ ENNReal.ofReal ((D * ‖x‖ * ‖y‖)^2) := by
    rw [M.mass]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) he'
    filter_upwards [hv] with z hz
    change ENNReal.ofReal (‖v z‖^2) = _
    rw [hz]
  exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hu) (by positivity)

def value {l r o : Ω → ℝ} (x y : M.X) := M.encode (productCoeff M l r o x y)

include h in
theorem value_ae (x y : M.X) :
    (value (l := l) (r := r) (o := o) x y).val =ᵐ[M.μ] productCoeff M l r o x y := by
  obtain ⟨u,hu,_⟩ := h.bounded.choose_spec.2 x y
  rw [value, M.encode_eq _ u hu]
  exact hu

private theorem combine (c : ℝ) (x y : M.X) :
    ∀ᵐ z ∂M.μ, (c • x + y : M.X).val z = c • x.val z + y.val z := by
  filter_upwards [Lp.coeFn_add (c • x.val) y.val, Lp.coeFn_smul c x.val] with z ha hs
  change (c • x.val + y.val : M.Full) z = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply]

include h in
private theorem integrate (c : ℝ) (a b x y u v : M.X)
    (ht : ∀ z, ∀ᵐ w ∂M.μ, productTransport M l r a b z w =
      c • productTransport M l r x y z w + productTransport M l r u v z w) :
    value (l := l) (r := r) (o := o) a b =
      c • value (l := l) (r := r) (o := o) x y + value (l := l) (r := r) (o := o) u v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h.value_ae a b, h.value_ae x y, h.value_ae u v,
    combine c (value (l := l) (r := r) (o := o) x y)
      (value (l := l) (r := r) (o := o) u v),
    h.integrable x y, h.integrable u v] with z ha hx hu hp hi hj
  rw [hp,ha,hx,hu]
  unfold productCoeff
  have hi' : Integrable (fun w => c • productTransport M l r x y z w) M.μ := hi.smul c
  rw [integral_congr_ae (ht z), integral_add hi' hj, integral_smul]
  have hs (v : Fiber d) : productProjection (wave M z) (c • v) =
      c • productProjection (wave M z) v :=
    ((productProjection (wave M z)).restrictScalars ℝ).map_smul c v
  rw [map_add, hs, smul_add, smul_comm _ c]

include h in
private theorem left (c : ℝ) (x u y : M.X) :
    value (l := l) (r := r) (o := o) (c • x + u) y =
      c • value (l := l) (r := r) (o := o) x y + value (l := l) (r := r) (o := o) u y := by
  apply h.integrate
  intro z
  filter_upwards [combine c x u] with w hw
  unfold productTransport
  have hs (v : Fiber d) : ⟪wave M z, c • v⟫_ℂ = (c:ℂ) * ⟪wave M z, v⟫_ℂ := by
    rw [← Complex.coe_smul, inner_smul_right]
  rw [hw, smul_add, smul_comm _ c, inner_add_right, hs, mul_add, add_smul]
  rw [show ∀ a : ℂ, Complex.I * ((c:ℂ) * a) = (c:ℂ) * (Complex.I * a) by intro a; ring,
    mul_smul, Complex.coe_smul]

include h in
private theorem right (c : ℝ) (x y v : M.X) :
    value (l := l) (r := r) (o := o) x (c • y + v) =
      c • value (l := l) (r := r) (o := o) x y + value (l := l) (r := r) (o := o) x v := by
  apply h.integrate
  intro z
  filter_upwards [h.facts.translates z _ (combine c y v)] with w hw
  unfold productTransport
  rw [hw, smul_add, smul_add, smul_comm _ c, smul_comm _ c]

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


def operator (p : ProductCase M l r o) : M.X →ₗ[ℝ] M.X →ₗ[ℝ] M.X :=
  let L := fun x : M.X => linearize (M := M)
    (value (l := l) (r := r) (o := o) x) (fun c y v => p.right c x y v)
  linearize (M := M) L (by
    intro c x u
    apply LinearMap.ext
    intro y
    exact p.left c x u y)

def continuous (p : ProductCase M l r o) : M.X →L[ℝ] M.X →L[ℝ] M.X :=
  p.operator.mkContinuous₂ p.bounded.choose (by
    intro x y
    obtain ⟨u,hu,hb⟩ := p.bounded.choose_spec.2 x y
    change ‖M.encode (productCoeff M l r o x y)‖ ≤ _
    rw [M.encode_eq _ u hu]
    exact hb)

end ProductCase

private theorem bessel_meas (M : Chart d Ω) : Measurable M.bessel := by
  have hm := M.meas
  unfold Chart.bessel
  fun_prop

def ProductFacts.homCase (h : ProductFacts M) : ProductCase M M.ρ M.ρ M.ρ :=
  ⟨h,M.meas,M.meas,M.meas,M.even,M.even,M.even,fun _ hp => hp,h.homogeneous⟩

def ProductFacts.graphCase (h : ProductFacts M) : ProductCase M M.bessel M.bessel M.bessel :=
  let he : ∀ z, M.bessel (-z) = M.bessel z := fun z => by simp only [Chart.bessel,M.even]
  ⟨h,bessel_meas M,bessel_meas M,bessel_meas M,he,he,he,fun z _ => M.bessel_pos z,h.graph⟩

def ProductFacts.mixedCase (h : ProductFacts M) : ProductCase M M.ρ M.bessel M.bessel :=
  let he : ∀ z, M.bessel (-z) = M.bessel z := fun z => by simp only [Chart.bessel,M.even]
  ⟨h,M.meas,bessel_meas M,bessel_meas M,M.even,he,he,fun z _ => M.bessel_pos z,h.mixed⟩

def graphFlux (h : ProductFacts M) : M.X →L[ℝ] M.X →L[ℝ] M.X :=
  h.graphCase.continuous

def mixedFlux (h : ProductFacts M) : M.X →L[ℝ] M.X →L[ℝ] M.X :=
  h.mixedCase.continuous

theorem graphFlux_ae (h : ProductFacts M) (x y : M.X) :
    (graphFlux h x y).val =ᵐ[M.μ] productCoeff M M.bessel M.bessel M.bessel x y :=
  h.graphCase.value_ae x y

theorem mixedFlux_ae (h : ProductFacts M) (x y : M.X) :
    (mixedFlux h x y).val =ᵐ[M.μ] productCoeff M M.ρ M.bessel M.bessel x y :=
  h.mixedCase.value_ae x y

theorem transport_eq (x y : M.X) (z w : Ω) (j : Fin d) :
    transport M x y z w j = productTransport M M.ρ M.ρ x y z w j := by
  simp only [productTransport, wave_dot, PiLp.smul_apply, smul_eq_mul, transport, unpack, inputWeight]

theorem tensorCoeff_ae (h : ProductFacts M) (x y : M.X) :
    tensorCoeff M x y =ᵐ[M.μ] productCoeff M M.ρ M.ρ M.ρ x y := by
  filter_upwards [h.homCase.integrable x y] with z hi
  let a := ∫ w, productTransport M M.ρ M.ρ x y z w ∂M.μ
  have he (j : Fin d) : flux M x y z j = a j := by
    unfold flux
    simp_rw [transport_eq]
    exact (EuclideanSpace.proj j : Fiber d →L[ℂ] ℂ).integral_comp_comm hi
  unfold productCoeff
  rw [productProjection_formula, wave_dot, h.radius]
  unfold outputWeight tensorCoeff
  congr 1
  ext j : 1
  simp only [he, PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, wave]
  simp only [a, div_eq_mul_inv]
  ring

def convolutionEstimate (h : ProductFacts M) : ConvolutionEstimate M where
  integrable x y := by
    filter_upwards [h.homCase.integrable x y] with z hi
    intro j
    simp_rw [transport_eq]
    exact (EuclideanSpace.proj j : Fiber d →L[ℂ] ℂ).integrable_comp hi
  bounded := by
    obtain ⟨D,hD,hb⟩ := h.homCase.bounded
    refine ⟨D,hD,fun x y => ?_⟩
    obtain ⟨u,hu,hu'⟩ := hb x y
    exact ⟨u,hu.trans (tensorCoeff_ae h x y).symm,hu'⟩

/-- Both input coordinates unpack to the same unweighted coefficient.
This also covers the atom of the lattice at the origin. -/
theorem unpack_bridge (M : Chart d Ω) (hd : 1 ≤ d) (x : M.X) :
    ∀ᵐ w ∂M.μ, inputWeight d M.ρ w • (bridge M x).val w =
      inputWeight d M.bessel w • (M.half x).val w := by
  filter_upwards [M.half_ae x,bridge_witness M x] with w hh hx
  rw [hh,hx]
  change inputWeight d M.ρ w • (bridge M x).val w =
    inputWeight d M.bessel w • (Real.sqrt ((M.bessel w)⁻¹) •
      (Real.sqrt (M.bessel w ^ d) • (inputWeight d M.ρ w • (bridge M x).val w)))
  have hb := M.bessel_pos w
  have hc := Real.sqrt_pos.mpr hb
  have hp := Real.sqrt_pos.mpr (pow_pos hb (d-1))
  have eq : Real.sqrt (M.bessel w ^ d) =
      Real.sqrt (M.bessel w ^ (d-1)) * Real.sqrt (M.bessel w) := by
    rw [← Real.sqrt_mul (pow_nonneg hb.le _), ← pow_succ, Nat.sub_add_cancel hd]
  have hc' : inputWeight d M.bessel w * Real.sqrt ((M.bessel w)⁻¹) *
      Real.sqrt (M.bessel w ^ d) = 1 := by
    rw [eq, Real.sqrt_inv, inputWeight]
    field_simp <;> ring
  rw [smul_smul (inputWeight d M.bessel w), smul_smul _ (Real.sqrt (M.bessel w ^ d)),
    hc', one_smul]

theorem transport_bridge (h : ProductFacts M) (hd : 1 ≤ d) (x y : M.X) (z : Ω) :
    (∫ w, productTransport M M.ρ M.ρ (bridge M x) (bridge M y) z w ∂M.μ) =
      (∫ w, productTransport M M.bessel M.bessel (M.half x) (M.half y) z w ∂M.μ) := by
  apply integral_congr_ae
  filter_upwards [unpack_bridge M hd x, h.translates z _ (unpack_bridge M hd y)] with w hx hy
  unfold productTransport
  rw [hx,hy]

theorem graph_as_mixed (h : ProductFacts M) (hd : 1 ≤ d) (x y : M.X) :
    graphFlux h (M.half x) y = mixedFlux h (bridge M x) y := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [graphFlux_ae h (M.half x) y, mixedFlux_ae h (bridge M x) y] with z hx hy
  rw [hx,hy]
  have ht : productTransport M M.ρ M.bessel (bridge M x) y z =ᵐ[M.μ]
      productTransport M M.bessel M.bessel (M.half x) y z := by
    filter_upwards [unpack_bridge M hd x] with w hw
    unfold productTransport
    rw [hw]
  rw [productCoeff, productCoeff, integral_congr_ae ht]

theorem root_homogeneous (hd : 2 ≤ d) (a : ℝ) (ha : 0 ≤ a) :
    fourthRoot ((a^2)^3) * (Real.sqrt (a^(d-2)) / a) = Real.sqrt (a^(d-1)) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h, zero_pow (show d-1 ≠ 0 by omega), Real.sqrt_zero, div_zero, mul_zero]
  have hr : fourthRoot ((a^2)^3) = a * Real.sqrt a := by
    rw [fourthRoot, show (a^2)^3 = (a^3)^2 by ring, Real.sqrt_sq (by positivity),
      show a^3 = a^2*a by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  rw [hr, show a^(d-1) = a^(d-2) * a by rw [← pow_succ, show d-2+1=d-1 by omega],
    Real.sqrt_mul (pow_nonneg ha _)]
  field_simp <;> ring

private theorem root_graph (hd : 2 ≤ d) (b : ℝ) (hb : 0 < b) :
    (Real.sqrt (b^d))⁻¹ * (Real.sqrt (b^(d-2)) / b) = b⁻¹*b⁻¹ := by
  have hc := Real.sqrt_pos.mpr (pow_pos hb (d-2))
  rw [show b^d = b^(d-2)*b^2 by rw [← pow_add, Nat.sub_add_cancel hd],
    Real.sqrt_mul (pow_nonneg hb.le _), Real.sqrt_sq hb.le]
  field_simp <;> ring

private theorem kernel_scalar (ν : MMSM.RealViscosity) (hd : 2 ≤ d) (τ : ℝ) (z : Ω) :
    (M.bessel z)⁻¹ * ((M.bessel z)⁻¹ * (-amplitude ν τ (M.ρ z^2) *
      outputWeight d M.ρ z)) = -τ * (Real.exp (-(ν.val * τ * M.ρ z ^ 2)) *
      (ratio M z * outputWeight d M.bessel z)) := by
  have hr := root_homogeneous hd _ (M.nonneg z)
  have hb := root_graph hd _ (M.bessel_pos z)
  unfold amplitude decay outputWeight ratio
  rw [div_eq_mul_inv (Real.sqrt (M.ρ z ^ (d-1)))]
  calc
    _ = -τ * (Real.exp (-(ν.val * τ * M.ρ z ^ 2)) *
        ((fourthRoot ((M.ρ z^2)^3) * (Real.sqrt (M.ρ z^(d-2)) / M.ρ z)) *
          ((M.bessel z)⁻¹*(M.bessel z)⁻¹))) := by ring
    _ = _ := by rw [hr, ← hb]; ring

/-- D04 forward kernel identity. The two powers of the lower map are
kept on the left. No unbounded inverse appears. -/
theorem kernel_transfer (h : ProductFacts M) (N : Tensor M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) (x y : M.X) :
    twice M (N.P ν τ (bridge M x) (bridge M y)) =
      (-τ) • M.S ν τ (bridge M (graphFlux h (M.half x) (M.half y))) := by
  let a := N.P ν τ (bridge M x) (bridge M y)
  let b := graphFlux h (M.half x) (M.half y)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.lower_ae (M.lower a), M.lower_ae a,
    N.P_ae ν τ (bridge M x) (bridge M y), tensorCoeff_ae h (bridge M x) (bridge M y),
    Lp.coeFn_smul (-τ) (M.S ν τ (bridge M b)).val,
    M.S_ae ν τ (bridge M b), bridge_ae M b, graphFlux_ae h (M.half x) (M.half y)]
    with z hl hl' hp hc hs he hu hg
  change (M.lower (M.lower a)).val z = ((-τ) • (M.S ν τ (bridge M b)).val : M.Full) z
  rw [hl,hl',hs,Pi.smul_apply,he,hu]
  dsimp only [a,b]
  rw [hp,hc,hg,max_eq_left hτ,productCoeff,productCoeff,transport_bridge h (by omega)]
  simp only [smul_smul]
  exact congrArg (fun c : ℝ => c • productProjection (wave M z)
    (∫ w, productTransport M M.bessel M.bessel (M.half x) (M.half y) z w ∂M.μ))
    (kernel_scalar (M := M) ν hd τ z)

/-- D01 on both physical charts with no input estimates. -/
theorem native_productBounds : ProductBounds where
  periodic d hd := convolutionEstimate (lattice_productFacts d hd)
  euclidean d hd := convolutionEstimate (angular_productFacts d hd)

end MMSMPhysical.LocalNative.Deterministic
end

