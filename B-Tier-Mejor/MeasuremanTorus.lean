import MeasuremanContinuation
import SingularClosure.PhysicalNSEIdentity
import SingularClosure.SobolevFourierConstraints

open Set SingularClosure

namespace Measureman

/-- The native smooth T³ convection plus pressure gradient has the
Leray-projected full convolution coefficients. -/
theorem torus_projectedTransport_coeff (c : TorusSobolev 0)
    (hc : ∀ s : ℕ, Memℓp (sobolevWeightedCoeff s c.val) 2)
    (hreal : SpectralReality c.val) (hsol : SpectralSolenoidal c.val) :
    datumFourierCoeff
        (convection (smoothFourierSynthesis c.val) + SingularClosure.gradient (fullTransportPressure c)) =
      fun k => coefficientLeray k (fullTransportCoefficients c k) := by
  have hvelocity := smoothFourierSynthesis_contDiff c.val (ALL_SOBOLEV_IMP_RAPID_SCALAR c.val hc)
  have hconv := (convection_contDiff _ hvelocity).continuous
  have hgradient : Continuous (SingularClosure.gradient (fullTransportPressure c)) := by
    change Continuous (SingularClosure.gradient (infiniteTransportPressure (fullTransportCoefficients c)))
    rw [infiniteTransportPressure_gradient _ (divergenceTransport_rapid c hc hreal hsol)]
    exact (smoothFourierSynthesis_contDiff _
      (infinitePressureGradient_rapid _ (divergenceTransport_rapid c hc hreal hsol))).continuous
  rw [datumFourierCoeff_add _ _ hconv hgradient,
    smoothFourierSynthesis_convection_coeff c hc hreal hsol,
    fullTransportPressure_gradient_coeff c hc hreal hsol]
  funext k i
  simp only [Pi.add_apply]
  ring

set_option maxHeartbeats 1000000 in
/-- The native projected T³ coefficient forcing is continuous on H⁰. -/
theorem continuous_torus_projectedTransport (k : Frequency) (i : Fin 3) :
    Continuous (fun c : TorusSobolev 0 =>
      coefficientLeray k (fullTransportCoefficients c k) i) := by
  have hdiag : Continuous (fun c : TorusSobolev 0 => (c, c)) :=
    continuous_id.prodMk continuous_id
  have hc (j : Fin 3) : Continuous (fun c : TorusSobolev 0 =>
      fullTransportCoefficients c k j) := by
    simpa only [Function.comp_def, fullTransportCoefficients] using
      (divergenceTransportCoefficient_continuous k j).comp hdiag
  by_cases hk : k = 0
  · simpa only [coefficientLeray, if_pos hk] using hc i
  · simp only [coefficientLeray, if_neg hk]
    have hs : Continuous (fun c : TorusSobolev 0 =>
        ∑ j : Fin 3, (k j : ℂ) * fullTransportCoefficients c k j) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)
    exact (hc i).sub ((continuous_const.mul hs).div_const _)

/-- The native T³ smooth coefficient equation satisfies Duhamel on
every closed interval where its interior equation holds. -/
theorem torus_duhamel_of_fullFourierRhs {ν start finish : ℝ} (htime : start ≤ finish)
    {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc start finish))
    (k : Frequency) (i : Fin 3)
    (hode : ∀ t ∈ Ioo start finish,
      HasDerivAt (fun τ => (c τ).val k i) (fullFourierRhs ν (c t) k i) t) :
    let q := ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)
    (c finish).val k i = Real.exp (q * (start - finish)) • (c start).val k i +
      ∫ τ in start..finish, Real.exp (q * (τ - finish)) •
        (-coefficientLeray k (fullTransportCoefficients (c τ) k) i) := by
  apply heatMode_duhamel htime
    ((torusSobolevH0Coeff_continuous k i).comp_continuousOn hc)
    (((continuous_torus_projectedTransport k i).comp_continuousOn hc).neg)
  intro t ht
  have heq : fullFourierRhs ν (c t) k i =
      -coefficientLeray k (fullTransportCoefficients (c t) k) i -
        (ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)) • (c t).val k i := by
    unfold fullFourierRhs fullTransportCoefficients
    rw [Complex.real_smul]
    ring
  exact heq ▸ hode t ht

/-- The nonzero native T³ Leray coefficient is the orthogonal
projection perpendicular to the integer frequency vector. -/
theorem torus_coefficientLeray_eq_orthogonal
    (k : Frequency) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    let ξ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun j => (k j : ℂ))
    WithLp.toLp 2 (coefficientLeray k v) =
      (Submodule.span ℂ {ξ})ᗮ.starProjection (WithLp.toLp 2 v) := by
  let ξ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun j => (k j : ℂ))
  let V : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  let K := Submodule.span ℂ {ξ}
  have hinner : inner ℂ ξ V = ∑ j : Fin 3, (k j : ℂ) * v j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [ξ, V, dotProduct, mul_comm]
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, (k j : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ξ, Complex.norm_intCast, sq_abs]
    push_cast
    simp
  have hp := Submodule.starProjection_singleton ℂ (v := ξ) V
  have hp' : K.starProjection V =
      ((∑ j : Fin 3, (k j : ℂ) * v j) / (∑ j : Fin 3, (k j : ℂ) ^ 2)) • ξ := by
    rw [← hinner, ← hnorm]
    exact hp
  have hsplit : Kᗮ.starProjection V = V - K.starProjection V := by
    have hh := K.starProjection_add_starProjection_orthogonal V
    calc
      _ = (K.starProjection V + Kᗮ.starProjection V) - K.starProjection V := by abel
      _ = _ := by rw [hh]
  change WithLp.toLp 2 (coefficientLeray k v) = Kᗮ.starProjection V
  rw [hsplit, hp']
  ext j
  simp only [coefficientLeray, if_neg hk, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ξ, V]
  rw [div_mul_eq_mul_div, mul_comm (∑ j : Fin 3, (k j : ℂ) * v j)]

/-- The native Leray multiplier is contractive in the Euclidean
coefficient norm, including the zero-mode convention. -/
theorem norm_torus_coefficientLeray_le (k : Frequency) (v : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (coefficientLeray k v) : EuclideanSpace ℂ (Fin 3))‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ := by
  by_cases hk : k = 0
  · simp [coefficientLeray, hk]
  · rw [torus_coefficientLeray_eq_orthogonal k hk v]
    exact Submodule.norm_starProjection_apply_le _ _

end Measureman

#print axioms Measureman.torus_projectedTransport_coeff
#print axioms Measureman.continuous_torus_projectedTransport
#print axioms Measureman.torus_duhamel_of_fullFourierRhs
#print axioms Measureman.torus_coefficientLeray_eq_orthogonal
#print axioms Measureman.norm_torus_coefficientLeray_le
