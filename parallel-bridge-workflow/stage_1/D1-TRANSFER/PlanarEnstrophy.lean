import ModifiedNSE.AllDimensions
import FourierMomentBounds

namespace D1Transfer

/-- For a divergence-free planar Fourier mode, scalar curl controls the
entire first-order velocity weight, including at the zero frequency. -/
theorem planar_mode_enstrophy (a b : ℝ) (u v : ℂ)
    (hdiv : (a : ℂ) * u + (b : ℂ) * v = 0) :
    Complex.normSq ((a : ℂ) * v - (b : ℂ) * u) =
      (a ^ 2 + b ^ 2) * (Complex.normSq u + Complex.normSq v) := by
  have hr := congrArg Complex.re hdiv
  have hi := congrArg Complex.im hdiv
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    zero_mul, sub_zero, add_zero] at hr hi
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ = (a ^ 2 + b ^ 2) * (u.re * u.re + u.im * u.im + (v.re * v.re + v.im * v.im)) -
        ((a * u.re + b * v.re) ^ 2 + (a * u.im + b * v.im) ^ 2) := by ring
    _ = _ := by rw [hr, hi]; ring

#print axioms planar_mode_enstrophy


open MeasureTheory
open scoped ENNReal

/-- The planar symbol identity integrates over Lebesgue frequency space
or counting measure on the periodic frequencies. -/
theorem planar_integrated_enstrophy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b : X → ℝ) (u v : X → ℂ)
    (hdiv : ∀ᵐ x ∂μ, (a x : ℂ) * u x + (b x : ℂ) * v x = 0) :
    (∫⁻ x, ENNReal.ofReal (Complex.normSq ((a x : ℂ) * v x - (b x : ℂ) * u x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal
        (((a x) ^ 2 + (b x) ^ 2) * (Complex.normSq (u x) + Complex.normSq (v x))) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hdiv] with x hx
  rw [planar_mode_enstrophy _ _ _ _ hx]

#print axioms planar_integrated_enstrophy

/-- The spatial first and second derivatives in the curl of convection.
The mixed derivatives have been identified by symmetry. -/
theorem planar_curl_convection
    (u v ux uy vx vy vxx vxy uxy uyy : ℝ) :
    (ux * vx + u * vxx + vx * vy + v * vxy) -
      (uy * ux + u * uxy + vy * uy + v * uyy) =
    u * (vxx - uxy) + v * (vxy - uyy) + (ux + vy) * (vx - uy) := by
  ring

/-- Differentiating the two momentum components and subtracting gives
scalar vorticity transport and diffusion. The two pressure terms are
the common mixed derivative, and incompressibility removes stretching. -/
theorem planar_vorticity_equation_of_differentiated_momentum
    (ν u v ux uy vx vy vxx vxy uxy uyy vtx uty lapVx lapUy pxy : ℝ)
    (hdiv : ux + vy = 0)
    (hx : vtx + (ux * vx + u * vxx + vx * vy + v * vxy) + pxy = ν * lapVx)
    (hy : uty + (uy * ux + u * uxy + vy * uy + v * uyy) + pxy = ν * lapUy) :
    (vtx - uty) + u * (vxx - uxy) + v * (vxy - uyy) = ν * (lapVx - lapUy) := by
  have hc := planar_curl_convection u v ux uy vx vy vxx vxy uxy uyy
  rw [hdiv, zero_mul, add_zero] at hc
  linarith only [hx, hy, hc]

#print axioms planar_curl_convection
#print axioms planar_vorticity_equation_of_differentiated_momentum


/-- Multiplication of scalar vorticity transport by vorticity gives the
local enstrophy balance. The flux terms are expanded by the product rule. -/
theorem planar_local_enstrophy_balance
    (ν u v ux vy ω ωt ωx ωy ωxx ωyy : ℝ)
    (hdiv : ux + vy = 0)
    (hω : ωt + u * ωx + v * ωy = ν * (ωxx + ωyy)) :
    ω * ωt + (ux * (ω ^ 2 / 2) + u * (ω * ωx)) +
      (vy * (ω ^ 2 / 2) + v * (ω * ωy)) =
    ν * ((ωx ^ 2 + ω * ωxx) + (ωy ^ 2 + ω * ωyy)) -
      ν * (ωx ^ 2 + ωy ^ 2) := by
  calc
    _ = ω * (ωt + u * ωx + v * ωy) + (ux + vy) * (ω ^ 2 / 2) := by ring
    _ = _ := by rw [hdiv, hω]; ring

#print axioms planar_local_enstrophy_balance


/-- A coordinate flux with equal values on opposite faces integrates to
zero over the unit square. Either coordinate can serve as the inner integral. -/
theorem planar_periodic_flux_integral_zero
    (F G Fx Gy : ℝ → ℝ → ℝ)
    (hx : ∀ x y, HasDerivAt (fun z => F z y) (Fx x y) x)
    (hy : ∀ x y, HasDerivAt (G x) (Gy x y) y)
    (hxface : ∀ y, F 1 y = F 0 y)
    (hyface : ∀ x, G x 1 = G x 0)
    (hxint : ∀ y, IntervalIntegrable (fun x => Fx x y) volume 0 1)
    (hyint : ∀ x, IntervalIntegrable (Gy x) volume 0 1)
    (hxprod : Integrable (fun z : ℝ × ℝ => Fx z.1 z.2)
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))))
    (hyprod : Integrable (fun z : ℝ × ℝ => Gy z.1 z.2)
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1)))) :
    ∫ z : ℝ × ℝ, (Fx z.1 z.2 + Gy z.1 z.2) ∂
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) = 0 := by
  have hxzero (y : ℝ) : ∫ x in Set.Ioc (0 : ℝ) 1, Fx x y = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx x y) (hxint y),
      hxface y, sub_self]
  have hyzero (x : ℝ) : ∫ y in Set.Ioc (0 : ℝ) 1, Gy x y = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hy x y) (hyint x),
      hyface x, sub_self]
  rw [integral_add hxprod hyprod, integral_prod_symm _ hxprod, integral_prod _ hyprod]
  simp [hxzero, hyzero]

#print axioms planar_periodic_flux_integral_zero


/-- Integrability of a whole-space flux and of its coordinate derivatives
eliminates the boundary terms. Fubini gives the needed slice integrability
almost everywhere in the transverse coordinate. -/
theorem planar_whole_space_flux_integral_zero
    (F G Fx Gy : ℝ → ℝ → ℝ)
    (hx : ∀ x y, HasDerivAt (fun z => F z y) (Fx x y) x)
    (hy : ∀ x y, HasDerivAt (G x) (Gy x y) y)
    (hF : Integrable (fun z : ℝ × ℝ => F z.1 z.2)
      ((volume : Measure ℝ).prod volume))
    (hG : Integrable (fun z : ℝ × ℝ => G z.1 z.2)
      ((volume : Measure ℝ).prod volume))
    (hFx : Integrable (fun z : ℝ × ℝ => Fx z.1 z.2)
      ((volume : Measure ℝ).prod volume))
    (hGy : Integrable (fun z : ℝ × ℝ => Gy z.1 z.2)
      ((volume : Measure ℝ).prod volume)) :
    ∫ z : ℝ × ℝ, (Fx z.1 z.2 + Gy z.1 z.2) ∂
      ((volume : Measure ℝ).prod volume) = 0 := by
  have hxzero : (fun y => ∫ x, Fx x y) =ᵐ[(volume : Measure ℝ)] 0 := by
    filter_upwards [hF.swap.prod_right_ae, hFx.swap.prod_right_ae] with y hFy hFxy
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x => hx x y) hFxy hFy
  have hyzero : (fun x => ∫ y, Gy x y) =ᵐ[(volume : Measure ℝ)] 0 := by
    filter_upwards [hG.prod_right_ae, hGy.prod_right_ae] with x hGx hGyx
    exact integral_eq_zero_of_hasDerivAt_of_integrable (hy x) hGyx hGx
  rw [integral_add hFx hGy, integral_prod_symm _ hFx, integral_prod _ hGy,
    integral_congr_ae hxzero, integral_congr_ae hyzero]
  simp

#print axioms planar_whole_space_flux_integral_zero


/-- Once the spatial flux terms vanish, the local balance gives the
integrated enstrophy dissipation rate on either domain. -/
theorem planar_integrated_enstrophy_rate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ν : ℝ) (rate transport diffusion dissipation : X → ℝ)
    (hbalance : ∀ᵐ x ∂μ, rate x + transport x = ν * diffusion x - ν * dissipation x)
    (hr : Integrable rate μ) (ht : Integrable transport μ)
    (hd : Integrable diffusion μ) (hs : Integrable dissipation μ)
    (htzero : ∫ x, transport x ∂μ = 0)
    (hdzero : ∫ x, diffusion x ∂μ = 0) :
    ∫ x, rate x ∂μ = -ν * ∫ x, dissipation x ∂μ := by
  have heq := integral_congr_ae hbalance
  rw [integral_add hr ht, integral_sub (hd.const_mul ν) (hs.const_mul ν),
    integral_const_mul, integral_const_mul, htzero, hdzero, add_zero, mul_zero,
    zero_sub] at heq
  simpa only [neg_mul] using heq

#print axioms planar_integrated_enstrophy_rate


/-- Integrating the dissipation rate gives the uniform enstrophy bound
and the accumulated dissipation estimate, including at the initial time. -/
theorem planar_enstrophy_time_window
    (ν H : ℝ) (hν : 0 < ν) (hH : 0 ≤ H) (E D : ℝ → ℝ)
    (hE : ContinuousOn E (Set.Icc 0 H))
    (hderiv : ∀ t ∈ Set.Ioo 0 H, HasDerivAt E (-ν * D t) t)
    (hD : IntervalIntegrable D volume 0 H)
    (hE0 : ∀ t ∈ Set.Icc 0 H, 0 ≤ E t)
    (hD0 : ∀ t ∈ Set.Icc 0 H, 0 ≤ D t) :
    ∀ t ∈ Set.Icc 0 H,
      E t + ν * (∫ s in 0..t, D s) = E 0 ∧
      E t ≤ E 0 ∧ (∫ s in 0..t, D s) ≤ E 0 / ν := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 H := Set.Icc_subset_Icc le_rfl ht.2
  have hd : IntervalIntegrable D volume 0 t :=
    hD.mono_set (by simpa only [Set.uIcc_of_le ht.1, Set.uIcc_of_le hH] using hsub)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hE.mono hsub)
    (fun s hs => hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hd.const_mul (-ν))
  rw [intervalIntegral.integral_const_mul] at he
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun s hs => hD0 s (hsub hs))
  have hbalance : E t + ν * (∫ s in 0..t, D s) = E 0 := by linarith
  refine ⟨hbalance, ?_, (le_div_iff₀ hν).2 ?_⟩
  · linarith [mul_nonneg hν.le hnonneg]
  · linarith [hE0 t ht]

#print axioms planar_enstrophy_time_window


/-- The derivative of half the squared real L² norm is the spatial
integral of vorticity times its L² time derivative. -/
theorem planar_enstrophy_hasDerivAt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ω : ℝ → Lp ℝ 2 μ} {ωt : Lp ℝ 2 μ} {t : ℝ}
    (hω : HasDerivAt ω ωt t) :
    HasDerivAt (fun s => ‖ω s‖ ^ 2 / 2) (∫ x, ω t x * ωt x ∂μ) t := by
  convert hω.norm_sq.div_const 2 using 1 <;> try rfl
  rw [MeasureTheory.L2.inner_def]
  simp [mul_comm]

#print axioms planar_enstrophy_hasDerivAt


/-- The spatial balance and an L² vorticity curve give the exact time-window
enstrophy estimate. The two spatial flux cancellations can be discharged
using the periodic or the whole-space integration theorem. -/
theorem planar_enstrophy_window_of_flux_balance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ν H : ℝ) (hν : 0 < ν) (hH : 0 ≤ H)
    (ω ωt : ℝ → Lp ℝ 2 μ) (transport diffusion dissipation : ℝ → X → ℝ)
    (hω : ContinuousOn ω (Set.Icc 0 H))
    (hωt : ∀ t ∈ Set.Ioo 0 H, HasDerivAt ω (ωt t) t)
    (hbalance : ∀ t ∈ Set.Ioo 0 H, ∀ᵐ x ∂μ,
      ω t x * ωt t x + transport t x = ν * diffusion t x - ν * dissipation t x)
    (hint : ∀ t ∈ Set.Ioo 0 H,
      Integrable (transport t) μ ∧ Integrable (diffusion t) μ ∧ Integrable (dissipation t) μ)
    (hflux : ∀ t ∈ Set.Ioo 0 H,
      (∫ x, transport t x ∂μ) = 0 ∧ (∫ x, diffusion t x ∂μ) = 0)
    (hD : IntervalIntegrable (fun t => ∫ x, dissipation t x ∂μ) volume 0 H)
    (hD0 : ∀ t ∈ Set.Icc 0 H, 0 ≤ᵐ[μ] dissipation t) :
    ∀ t ∈ Set.Icc 0 H,
      ‖ω t‖ ^ 2 / 2 + ν * (∫ s in 0..t, ∫ x, dissipation s x ∂μ) = ‖ω 0‖ ^ 2 / 2 ∧
      ‖ω t‖ ^ 2 / 2 ≤ ‖ω 0‖ ^ 2 / 2 ∧
      (∫ s in 0..t, ∫ x, dissipation s x ∂μ) ≤ (‖ω 0‖ ^ 2 / 2) / ν := by
  apply planar_enstrophy_time_window ν H hν hH
    (fun t => ‖ω t‖ ^ 2 / 2) (fun t => ∫ x, dissipation t x ∂μ)
  · exact (hω.norm.pow 2).div_const 2
  · intro t ht
    obtain ⟨htr, hdiff, hdiss⟩ := hint t ht
    obtain ⟨htr0, hdiff0⟩ := hflux t ht
    have hr : Integrable (fun x => ω t x * ωt t x) μ := by
      simpa [Real.inner_apply, mul_comm] using
        (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (ω t) (ωt t))
    rw [← planar_integrated_enstrophy_rate μ ν _ _ _ _ (hbalance t ht)
      hr htr hdiff hdiss htr0 hdiff0]
    exact planar_enstrophy_hasDerivAt (hωt t ht)
  · exact hD
  · intro t _
    positivity
  · exact fun t ht => integral_nonneg_of_ae (hD0 t ht)

#print axioms planar_enstrophy_window_of_flux_balance


/-- Bounded velocity and velocity derivative, together with the spatial
L² vorticity bounds, make both coordinate enstrophy fluxes integrable.
The same estimates apply to the other coordinate. -/
theorem planar_enstrophy_flux_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u ux ω ωx ωxx : X → ℝ)
    (hu : MemLp u ⊤ μ) (hux : MemLp ux ⊤ μ)
    (hω : MemLp ω 2 μ) (hωx : MemLp ωx 2 μ) (hωxx : MemLp ωxx 2 μ) :
    Integrable (fun x => u x * (ω x ^ 2 / 2)) μ ∧
    Integrable (fun x => ux x * (ω x ^ 2 / 2) + u x * (ω x * ωx x)) μ ∧
    Integrable (fun x => ω x * ωx x) μ ∧
    Integrable (fun x => ωx x ^ 2 + ω x * ωxx x) μ := by
  have square : MemLp (fun x => ω x ^ 2 / 2) 1 μ := by
    simpa [pow_two, div_eq_mul_inv] using (hω.mul hω : MemLp (ω * ω) 1 μ).mul_const (2⁻¹ : ℝ)
  have cross : MemLp (fun x => ω x * ωx x) 1 μ := hωx.mul hω
  have squareX : Integrable (fun x => ωx x ^ 2) μ := by
    rw [show (fun x => ωx x ^ 2) = ωx * ωx from funext (fun x => pow_two (ωx x))]
    exact (memLp_one_iff_integrable.mp (hωx.mul hωx : MemLp (fun x => ωx x * ωx x) 1 μ))
  refine ⟨memLp_one_iff_integrable.mp (square.mul hu), ?_,
    memLp_one_iff_integrable.mp cross, ?_⟩
  · exact (memLp_one_iff_integrable.mp (square.mul hux)).add
      (memLp_one_iff_integrable.mp (cross.mul hu))
  · exact squareX.add (memLp_one_iff_integrable.mp (hωxx.mul hω))

#print axioms planar_enstrophy_flux_integrable


/-- The spatial dissipation identity on the plane, with the flux integrability
and the cancellation both derived from explicit bounds on the fields. -/
theorem planar_whole_space_enstrophy_rate
    (ν : ℝ) (u v ux vy ω ωt ωx ωy ωxx ωyy : ℝ × ℝ → ℝ)
    (hu : MemLp u ⊤ (volume.prod volume)) (hv : MemLp v ⊤ (volume.prod volume))
    (hux : MemLp ux ⊤ (volume.prod volume)) (hvy : MemLp vy ⊤ (volume.prod volume))
    (hw : MemLp ω 2 (volume.prod volume)) (hwt : MemLp ωt 2 (volume.prod volume))
    (hwx : MemLp ωx 2 (volume.prod volume)) (hwy : MemLp ωy 2 (volume.prod volume))
    (hwxx : MemLp ωxx 2 (volume.prod volume)) (hwyy : MemLp ωyy 2 (volume.prod volume))
    (hDx : ∀ x y, HasDerivAt (fun z => ω (z, y)) (ωx (x, y)) x)
    (hDy : ∀ x y, HasDerivAt (fun z => ω (x, z)) (ωy (x, y)) y)
    (hDxx : ∀ x y, HasDerivAt (fun z => ωx (z, y)) (ωxx (x, y)) x)
    (hDyy : ∀ x y, HasDerivAt (fun z => ωy (x, z)) (ωyy (x, y)) y)
    (hDu : ∀ x y, HasDerivAt (fun z => u (z, y)) (ux (x, y)) x)
    (hDv : ∀ x y, HasDerivAt (fun z => v (x, z)) (vy (x, y)) y)
    (hdiv : ∀ z, ux z + vy z = 0)
    (heq : ∀ z, ωt z + u z * ωx z + v z * ωy z = ν * (ωxx z + ωyy z)) :
    ∫ z, (ω z * ωt z) ∂(volume.prod volume) =
      -ν * ∫ z, (ωx z ^ 2 + ωy z ^ 2) ∂(volume.prod volume) := by
  let tx z := ux z * (ω z ^ 2 / 2) + u z * (ω z * ωx z)
  let ty z := vy z * (ω z ^ 2 / 2) + v z * (ω z * ωy z)
  let dx z := ωx z ^ 2 + ω z * ωxx z
  let dy z := ωy z ^ 2 + ω z * ωyy z
  obtain ⟨hFu, httx, hFx, hdx⟩ := planar_enstrophy_flux_integrable u ux ω ωx ωxx hu hux hw hwx hwxx
  obtain ⟨hFv, htty, hFy, hdy⟩ := planar_enstrophy_flux_integrable v vy ω ωy ωyy hv hvy hw hwy hwyy
  have ht0 : ∫ z, (tx z + ty z) ∂(volume.prod volume) = 0 := by
    refine planar_whole_space_flux_integral_zero
      (fun x y => u (x,y) * (ω (x,y) ^ 2 / 2)) (fun x y => v (x,y) * (ω (x,y) ^ 2 / 2))
      (fun x y => tx (x,y)) (fun x y => ty (x,y)) ?_ ?_ hFu hFv httx htty
    · intro x y
      convert (hDu x y).mul (((hDx x y).pow 2).div_const 2) using 1 <;> try rfl
      simp only [tx, Pi.pow_apply]
      ring
    · intro x y
      convert (hDv x y).mul (((hDy x y).pow 2).div_const 2) using 1 <;> try rfl
      simp only [ty, Pi.pow_apply]
      ring
  have hd0 : ∫ z, (dx z + dy z) ∂(volume.prod volume) = 0 := by
    refine planar_whole_space_flux_integral_zero
      (fun x y => ω (x,y) * ωx (x,y)) (fun x y => ω (x,y) * ωy (x,y))
      (fun x y => dx (x,y)) (fun x y => dy (x,y)) ?_ ?_ hFx hFy hdx hdy
    · intro x y
      convert (hDx x y).mul (hDxx x y) using 1 <;> try rfl
      simp only [dx, pow_two]
    · intro x y
      convert (hDy x y).mul (hDyy x y) using 1 <;> try rfl
      simp only [dy, pow_two]
  have sqInt (g : ℝ × ℝ → ℝ) (hg : MemLp g 2 (volume.prod volume)) :
      Integrable (fun z => g z ^ 2) (volume.prod volume) := by
    rw [show (fun z => g z ^ 2) = g * g from funext (fun z => pow_two (g z))]
    exact memLp_one_iff_integrable.mp (hg.mul hg)
  refine planar_integrated_enstrophy_rate (volume.prod volume) ν
    (fun z => ω z * ωt z) (fun z => tx z + ty z) (fun z => dx z + dy z)
    (fun z => ωx z ^ 2 + ωy z ^ 2) ?_ (memLp_one_iff_integrable.mp (hwt.mul hw))
    (httx.add htty) (hdx.add hdy) ((sqInt ωx hwx).add (sqInt ωy hwy)) ht0 hd0
  filter_upwards with z
  simpa only [tx, ty, dx, dy, add_assoc] using
    planar_local_enstrophy_balance ν (u z) (v z) (ux z) (vy z)
      (ω z) (ωt z) (ωx z) (ωy z) (ωxx z) (ωyy z) (hdiv z) (heq z)

#print axioms planar_whole_space_enstrophy_rate

/-- Continuous functions on the closed unit square belong to every Lp
space for the product of the restricted coordinate measures. -/
private theorem memLp_unit_square (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hf.continuousOn
  apply (memLp_const (μ := ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1)))) (p := p) C).of_le hf.aestronglyMeasurable
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
  filter_upwards with z hz
  exact (hC z ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩).trans (le_abs_self C)

/-- Spatial enstrophy dissipation on the periodic unit square. -/
theorem planar_periodic_enstrophy_rate
    (ν : ℝ) (u v ux vy ω ωt ωx ωy ωxx ωyy : ℝ × ℝ → ℝ)
    (hDx : ∀ x y, HasDerivAt (fun z => ω (z, y)) (ωx (x, y)) x)
    (hDy : ∀ x y, HasDerivAt (fun z => ω (x, z)) (ωy (x, y)) y)
    (hDxx : ∀ x y, HasDerivAt (fun z => ωx (z, y)) (ωxx (x, y)) x)
    (hDyy : ∀ x y, HasDerivAt (fun z => ωy (x, z)) (ωyy (x, y)) y)
    (hDu : ∀ x y, HasDerivAt (fun z => u (z, y)) (ux (x, y)) x)
    (hDv : ∀ x y, HasDerivAt (fun z => v (x, z)) (vy (x, y)) y)
    (huxFace : ∀ y, u (1,y) = u (0,y))
    (hvyFace : ∀ x, v (x,1) = v (x,0))
    (hwxFace : ∀ y, ω (1,y) = ω (0,y) ∧ ωx (1,y) = ωx (0,y))
    (hwyFace : ∀ x, ω (x,1) = ω (x,0) ∧ ωy (x,1) = ωy (x,0))
    (hc : Continuous ux ∧ Continuous vy ∧ Continuous u ∧ Continuous v ∧
      Continuous ω ∧ Continuous ωt ∧ Continuous ωx ∧ Continuous ωy ∧ Continuous ωxx ∧ Continuous ωyy)
    (hdiv : ∀ z, ux z + vy z = 0)
    (heq : ∀ z, ωt z + u z * ωx z + v z * ωy z = ν * (ωxx z + ωyy z)) :
    ∫ z, (ω z * ωt z) ∂((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) =
      -ν * ∫ z, (ωx z ^ 2 + ωy z ^ 2) ∂((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
  let tx z := ux z * (ω z ^ 2 / 2) + u z * (ω z * ωx z)
  let ty z := vy z * (ω z ^ 2 / 2) + v z * (ω z * ωy z)
  let dx z := ωx z ^ 2 + ω z * ωxx z
  let dy z := ωy z ^ 2 + ω z * ωyy z
  obtain ⟨cux, cvy, cu, cv, cw, cwt, cwx, cwy, cwxx, cwyy⟩ := hc
  have hu := memLp_unit_square u cu ⊤
  have hv := memLp_unit_square v cv ⊤
  have hux := memLp_unit_square ux cux ⊤
  have hvy := memLp_unit_square vy cvy ⊤
  have hw := memLp_unit_square ω cw 2
  have hwt := memLp_unit_square ωt cwt 2
  have hwx := memLp_unit_square ωx cwx 2
  have hwy := memLp_unit_square ωy cwy 2
  have hwxx := memLp_unit_square ωxx cwxx 2
  have hwyy := memLp_unit_square ωyy cwyy 2
  obtain ⟨_, httx, _, hdx⟩ := planar_enstrophy_flux_integrable u ux ω ωx ωxx hu hux hw hwx hwxx
  obtain ⟨_, htty, _, hdy⟩ := planar_enstrophy_flux_integrable v vy ω ωy ωyy hv hvy hw hwy hwyy
  have ctx : Continuous tx := by dsimp [tx]; fun_prop
  have cty : Continuous ty := by dsimp [ty]; fun_prop
  have cdx : Continuous dx := by dsimp [dx]; fun_prop
  have cdy : Continuous dy := by dsimp [dy]; fun_prop
  have ht0 : ∫ z, (tx z + ty z) ∂((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) = 0 := by
    refine planar_periodic_flux_integral_zero
      (fun x y => u (x,y) * (ω (x,y) ^ 2 / 2)) (fun x y => v (x,y) * (ω (x,y) ^ 2 / 2))
      (fun x y => tx (x,y)) (fun x y => ty (x,y)) ?_ ?_
      (fun y => by rw [huxFace y, (hwxFace y).1])
      (fun x => by rw [hvyFace x, (hwyFace x).1])
      (fun y => (ctx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x => (cty.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      httx htty
    · intro x y
      convert (hDu x y).mul (((hDx x y).pow 2).div_const 2) using 1 <;> try rfl
      simp only [tx, Pi.pow_apply]
      ring
    · intro x y
      convert (hDv x y).mul (((hDy x y).pow 2).div_const 2) using 1 <;> try rfl
      simp only [ty, Pi.pow_apply]
      ring
  have hd0 : ∫ z, (dx z + dy z) ∂((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) = 0 := by
    refine planar_periodic_flux_integral_zero
      (fun x y => ω (x,y) * ωx (x,y)) (fun x y => ω (x,y) * ωy (x,y))
      (fun x y => dx (x,y)) (fun x y => dy (x,y)) ?_ ?_
      (fun y => by rw [(hwxFace y).1, (hwxFace y).2])
      (fun x => by rw [(hwyFace x).1, (hwyFace x).2])
      (fun y => (cdx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x => (cdy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      hdx hdy
    · intro x y
      convert (hDx x y).mul (hDxx x y) using 1 <;> try rfl
      simp only [dx, pow_two]
    · intro x y
      convert (hDy x y).mul (hDyy x y) using 1 <;> try rfl
      simp only [dy, pow_two]
  have sqInt (g : ℝ × ℝ → ℝ) (hg : MemLp g 2 ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1)))) :
      Integrable (fun z => g z ^ 2) ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
    rw [show (fun z => g z ^ 2) = g * g from funext (fun z => pow_two (g z))]
    exact memLp_one_iff_integrable.mp (hg.mul hg)
  refine planar_integrated_enstrophy_rate ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) ν
    (fun z => ω z * ωt z) (fun z => tx z + ty z) (fun z => dx z + dy z)
    (fun z => ωx z ^ 2 + ωy z ^ 2) ?_ (memLp_one_iff_integrable.mp (hwt.mul hw))
    (httx.add htty) (hdx.add hdy) ((sqInt ωx hwx).add (sqInt ωy hwy)) ht0 hd0
  filter_upwards with z
  simpa only [tx, ty, dx, dy, add_assoc] using
    planar_local_enstrophy_balance ν (u z) (v z) (ux z) (vy z)
      (ω z) (ωt z) (ωx z) (ωy z) (ωxx z) (ωyy z) (hdiv z) (heq z)

#print axioms planar_periodic_enstrophy_rate


/-- Translating a differentiable coordinate slice by one period also
translates its derivative by one period. -/
private theorem periodic_of_hasDerivAt (f df : ℝ → ℝ)
    (hf : Function.Periodic f 1) (hd : ∀ x, HasDerivAt f (df x) x) :
    Function.Periodic df 1 := by
  intro x
  have h := (hd (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  have he : (f ∘ fun z : ℝ => id z + 1) = f := funext hf
  rw [he, mul_one] at h
  exact h.unique (hd x)

/-- A partial derivative inherits periodicity in both the differentiated
coordinate and the transverse coordinate. -/
theorem planar_periodic_partial_x (f fx : ℝ × ℝ → ℝ)
    (hpX : ∀ y, Function.Periodic (fun x => f (x,y)) 1)
    (hpY : ∀ x, Function.Periodic (fun y => f (x,y)) 1)
    (hd : ∀ x y, HasDerivAt (fun z => f (z,y)) (fx (x,y)) x) :
    (∀ y, Function.Periodic (fun x => fx (x,y)) 1) ∧
    (∀ x, Function.Periodic (fun y => fx (x,y)) 1) := by
  refine ⟨fun y => periodic_of_hasDerivAt _ _ (hpX y) (fun x => hd x y), ?_⟩
  intro x y
  have h := hd x (y + 1)
  rw [show (fun z => f (z,y + 1)) = (fun z => f (z,y)) from funext (fun z => hpY z y)] at h
  exact h.unique (hd x y)

/-- The corresponding statement for differentiation in the second coordinate. -/
theorem planar_periodic_partial_y (f fy : ℝ × ℝ → ℝ)
    (hpX : ∀ y, Function.Periodic (fun x => f (x,y)) 1)
    (hpY : ∀ x, Function.Periodic (fun y => f (x,y)) 1)
    (hd : ∀ x y, HasDerivAt (fun z => f (x,z)) (fy (x,y)) y) :
    (∀ y, Function.Periodic (fun x => fy (x,y)) 1) ∧
    (∀ x, Function.Periodic (fun y => fy (x,y)) 1) := by
  exact (planar_periodic_partial_x (f ∘ Prod.swap) (fy ∘ Prod.swap) hpY hpX
    (fun x y => hd y x)).symm

#print axioms planar_periodic_partial_x
#print axioms planar_periodic_partial_y


open ModifiedNSE

/-- The pullback from the native two-dimensional torus is periodic in
each real coordinate of the unit-square parametrization. -/
theorem planar_torus_pullback_periodic {E : Type*} (f : Periodic.Torus 2 → E) :
    let g (x y : ℝ) := f (Periodic.quotientPoint (WithLp.toLp 2 ![x, y]))
    (∀ y, Function.Periodic (fun x => g x y) 1) ∧
      (∀ x, Function.Periodic (g x) 1) := by
  dsimp only
  constructor
  · intro y x
    apply congrArg f
    funext j
    fin_cases j
    · change ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add]
      simp
    · rfl
  · intro x y
    apply congrArg f
    funext j
    fin_cases j
    · rfl
    · change ((y + 1 : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add]
      simp

#print axioms planar_torus_pullback_periodic


private def planarPoint (x y : ℝ) : Euclidean.Space 2 := WithLp.toLp 2 ![x, y]

/-- Pulling a differentiable field back to the real coordinate plane
identifies the first slice derivative with the native basis derivative. -/
theorem planar_hasDerivAt_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euclidean.Space 2 → E} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (planarPoint x y)) :
    HasDerivAt (fun z => f (planarPoint z y))
      (fderiv ℝ f (planarPoint x y) (Euclidean.basis 0)) x := by
  have he (z : ℝ) : planarPoint z y = planarPoint x y + (z - x) • Euclidean.basis 0 := by
    ext j
    fin_cases j <;> simp [planarPoint, Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
  have hline := (((hasDerivAt_id x).sub_const x).smul_const (Euclidean.basis (0 : Fin 2))).const_add
    (planarPoint x y)
  simp only [id_eq, one_smul] at hline
  rw [(funext he).symm] at hline
  exact hf.hasFDerivAt.comp_hasDerivAt x hline

/-- The second coordinate slice uses the second native basis vector. -/
theorem planar_hasDerivAt_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euclidean.Space 2 → E} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (planarPoint x y)) :
    HasDerivAt (fun z => f (planarPoint x z))
      (fderiv ℝ f (planarPoint x y) (Euclidean.basis 1)) y := by
  have he (z : ℝ) : planarPoint x z = planarPoint x y + (z - y) • Euclidean.basis 1 := by
    ext j
    fin_cases j <;> simp [planarPoint, Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
  have hline := (((hasDerivAt_id y).sub_const y).smul_const (Euclidean.basis (1 : Fin 2))).const_add
    (planarPoint x y)
  simp only [id_eq, one_smul] at hline
  rw [(funext he).symm] at hline
  exact hf.hasFDerivAt.comp_hasDerivAt y hline

#print axioms planar_hasDerivAt_first
#print axioms planar_hasDerivAt_second


/-- The native divergence of a planar field is the sum of the two
diagonal slice derivatives in real coordinates. -/
theorem planar_divergence_eq_slice_derivs (v : Euclidean.Field 2) (x y : ℝ)
    (hv : DifferentiableAt ℝ v (planarPoint x y)) :
    Euclidean.divergence v (planarPoint x y) =
      deriv (fun z => v (planarPoint z y) 0) x +
      deriv (fun z => v (planarPoint x z) 1) y := by
  let proj (i : Fin 2) : Euclidean.Space 2 →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hx := ((proj 0).hasFDerivAt.comp_hasDerivAt x (planar_hasDerivAt_first hv)).deriv
  have hy := ((proj 1).hasFDerivAt.comp_hasDerivAt y (planar_hasDerivAt_second hv)).deriv
  change deriv (fun z => v (planarPoint z y) 0) x =
    Euclidean.spatialDerivative v 0 (planarPoint x y) 0 at hx
  change deriv (fun z => v (planarPoint x z) 1) y =
    Euclidean.spatialDerivative v 1 (planarPoint x y) 1 at hy
  rw [hx, hy, Euclidean.divergence, Fin.sum_univ_two]

#print axioms planar_divergence_eq_slice_derivs


/-- The native convection term is the sum of the two scalar directional
transport terms in the planar coordinates. -/
theorem planar_convection_eq_slice_derivs (v : Euclidean.Field 2) (x y : ℝ)
    (hv : DifferentiableAt ℝ v (planarPoint x y)) :
    fderiv ℝ v (planarPoint x y) (v (planarPoint x y)) =
      v (planarPoint x y) 0 • deriv (fun z => v (planarPoint z y)) x +
      v (planarPoint x y) 1 • deriv (fun z => v (planarPoint x z)) y := by
  have hvect (w : Euclidean.Space 2) :
      w = w 0 • Euclidean.basis 0 + w 1 • Euclidean.basis 1 := by
    ext j
    fin_cases j <;> simp [Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
  rw [(planar_hasDerivAt_first hv).deriv, (planar_hasDerivAt_second hv).deriv]
  conv_lhs => arg 2; rw [hvect (v (planarPoint x y))]
  rw [map_add, map_smul, map_smul]

#print axioms planar_convection_eq_slice_derivs


/-- The native pressure gradient consists of the two scalar slice derivatives. -/
theorem planar_gradient_eq_slice_derivs (p : Euclidean.Space 2 → ℝ) (x y : ℝ)
    (hp : DifferentiableAt ℝ p (planarPoint x y)) :
    Euclidean.gradient p (planarPoint x y) =
      planarPoint (deriv (fun z => p (planarPoint z y)) x)
        (deriv (fun z => p (planarPoint x z)) y) := by
  rw [(planar_hasDerivAt_first hp).deriv, (planar_hasDerivAt_second hp).deriv]
  ext i
  fin_cases i <;> rfl

/-- The native Laplacian is the sum of the second derivatives of the
two real-coordinate slices. -/
theorem planar_laplacian_eq_slice_derivs (v : Euclidean.Field 2) (x y : ℝ)
    (hv : Differentiable ℝ v)
    (hx : DifferentiableAt ℝ (Euclidean.spatialDerivative v 0) (planarPoint x y))
    (hy : DifferentiableAt ℝ (Euclidean.spatialDerivative v 1) (planarPoint x y)) :
    Euclidean.laplacian v (planarPoint x y) =
      deriv (deriv (fun z => v (planarPoint z y))) x +
      deriv (deriv (fun z => v (planarPoint x z))) y := by
  have hx' : deriv (fun z => v (planarPoint z y)) =
      fun z => Euclidean.spatialDerivative v 0 (planarPoint z y) :=
    funext (fun z => (planar_hasDerivAt_first (hv (planarPoint z y))).deriv)
  have hy' : deriv (fun z => v (planarPoint x z)) =
      fun z => Euclidean.spatialDerivative v 1 (planarPoint x z) :=
    funext (fun z => (planar_hasDerivAt_second (hv (planarPoint x z))).deriv)
  rw [hx', hy', (planar_hasDerivAt_first hx).deriv, (planar_hasDerivAt_second hy).deriv]
  simp only [Euclidean.laplacian, Fin.sum_univ_two]

open scoped ContDiff

#print axioms planar_gradient_eq_slice_derivs
#print axioms planar_laplacian_eq_slice_derivs


/-- A native Euclidean evolution satisfies the planar coordinate momentum
equation and incompressibility on every active slice. -/
theorem planar_euclidean_evolution_equations {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) (t : ℝ) (ht : Euclidean.Active τ t) (x y : ℝ) :
    (deriv (fun z => u t (planarPoint z y) 0) x +
      deriv (fun z => u t (planarPoint x z) 1) y = 0) ∧
    (derivWithin (fun s => u s (planarPoint x y)) (Set.Ici 0) t +
      (u t (planarPoint x y) 0 • deriv (fun z => u t (planarPoint z y)) x +
       u t (planarPoint x y) 1 • deriv (fun z => u t (planarPoint x z)) y) +
      planarPoint (deriv (fun z => p t (planarPoint z y)) x)
        (deriv (fun z => p t (planarPoint x z)) y) =
      ν • (deriv (deriv (fun z => u t (planarPoint z y))) x +
        deriv (deriv (fun z => u t (planarPoint x z))) y)) := by
  have hs : ContDiff ℝ ∞ (u t) := by
    apply contDiffOn_univ.mp
    exact e.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)
  have hp : ContDiff ℝ ∞ (p t) := by
    apply contDiffOn_univ.mp
    exact e.pressure_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)
  have hds (i : Fin 2) : Differentiable ℝ (Euclidean.spatialDerivative (u t) i) := by
    unfold Euclidean.spatialDerivative
    have H := hs.fderiv_right (m := 1) (by decide)
    exact (H.clm_apply contDiff_const).differentiable (by simp)
  have hu := hs.differentiable (by simp)
  constructor
  · rw [← planar_divergence_eq_slice_derivs _ _ _ (hu _)]
    exact e.solenoidal t ht _
  · have eq := e.equation t ht (planarPoint x y)
    rw [planar_convection_eq_slice_derivs _ _ _ (hu _),
      planar_gradient_eq_slice_derivs _ _ _ (hp.differentiable (by simp) _),
      planar_laplacian_eq_slice_derivs _ _ _ hu (hds 0 _) (hds 1 _)] at eq
    exact eq

#print axioms planar_euclidean_evolution_equations


/-- For a smooth field, the two constant-direction derivatives commute.
This applies to spatial derivatives and to time-space derivatives taken
inside the native evolution interval. -/
theorem directional_derivatives_commute {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (a b : E) :
    fderiv ℝ (fun z => fderiv ℝ f z b) x a =
      fderiv ℝ (fun z => fderiv ℝ f z a) x b := by
  let eval (v : E) : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have he (v w : E) :
      fderiv ℝ (fun z => fderiv ℝ f z v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    exact congrArg (fun L : E →L[ℝ] F => L w)
      ((eval v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he b a, he a b]
  exact (hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)).eq a b

#print axioms directional_derivatives_commute


private noncomputable def planarD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 2) (f : Euclidean.Space 2 → F) (z : Euclidean.Space 2) : F :=
  fderiv ℝ f z (Euclidean.basis i)

private theorem planarD_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euclidean.Space 2 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (planarD i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem planarD_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Euclidean.Space 2 → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 2) :
    planarD i (fun z => f z + g z) = fun z => planarD i f z + planarD i g z := by
  funext z
  exact congrArg (fun L : Euclidean.Space 2 →L[ℝ] F => L (Euclidean.basis i))
    ((hf z).hasFDerivAt.add (hg z).hasFDerivAt).fderiv

private theorem planarD_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euclidean.Space 2 → F} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) :
    planarD i (planarD j f) = planarD j (planarD i f) :=
  funext (fun _z => directional_derivatives_commute hf.contDiffAt
    (Euclidean.basis i) (Euclidean.basis j))

private noncomputable def planarLap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euclidean.Space 2 → F) (z : Euclidean.Space 2) : F :=
  planarD 0 (planarD 0 f) z + planarD 1 (planarD 1 f) z

/-- Each planar directional derivative commutes with the Laplacian on
smooth fields. The difference of the two scalar curl components therefore
has the Laplacian obtained from the curl of the momentum diffusion. -/
theorem planarD_laplacian_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euclidean.Space 2 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    planarD i (planarLap f) = planarLap (planarD i f) := by
  unfold planarLap
  rw [planarD_add
    ((planarD_smooth (planarD_smooth hf 0) 0).differentiable (by simp))
    ((planarD_smooth (planarD_smooth hf 1) 1).differentiable (by simp)),
    planarD_comm (planarD_smooth hf 0) i 0, planarD_comm (planarD_smooth hf 1) i 1,
    planarD_comm hf i 0, planarD_comm hf i 1]

#print axioms planarD_laplacian_comm


private theorem planarD_sub {f g : Euclidean.Space 2 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2) :
    planarD i (fun z => f z - g z) = fun z => planarD i f z - planarD i g z := by
  funext z
  exact congrArg (fun L : Euclidean.Space 2 →L[ℝ] ℝ => L (Euclidean.basis i))
    ((hf z).hasFDerivAt.sub (hg z).hasFDerivAt).fderiv

/-- The two mixed pressure derivatives cancel in the curl of the gradient. -/
theorem planar_curl_pressure_zero {p : Euclidean.Space 2 → ℝ} (hp : ContDiff ℝ ∞ p)
    (z : Euclidean.Space 2) :
    planarD 0 (planarD 1 p) z - planarD 1 (planarD 0 p) z = 0 := by
  rw [planarD_comm hp 0 1, sub_self]

/-- Curl of componentwise momentum diffusion is scalar vorticity diffusion. -/
theorem planar_curl_diffusion {u v : Euclidean.Space 2 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : Euclidean.Space 2) :
    planarD 0 (planarLap v) z - planarD 1 (planarLap u) z =
      planarLap (fun x => planarD 0 v x - planarD 1 u x) z := by
  rw [planarD_laplacian_comm hv, planarD_laplacian_comm hu]
  have hsub {f g : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f)
      (hg : ContDiff ℝ ∞ g) (i : Fin 2) :=
    planarD_sub (hf.differentiable (by simp)) (hg.differentiable (by simp)) i
  simp only [planarLap, hsub (planarD_smooth hv 0) (planarD_smooth hu 1),
    hsub (planarD_smooth (planarD_smooth hv 0) 0) (planarD_smooth (planarD_smooth hu 1) 0),
    hsub (planarD_smooth (planarD_smooth hv 0) 1) (planarD_smooth (planarD_smooth hu 1) 1)]
  ring

#print axioms planar_curl_pressure_zero
#print axioms planar_curl_diffusion


private theorem planarD_mul {f g : Euclidean.Space 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (z : Euclidean.Space 2) :
    planarD i (fun x => f x * g x) z =
      planarD i f z * g z + f z * planarD i g z := by
  have hd := ((hf.differentiable (by simp) z).hasFDerivAt.mul
    (hg.differentiable (by simp) z).hasFDerivAt).fderiv
  unfold planarD
  rw [show (fun x => f x * g x) = f * g from rfl, hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Taking the spatial curl of smooth planar momentum yields vorticity
transport with scalar diffusion. The functions ut and vt are the
momentum time-derivative components at the fixed time. -/
theorem planar_vorticity_of_momentum
    (ν : ℝ) (u v ut vt p : Euclidean.Space 2 → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hut : ContDiff ℝ ∞ ut)
    (hvt : ContDiff ℝ ∞ vt) (hp : ContDiff ℝ ∞ p)
    (hdiv : ∀ z, planarD 0 u z + planarD 1 v z = 0)
    (hmU : ∀ z, ut z + (u z * planarD 0 u z + v z * planarD 1 u z) +
      planarD 0 p z = ν * planarLap u z)
    (hmV : ∀ z, vt z + (u z * planarD 0 v z + v z * planarD 1 v z) +
      planarD 1 p z = ν * planarLap v z)
    (z : Euclidean.Space 2) :
    let vort := fun x => planarD 0 v x - planarD 1 u x
    planarD 0 vt z - planarD 1 ut z + u z * planarD 0 vort z + v z * planarD 1 vort z =
      ν * planarLap vort z := by
  dsimp only
  have add {f g : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (i : Fin 2) := planarD_add (hf.differentiable (by simp)) (hg.differentiable (by simp)) i
  have mul := @planarD_mul
  have smoothLap {f : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (planarLap f) :=
    (planarD_smooth (planarD_smooth hf 0) 0).add (planarD_smooth (planarD_smooth hf 1) 1)
  have scalar {f : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
      planarD i (fun x => ν * f x) z = ν * planarD i f z := by
    rw [mul contDiff_const hf]
    simp [planarD]
  have hx := congrArg (fun f => planarD 0 f z) (funext hmV)
  have hy := congrArg (fun f => planarD 1 f z) (funext hmU)
  change planarD 0 (fun x => vt x + (u x * planarD 0 v x + v x * planarD 1 v x) +
      planarD 1 p x) z = planarD 0 (fun x => ν * planarLap v x) z at hx
  change planarD 1 (fun x => ut x + (u x * planarD 0 u x + v x * planarD 1 u x) +
      planarD 0 p x) z = planarD 1 (fun x => ν * planarLap u x) z at hy
  rw [add (hvt.add ((hu.mul (planarD_smooth hv 0)).add (hv.mul (planarD_smooth hv 1))))
      (planarD_smooth hp 1),
    add hvt ((hu.mul (planarD_smooth hv 0)).add (hv.mul (planarD_smooth hv 1))),
    add (hu.mul (planarD_smooth hv 0)) (hv.mul (planarD_smooth hv 1))] at hx
  dsimp only at hx
  rw [mul hu (planarD_smooth hv 0), mul hv (planarD_smooth hv 1), scalar (smoothLap hv)] at hx
  rw [add (hut.add ((hu.mul (planarD_smooth hu 0)).add (hv.mul (planarD_smooth hu 1))))
      (planarD_smooth hp 0),
    add hut ((hu.mul (planarD_smooth hu 0)).add (hv.mul (planarD_smooth hu 1))),
    add (hu.mul (planarD_smooth hu 0)) (hv.mul (planarD_smooth hu 1))] at hy
  dsimp only at hy
  rw [mul hu (planarD_smooth hu 0), mul hv (planarD_smooth hu 1), scalar (smoothLap hu)] at hy
  rw [planarD_comm hp 0 1] at hx
  rw [planarD_comm hu 1 0] at hy
  have hw (i : Fin 2) := planarD_sub ((planarD_smooth hv 0).differentiable (by simp))
    ((planarD_smooth hu 1).differentiable (by simp)) i
  rw [hw 0, hw 1, planarD_comm hv 1 0, ← planar_curl_diffusion hu hv]
  exact planar_vorticity_equation_of_differentiated_momentum ν
    (u z) (v z) (planarD 0 u z) (planarD 1 u z) (planarD 0 v z) (planarD 1 v z)
    (planarD 0 (planarD 0 v) z) (planarD 0 (planarD 1 v) z)
    (planarD 0 (planarD 1 u) z) (planarD 1 (planarD 1 u) z)
    (planarD 0 vt z) (planarD 1 ut z) (planarD 0 (planarLap v) z)
    (planarD 1 (planarLap u) z) (planarD 1 (planarD 0 p) z)
    (hdiv z) (by linarith only [hx]) (by linarith only [hy])

#print axioms planar_vorticity_of_momentum


private noncomputable def planarTimeD (f : ℝ × Euclidean.Space 2 → ℝ)
    (z : ℝ × Euclidean.Space 2) : ℝ := fderiv ℝ f z (1, 0)

private noncomputable def planarSpaceD (i : Fin 2) (f : ℝ × Euclidean.Space 2 → ℝ)
    (z : ℝ × Euclidean.Space 2) : ℝ := fderiv ℝ f z (0, Euclidean.basis i)

private theorem planar_time_slice_hasDerivAt {f : ℝ × Euclidean.Space 2 → ℝ}
    {t : ℝ} {x : Euclidean.Space 2} (hf : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s => f (s,x)) (planarTimeD f (t,x)) t := by
  have hc := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hf.hasFDerivAt.comp_hasDerivAt t hc

private theorem planar_space_slice_D {f : ℝ × Euclidean.Space 2 → ℝ}
    {t : ℝ} {x : Euclidean.Space 2} (hf : DifferentiableAt ℝ f (t,x)) (i : Fin 2) :
    planarD i (fun y => f (t,y)) x = planarSpaceD i f (t,x) := by
  have hc := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  exact congrArg (fun L : Euclidean.Space 2 →L[ℝ] ℝ => L (Euclidean.basis i))
    (hf.hasFDerivAt.comp x hc).fderiv

/-- On an interior time interval, the time derivative of a spatial
directional derivative equals the spatial derivative of the time derivative. -/
theorem planar_time_space_commute
    {f : ℝ × Euclidean.Space 2 → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f (I ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ I) (x : Euclidean.Space 2) (i : Fin 2) :
    HasDerivAt (fun s => planarD i (fun y => f (s,y)) x)
      (planarD i (fun y => planarTimeD f (t,y)) x) t := by
  have atPoint (s : ℝ) (hs : s ∈ I) (y : Euclidean.Space 2) :
      ContDiffAt ℝ ∞ f (s,y) :=
    hf.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ _⟩)
  have spatial : ContDiffAt ℝ 1 (planarSpaceD i f) (t,x) :=
    ((atPoint t ht x).fderiv_right (by decide)).clm_apply contDiffAt_const
  have temporal : ContDiffAt ℝ 1 (planarTimeD f) (t,x) :=
    ((atPoint t ht x).fderiv_right (by decide)).clm_apply contDiffAt_const
  have hc := planar_time_slice_hasDerivAt (spatial.differentiableAt (by decide))
  rw [planar_space_slice_D (temporal.differentiableAt (by decide))]
  change HasDerivAt (fun s => planarD i (fun y => f (s,y)) x)
    (fderiv ℝ (planarTimeD f) (t,x) (0, Euclidean.basis i)) t
  unfold planarTimeD
  rw [directional_derivatives_commute (atPoint t ht x) (0, Euclidean.basis i) (1, 0)]
  apply hc.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds ht] with s hs
  exact planar_space_slice_D ((atPoint s hs x).differentiableAt (by simp)) i

#print axioms planar_time_space_commute


/-- Smooth scalar momentum on an open time interval yields the actual
time derivative of scalar vorticity, together with its transport equation. -/
theorem planar_vorticity_of_spacetime_momentum
    (ν : ℝ) (u v p : ℝ × Euclidean.Space 2 → ℝ)
    {I : Set ℝ} (hI : IsOpen I)
    (hu : ContDiffOn ℝ ∞ u (I ×ˢ Set.univ))
    (hv : ContDiffOn ℝ ∞ v (I ×ˢ Set.univ))
    (hp : ContDiffOn ℝ ∞ p (I ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ I)
    (hdiv : ∀ z, planarD 0 (fun x => u (t,x)) z + planarD 1 (fun x => v (t,x)) z = 0)
    (hmU : ∀ z, planarTimeD u (t,z) +
      (u (t,z) * planarD 0 (fun x => u (t,x)) z + v (t,z) * planarD 1 (fun x => u (t,x)) z) +
      planarD 0 (fun x => p (t,x)) z = ν * planarLap (fun x => u (t,x)) z)
    (hmV : ∀ z, planarTimeD v (t,z) +
      (u (t,z) * planarD 0 (fun x => v (t,x)) z + v (t,z) * planarD 1 (fun x => v (t,x)) z) +
      planarD 1 (fun x => p (t,x)) z = ν * planarLap (fun x => v (t,x)) z)
    (z : Euclidean.Space 2) :
    let vort (s : ℝ) (x : Euclidean.Space 2) :=
      planarD 0 (fun y => v (s,y)) x - planarD 1 (fun y => u (s,y)) x
    HasDerivAt (fun s => vort s z)
      (ν * planarLap (vort t) z - u (t,z) * planarD 0 (vort t) z -
        v (t,z) * planarD 1 (vort t) z) t := by
  dsimp only
  have slice {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ Set.univ)) :
      ContDiff ℝ ∞ (fun x => f (t,x)) := by
    exact contDiffOn_univ.mp
      (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht, Set.mem_univ _⟩))
  have timeSlice {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ Set.univ)) :
      ContDiff ℝ ∞ (fun x => planarTimeD f (t,x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have H : ContDiffAt ℝ ∞ f (t,x) :=
      hf.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
    have D : ContDiffAt ℝ ∞ (planarTimeD f) (t,x) :=
      (H.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact D.comp x ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have he := planar_vorticity_of_momentum ν _ _ _ _ _
    (slice hu) (slice hv) (timeSlice hu) (timeSlice hv) (slice hp) hdiv hmU hmV z
  have hd := (planar_time_space_commute hI hv ht z 0).sub
    (planar_time_space_commute hI hu ht z 1)
  convert hd using 1 <;> try rfl
  linarith only [he]

#print axioms planar_vorticity_of_spacetime_momentum


/-- A native two-dimensional whole-space evolution satisfies the scalar
vorticity equation at every positive, preterminal time. -/
theorem planar_euclidean_vorticity {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) {t : ℝ} (ht : 0 < t)
    (htτ : ENNReal.ofReal t < τ) (z : Euclidean.Space 2) :
    let comp (i : Fin 2) (s : ℝ) (x : Euclidean.Space 2) := u s x i
    let vort (s : ℝ) (x : Euclidean.Space 2) :=
      planarD 0 (comp 1 s) x - planarD 1 (comp 0 s) x
    HasDerivAt (fun s => vort s z)
      (ν * planarLap (vort t) z - comp 0 t z * planarD 0 (vort t) z -
        comp 1 t z * planarD 1 (vort t) z) t := by
  let I := {s : ℝ | 0 < s ∧ ENNReal.ofReal s < τ}
  have hI : IsOpen I := isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)
  have htI : t ∈ I := ⟨ht, htτ⟩
  let U (q : ℝ × Euclidean.Space 2) := u q.1 q.2
  let proj (i : Fin 2) : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hU : ContDiffOn ℝ ∞ U (I ×ˢ Set.univ) :=
    e.velocity_smooth.mono (fun _ h => ⟨h.1.1.le, h.1.2⟩)
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × Euclidean.Space 2 => p q.1 q.2) (I ×ˢ Set.univ) :=
    e.pressure_smooth.mono (fun _ h => ⟨h.1.1.le, h.1.2⟩)
  have hS : ContDiff ℝ ∞ (u t) :=
    contDiffOn_univ.mp
      (hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨htI, Set.mem_univ _⟩))
  have projectD {f : Euclidean.Space 2 → Euclidean.Space 2} (hf : Differentiable ℝ f)
      (i j : Fin 2) : planarD j (fun x => f x i) = fun x => planarD j f x i := by
    funext x
    exact congrArg (fun L : Euclidean.Space 2 →L[ℝ] ℝ => L (Euclidean.basis j))
      ((proj i).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  have hproj (i : Fin 2) : ContDiffOn ℝ ∞ (fun q => (U q) i) (I ×ˢ Set.univ) :=
    (proj i).contDiff.comp_contDiffOn hU
  have hd (x : Euclidean.Space 2) : DifferentiableAt ℝ U (t,x) :=
    (hU.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨htI, Set.mem_univ _⟩)).differentiableAt (by simp)
  have mom (i : Fin 2) (x : Euclidean.Space 2) :
      planarTimeD (fun q => (U q) i) (t,x) +
      (u t x 0 * planarD 0 (fun y => u t y i) x + u t x 1 * planarD 1 (fun y => u t y i) x) +
      planarD i (p t) x = ν * planarLap (fun y => u t y i) x := by
    have H := congrArg (proj i) (e.equation t ⟨ht.le, htτ⟩ x)
    have htime := (hd x).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have htder : derivWithin (fun s => u s x) (Set.Ici 0) t =
        fderiv ℝ U (t,x) (1,0) :=
      htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ t ht.le)
    have htproj := congrArg (fun L : (ℝ × Euclidean.Space 2) →L[ℝ] ℝ => L (1,0))
      ((proj i).hasFDerivAt.comp (t,x) (hd x).hasFDerivAt).fderiv
    have hvect : u t x = u t x 0 • Euclidean.basis 0 + u t x 1 • Euclidean.basis 1 := by
      ext j
      fin_cases j <;> simp [Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
    have hconv := congrArg (fderiv ℝ (u t) x) hvect
    rw [map_add, map_smul, map_smul] at hconv
    rw [htder, hconv, map_add, map_add, map_add, map_smul, map_smul, map_smul] at H
    simp only [planarLap, projectD (hS.differentiable (by simp)),
      projectD ((planarD_smooth hS 0).differentiable (by simp)),
      projectD ((planarD_smooth hS 1).differentiable (by simp))]
    rw [show planarTimeD (fun q => (U q) i) (t,x) = _ from htproj]
    have hD (j : Fin 2) : Euclidean.spatialDerivative (u t) j = planarD j (u t) := rfl
    simpa [proj, Euclidean.gradient, Euclidean.laplacian, hD,
      planarD, Fin.sum_univ_two, PiLp.add_apply] using H
  apply planar_vorticity_of_spacetime_momentum ν _ _ _ hI (hproj 0) (hproj 1) hP htI
  · intro x
    rw [projectD (hS.differentiable (by simp)), projectD (hS.differentiable (by simp))]
    simpa [Euclidean.divergence, Euclidean.spatialDerivative, planarD, Fin.sum_univ_two] using
      e.solenoidal t ⟨ht.le, htτ⟩ x
  · exact mom 0
  · exact mom 1

#print axioms planar_euclidean_vorticity


private theorem planar_torus_D (f : Periodic.Torus 2 → ℝ)
    (x : Euclidean.Space 2) (j : Fin 2)
    (hf : DifferentiableAt ℝ (fun y => f (Periodic.quotientPoint y)) x) :
    Periodic.coordinateDerivative f j (Periodic.quotientPoint x) =
      planarD j (fun y => f (Periodic.quotientPoint y)) x := by
  let v := Euclidean.basis j
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hpath := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hquot (r : ℝ) : Periodic.quotientPoint (x + r • v) =
      Function.update (Periodic.quotientPoint x) j
        (Periodic.quotientPoint x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v, Euclidean.basis, Periodic.quotientPoint, PiLp.add_apply, PiLp.smul_apply]
    · simp [v, Euclidean.basis, Periodic.quotientPoint, PiLp.add_apply, PiLp.smul_apply, hi]
  unfold Periodic.coordinateDerivative
  simp_rw [← hquot]
  exact hpath.deriv

theorem planar_coordinateDerivative_eq_fderiv (f : Periodic.Torus 2 → ℝ)
    (x : Euclidean.Space 2) (j : Fin 2)
    (hf : DifferentiableAt ℝ (fun y => f (Periodic.quotientPoint y)) x) :
    Periodic.coordinateDerivative f j (Periodic.quotientPoint x) =
      fderiv ℝ (fun y => f (Periodic.quotientPoint y)) x (Euclidean.basis j) :=
  planar_torus_D f x j hf

private theorem planar_torus_DD (f : Periodic.Torus 2 → ℝ)
    (x : Euclidean.Space 2) (j k : Fin 2)
    (hf : ContDiff ℝ ∞ (fun y => f (Periodic.quotientPoint y))) :
    Periodic.coordinateDerivative (fun y => Periodic.coordinateDerivative f j y)
        k (Periodic.quotientPoint x) =
      planarD k (planarD j (fun y => f (Periodic.quotientPoint y))) x := by
  have heq : (fun y : Euclidean.Space 2 =>
      Periodic.coordinateDerivative f j (Periodic.quotientPoint y)) =
      planarD j (fun y => f (Periodic.quotientPoint y)) :=
    funext (fun y => planar_torus_D f y j (hf.differentiable (by simp) y))
  have hg : DifferentiableAt ℝ (fun y : Euclidean.Space 2 =>
      Periodic.coordinateDerivative f j (Periodic.quotientPoint y)) x := by
    rw [heq]
    exact (planarD_smooth hf j).differentiable (by simp) x
  rw [planar_torus_D _ x k hg, heq]

/-- Every interior slice of a native two-dimensional periodic solution
satisfies scalar vorticity transport and diffusion on its Euclidean lift. -/
theorem planar_periodic_vorticity {ν T : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (e : Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : 0 < t) (htT : t < T)
    (z : Euclidean.Space 2) :
    let comp (i : Fin 2) (s : ℝ) (x : Euclidean.Space 2) := u s (Periodic.quotientPoint x) i
    let vort (s : ℝ) (x : Euclidean.Space 2) :=
      planarD 0 (comp 1 s) x - planarD 1 (comp 0 s) x
    HasDerivAt (fun s => vort s z)
      (ν * planarLap (vort t) z - comp 0 t z * planarD 0 (vort t) z -
        comp 1 t z * planarD 1 (vort t) z) t := by
  let I := Set.Ioo (0 : ℝ) T
  have htI : t ∈ I := ⟨ht, htT⟩
  let U (q : ℝ × Euclidean.Space 2) := u q.1 (Periodic.quotientPoint q.2)
  let P (q : ℝ × Euclidean.Space 2) := p q.1 (Periodic.quotientPoint q.2)
  let proj (i : Fin 2) : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hU : ContDiffOn ℝ ∞ U (I ×ˢ Set.univ) :=
    e.smooth_velocity.mono (fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩)
  have hP : ContDiffOn ℝ ∞ P (I ×ˢ Set.univ) :=
    e.smooth_pressure.mono (fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩)
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun q => U q i) (I ×ˢ Set.univ) :=
    (proj i).contDiff.comp_contDiffOn hU
  have slice {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ Set.univ)) :
      ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp
      (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨htI, Set.mem_univ _⟩))
  have mom (i : Fin 2) (x : Euclidean.Space 2) :
      planarTimeD (fun q => U q i) (t,x) +
      (U (t,x) 0 * planarD 0 (fun y => U (t,y) i) x +
       U (t,x) 1 * planarD 1 (fun y => U (t,y) i) x) +
      planarD i (fun y => P (t,y)) x = ν * planarLap (fun y => U (t,y) i) x := by
    have H := e.equation t ⟨ht.le, htT⟩ (Periodic.quotientPoint x) i
    have hc : ContDiffAt ℝ ∞ (fun q => U q i) (t,x) :=
      (hcomp i).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htI, Set.mem_univ _⟩)
    have htime := planar_time_slice_hasDerivAt (hc.differentiableAt (by simp))
    have htder := htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)
    change derivWithin (fun s => U (s,x) i) (Set.Ici 0) t = _ at htder
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at H
    rw [planar_torus_D _ x 0 ((slice (hcomp i)).differentiable (by simp) x),
      planar_torus_D _ x 1 ((slice (hcomp i)).differentiable (by simp) x),
      planar_torus_D _ x i ((slice hP).differentiable (by simp) x),
      planar_torus_DD _ x 0 0 (slice (hcomp i)),
      planar_torus_DD _ x 1 1 (slice (hcomp i))] at H
    rw [← htder]
    exact H
  apply planar_vorticity_of_spacetime_momentum ν _ _ P isOpen_Ioo (hcomp 0) (hcomp 1) hP htI
  · intro x
    have h := e.solenoidal t ⟨ht.le, htT⟩ (Periodic.quotientPoint x)
    unfold Periodic.divergence at h
    rw [Fin.sum_univ_two, planar_torus_D _ x 0 ((slice (hcomp 0)).differentiable (by simp) x),
      planar_torus_D _ x 1 ((slice (hcomp 1)).differentiable (by simp) x)] at h
    exact h
  · exact mom 0
  · exact mom 1

#print axioms planar_periodic_vorticity


private noncomputable def planarPeriodicComp (u : Physical.Velocity 2) (i : Fin 2)
    (t : ℝ) (x : Euclidean.Space 2) : ℝ := u t (Periodic.quotientPoint x) i

private noncomputable def planarPeriodicVort (u : Physical.Velocity 2)
    (t : ℝ) (x : Euclidean.Space 2) : ℝ :=
  planarD 0 (planarPeriodicComp u 1 t) x - planarD 1 (planarPeriodicComp u 0 t) x

private theorem planar_pullback_partial_first {f : Euclidean.Space 2 → ℝ}
    (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun z => f (planarPoint z y)) (planarD 0 f (planarPoint x y)) x :=
  planar_hasDerivAt_first (hf (planarPoint x y))

private theorem planar_pullback_partial_second {f : Euclidean.Space 2 → ℝ}
    (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun z => f (planarPoint x z)) (planarD 1 f (planarPoint x y)) y :=
  planar_hasDerivAt_second (hf (planarPoint x y))

private noncomputable abbrev planarSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))

/-- The native periodic vorticity equation gives spatial enstrophy
dissipation on its unit square at every interior time. -/
theorem planar_periodic_native_enstrophy_rate {ν T : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (e : Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : 0 < t) (htT : t < T) :
    let w := planarPeriodicVort u
    (∫ z, (w t (planarPoint z.1 z.2) * deriv (fun s => w s (planarPoint z.1 z.2)) t)
      ∂planarSquareMeasure) =
      -ν * ∫ z, (planarD 0 (w t) (planarPoint z.1 z.2) ^ 2 +
        planarD 1 (w t) (planarPoint z.1 z.2) ^ 2) ∂planarSquareMeasure := by
  dsimp only
  let U := planarPeriodicComp u 0 t
  let V := planarPeriodicComp u 1 t
  let w := planarPeriodicVort u t
  have slice : ContDiff ℝ ∞ (fun x : Euclidean.Space 2 => u t (Periodic.quotientPoint x)) :=
    contDiffOn_univ.mp (e.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨⟨ht.le, htT⟩, Set.mem_univ _⟩))
  have hs (i : Fin 2) : ContDiff ℝ ∞ (planarPeriodicComp u i t) := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact proj.contDiff.comp slice
  have hw : ContDiff ℝ ∞ w := (planarD_smooth (hs 1) 0).sub (planarD_smooth (hs 0) 1)
  let rate (x : Euclidean.Space 2) := ν * planarLap w x - U x * planarD 0 w x - V x * planarD 1 w x
  have rateEq (x : Euclidean.Space 2) : deriv (fun s => planarPeriodicVort u s x) t = rate x :=
    (planar_periodic_vorticity e ht htT x).deriv
  simp_rw [rateEq]
  let pull (f : Euclidean.Space 2 → ℝ) (z : ℝ × ℝ) := f (planarPoint z.1 z.2)
  have cp : Continuous (fun z : ℝ × ℝ => planarPoint z.1 z.2) := by
    unfold planarPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have pc {f : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (pull f) :=
    hf.continuous.comp cp
  have per (i : Fin 2) := planar_torus_pullback_periodic (fun x => u t x i)
  have vx := planar_periodic_partial_x (pull V) (pull (planarD 0 V)) (per 1).1 (per 1).2
    (planar_pullback_partial_first ((hs 1).differentiable (by simp)))
  have uy := planar_periodic_partial_y (pull U) (pull (planarD 1 U)) (per 0).1 (per 0).2
    (planar_pullback_partial_second ((hs 0).differentiable (by simp)))
  have wxp (y : ℝ) : Function.Periodic (fun x => w (planarPoint x y)) 1 :=
    (vx.1 y).sub (uy.1 y)
  have wyp (x : ℝ) : Function.Periodic (fun y => w (planarPoint x y)) 1 :=
    (vx.2 x).sub (uy.2 x)
  have wx := planar_periodic_partial_x (pull w) (pull (planarD 0 w)) wxp wyp
    (planar_pullback_partial_first (hw.differentiable (by simp)))
  have wy := planar_periodic_partial_y (pull w) (pull (planarD 1 w)) wxp wyp
    (planar_pullback_partial_second (hw.differentiable (by simp)))
  apply planar_periodic_enstrophy_rate ν (pull U) (pull V)
    (pull (planarD 0 U)) (pull (planarD 1 V)) (pull w) (pull rate)
    (pull (planarD 0 w)) (pull (planarD 1 w))
    (pull (planarD 0 (planarD 0 w))) (pull (planarD 1 (planarD 1 w)))
    (planar_pullback_partial_first (hw.differentiable (by simp)))
    (planar_pullback_partial_second (hw.differentiable (by simp)))
    (planar_pullback_partial_first ((planarD_smooth hw 0).differentiable (by simp)))
    (planar_pullback_partial_second ((planarD_smooth hw 1).differentiable (by simp)))
    (planar_pullback_partial_first ((hs 0).differentiable (by simp)))
    (planar_pullback_partial_second ((hs 1).differentiable (by simp)))
  · intro y
    simpa [pull, U, planarPeriodicComp, planarPoint] using (per 0).1 y 0
  · intro x
    simpa [pull, V, planarPeriodicComp, planarPoint] using (per 1).2 x 0
  · intro y
    exact ⟨by simpa using wxp y 0, by simpa using wx.1 y 0⟩
  · intro x
    exact ⟨by simpa using wyp x 0, by simpa using wy.2 x 0⟩
  · have hlap : ContDiff ℝ ∞ (planarLap w) :=
      (planarD_smooth (planarD_smooth hw 0) 0).add (planarD_smooth (planarD_smooth hw 1) 1)
    have hr : ContDiff ℝ ∞ rate :=
      ((contDiff_const.mul hlap).sub ((hs 0).mul (planarD_smooth hw 0))).sub
        ((hs 1).mul (planarD_smooth hw 1))
    exact ⟨pc (planarD_smooth (hs 0) 0), pc (planarD_smooth (hs 1) 1), pc (hs 0), pc (hs 1),
      pc hw, pc hr, pc (planarD_smooth hw 0), pc (planarD_smooth hw 1),
      pc (planarD_smooth (planarD_smooth hw 0) 0), pc (planarD_smooth (planarD_smooth hw 1) 1)⟩
  · intro z
    have H := e.solenoidal t ⟨ht.le, htT⟩ (Periodic.quotientPoint (planarPoint z.1 z.2))
    unfold Periodic.divergence at H
    rw [Fin.sum_univ_two, planar_torus_D _ _ 0 ((hs 0).differentiable (by simp) _),
      planar_torus_D _ _ 1 ((hs 1).differentiable (by simp) _)] at H
    exact H
  · intro z
    simp only [pull, rate, planarLap]
    ring

#print axioms planar_periodic_native_enstrophy_rate


/-- Joint continuity of a time derivative on a neighborhood of a time
slice allows differentiation under the unit-square integral. -/
theorem planar_square_hasDerivAt_integral
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (F G : ℝ → ℝ × ℝ → ℝ)
    (hF : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (I ×ˢ Set.univ))
    (hG : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (I ×ˢ Set.univ))
    (hd : ∀ s ∈ I, ∀ z, HasDerivAt (fun r => F r z) (G s z) s) :
    HasDerivAt (fun s => ∫ z, F s z ∂planarSquareMeasure)
      (∫ z, G t z ∂planarSquareMeasure) t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let J := Set.Icc (t - ε / 2) (t + ε / 2)
  have hJI : J ⊆ I := by
    intro s hs
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hn : J ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  let K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hGK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (J ×ˢ K) :=
    hG.mono (fun _ hz => ⟨hJI hz.1, Set.mem_univ _⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hGK
  have slice {f : ℝ → ℝ × ℝ → ℝ}
      (hf : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (I ×ˢ Set.univ))
      {s : ℝ} (hs : s ∈ I) : Continuous (f s) :=
    continuousOn_univ.mp
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hs, Set.mem_univ _⟩))
  have hbound : ∀ᵐ z ∂planarSquareMeasure, ∀ s ∈ J, ‖G s z‖ ≤ C := by
    change ∀ᵐ z ∂((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))),
      ∀ s ∈ J, ‖G s z‖ ≤ C
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards with z hz s hs
    exact hC (s,z) ⟨hs, ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Filter.Eventually.mono (hI.mem_nhds ht) (fun _ hs => (slice hF hs).aestronglyMeasurable))
    (memLp_one_iff_integrable.mp (memLp_unit_square _ (slice hF ht) 1))
    (slice hG ht).aestronglyMeasurable hbound (integrable_const C)
    (Filter.Eventually.of_forall (fun z s hs => hd s (hJI hs) z))).2

#print axioms planar_square_hasDerivAt_integral


/-- The periodic enstrophy integral is differentiable at every interior
time, with derivative equal to negative viscous dissipation. -/
theorem planar_periodic_native_enstrophy_hasDerivAt {ν T : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (e : Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : 0 < t) (htT : t < T) :
    let w := planarPeriodicVort u
    HasDerivAt (fun s => ∫ z, (w s (planarPoint z.1 z.2)) ^ 2 / 2 ∂planarSquareMeasure)
      (-ν * ∫ z, (planarD 0 (w t) (planarPoint z.1 z.2) ^ 2 +
        planarD 1 (w t) (planarPoint z.1 z.2) ^ 2) ∂planarSquareMeasure) t := by
  dsimp only
  let I := Set.Ioo (0 : ℝ) T
  let Ω := I ×ˢ (Set.univ : Set (Euclidean.Space 2))
  let w := planarPeriodicVort u
  let U (i : Fin 2) (q : ℝ × Euclidean.Space 2) := planarPeriodicComp u i q.1 q.2
  have hu (i : Fin 2) : ContDiffOn ℝ ∞ (U i) Ω := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact proj.contDiff.comp_contDiffOn
      (e.smooth_velocity.mono (fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩))
  let W := fun q => planarSpaceD 0 (U 1) q - planarSpaceD 1 (U 0) q
  have hs : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have point {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
      {q : ℝ × Euclidean.Space 2} (hq : q ∈ Ω) : ContDiffAt ℝ ∞ f q :=
    hf.contDiffAt (hs.mem_nhds hq)
  have ws : ContDiffOn ℝ ∞ W Ω := by
    intro q hq
    have H (i j : Fin 2) : ContDiffAt ℝ ∞ (planarSpaceD i (U j)) q :=
      ((point (hu j) hq).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact ((H 0 1).sub (H 1 0)).contDiffWithinAt
  have ts : ContDiffOn ℝ ∞ (planarTimeD W) Ω := by
    intro q hq
    exact (((point ws hq).fderiv_right (by simp)).clm_apply contDiffAt_const :
      ContDiffAt ℝ ∞ (planarTimeD W) q).contDiffWithinAt
  have eqw (s : ℝ) (hs : s ∈ I) (x : Euclidean.Space 2) : w s x = W (s,x) := by
    change planarD 0 (fun y => U 1 (s,y)) x - planarD 1 (fun y => U 0 (s,y)) x = _
    rw [planar_space_slice_D ((point (hu 1) (show (s,x) ∈ Ω from ⟨hs, Set.mem_univ _⟩)).differentiableAt (by simp)),
      planar_space_slice_D ((point (hu 0) (show (s,x) ∈ Ω from ⟨hs, Set.mem_univ _⟩)).differentiableAt (by simp))]
  have hd (s : ℝ) (hs : s ∈ I) (x : Euclidean.Space 2) :
      HasDerivAt (fun r => w r x) (planarTimeD W (s,x)) s := by
    apply (planar_time_slice_hasDerivAt
      ((point ws (show (s,x) ∈ Ω from ⟨hs, Set.mem_univ _⟩)).differentiableAt (by simp))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact eqw r hr x
  let Q (z : ℝ × ℝ) := planarPoint z.1 z.2
  have cq : Continuous Q := by
    unfold Q planarPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  let F (s : ℝ) (z : ℝ × ℝ) := w s (Q z) ^ 2 / 2
  let G (s : ℝ) (z : ℝ × ℝ) := w s (Q z) * planarTimeD W (s,Q z)
  have cw : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => w q.1 (Q q.2)) (I ×ˢ Set.univ) := by
    apply (ws.continuousOn.comp (continuous_fst.prodMk (cq.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)).congr
    exact fun q hq => eqw q.1 hq.1 (Q q.2)
  have ct : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => planarTimeD W (q.1,Q q.2)) (I ×ˢ Set.univ) :=
    ts.continuousOn.comp (continuous_fst.prodMk (cq.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hdiff (s : ℝ) (hs : s ∈ I) (z : ℝ × ℝ) :
      HasDerivAt (fun r => F r z) (G s z) s := by
    convert (((hd s hs (Q z)).pow 2).div_const 2) using 1 <;> try rfl
    simp only [G]
    ring
  have h := planar_square_hasDerivAt_integral isOpen_Ioo (show t ∈ I from ⟨ht, htT⟩)
    F G ((cw.pow 2).div_const 2) (cw.mul ct) hdiff
  have hG (z : ℝ × ℝ) : G t z = w t (Q z) * deriv (fun s => w s (Q z)) t := by
    rw [(hd t ⟨ht, htT⟩ (Q z)).deriv]
  simp_rw [hG] at h
  rw [planar_periodic_native_enstrophy_rate e ht htT] at h
  exact h

#print axioms planar_periodic_native_enstrophy_hasDerivAt


/-- Spatial slice derivatives stay smooth up to a time boundary. The
spatial direction lies in the constant-time slice, so the derivative
within the time slab restricts to the ordinary spatial derivative. -/
theorem planar_spatial_derivative_on_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {f : ℝ × Euclidean.Space 2 → F}
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ Set.univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euclidean.Space 2 =>
      fderiv ℝ (fun x => f (q.1,x)) q.2 (Euclidean.basis i)) (J ×ˢ Set.univ) := by
  let S := J ×ˢ (Set.univ : Set (Euclidean.Space 2))
  have hs : UniqueDiffOn ℝ S := hJ.prod uniqueDiffOn_univ
  have he (q : ℝ × Euclidean.Space 2) (hq : q ∈ S) :
      fderiv ℝ (fun x => f (q.1,x)) q.2 (Euclidean.basis i) =
        fderivWithin ℝ f S q (0, Euclidean.basis i) := by
    have H := (hf q hq).differentiableWithinAt (by simp)
    have hline := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hm : Set.MapsTo (fun x : Euclidean.Space 2 => (q.1,x)) Set.univ S :=
      fun x _ => ⟨hq.1, Set.mem_univ _⟩
    have hc := H.hasFDerivWithinAt.comp q.2 hline.hasFDerivWithinAt hm
    have hd := hc.hasFDerivAt (Filter.univ_mem : Set.univ ∈ nhds q.2)
    exact congrArg (fun L : Euclidean.Space 2 →L[ℝ] F => L (Euclidean.basis i)) hd.fderiv
  exact ((hf.fderivWithin hs (by simp)).clm_apply contDiffOn_const).congr he


private theorem planar_square_integral_continuousOn {H : ℝ} (F : ℝ → ℝ × ℝ → ℝ)
    (hf : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2)
      (Set.Icc 0 H ×ˢ Set.univ)) :
    ContinuousOn (fun s => ∫ z, F s z ∂planarSquareMeasure) (Set.Icc 0 H) := by
  let J := Set.Icc (0 : ℝ) H
  let K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (J ×ˢ K) :=
    hf.mono (fun _ hz => ⟨hz.1, Set.mem_univ _⟩)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hc
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : Continuous (F s) := continuousOn_univ.mp
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hs, Set.mem_univ _⟩))
    exact h.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change ∀ᵐ z ∂((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))),
      ‖F s z‖ ≤ C
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards with z hz
    exact hC (s,z) ⟨hs, ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩⟩
  · exact integrable_const C
  · filter_upwards with z
    exact (hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, Set.mem_univ _⟩)) t ht


/-- Native periodic enstrophy satisfies the exact viscous balance from
time zero on each compact preterminal time window. -/
theorem planar_periodic_native_enstrophy_window {ν T H : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (e : Periodic.ClassicalOn ν a u p T) (hν : 0 < ν) (hH : 0 < H) (hHT : H < T) :
    let w := planarPeriodicVort u
    let E (s : ℝ) := ∫ z, (w s (planarPoint z.1 z.2)) ^ 2 / 2 ∂planarSquareMeasure
    let D (s : ℝ) := ∫ z, (planarD 0 (w s) (planarPoint z.1 z.2) ^ 2 +
      planarD 1 (w s) (planarPoint z.1 z.2) ^ 2) ∂planarSquareMeasure
    ∀ t ∈ Set.Icc 0 H, E t + ν * (∫ s in 0..t, D s) = E 0 ∧
      E t ≤ E 0 ∧ (∫ s in 0..t, D s) ≤ E 0 / ν := by
  dsimp only
  let J := Set.Icc (0 : ℝ) H
  let S := J ×ˢ (Set.univ : Set (Euclidean.Space 2))
  let w := planarPeriodicVort u
  have hj : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hH
  have hu (i : Fin 2) : ContDiffOn ℝ ∞
      (fun q : ℝ × Euclidean.Space 2 => planarPeriodicComp u i q.1 q.2) S := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact proj.contDiff.comp_contDiffOn
      (e.smooth_velocity.mono (fun _ h => ⟨⟨h.1.1, h.1.2.trans_lt hHT⟩, h.2⟩))
  have hw : ContDiffOn ℝ ∞ (fun q : ℝ × Euclidean.Space 2 => w q.1 q.2) S :=
    (planar_spatial_derivative_on_slab hj (hu 1) 0).sub
      (planar_spatial_derivative_on_slab hj (hu 0) 1)
  have cq : Continuous (fun z : ℝ × ℝ => planarPoint z.1 z.2) := by
    unfold planarPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have pull {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f S) :
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f (q.1, planarPoint q.2.1 q.2.2))
        (J ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.prodMk (cq.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hE := planar_square_integral_continuousOn (H := H)
    (fun s z => (w s (planarPoint z.1 z.2)) ^ 2 / 2)
    (((pull hw).pow 2).div_const 2)
  have hD := planar_square_integral_continuousOn (H := H)
    (fun s z => planarD 0 (w s) (planarPoint z.1 z.2) ^ 2 +
      planarD 1 (w s) (planarPoint z.1 z.2) ^ 2)
    (((pull (planar_spatial_derivative_on_slab hj hw 0)).pow 2).add
      ((pull (planar_spatial_derivative_on_slab hj hw 1)).pow 2))
  apply planar_enstrophy_time_window ν H hν hH.le _ _ hE
  · intro t ht
    exact planar_periodic_native_enstrophy_hasDerivAt e ht.1 (ht.2.trans hHT)
  · exact (Set.uIcc_of_le hH.le ▸ hD).intervalIntegrable
  · intro t _
    exact integral_nonneg (fun _ => by positivity)
  · intro t _
    exact integral_nonneg (fun _ => by positivity)

#print axioms planar_periodic_native_enstrophy_window


private noncomputable def planarEuclideanVort (u : Euclidean.Velocity 2)
    (t : ℝ) (x : Euclidean.Space 2) : ℝ :=
  planarD 0 (fun y => u t y 1) x - planarD 1 (fun y => u t y 0) x

/-- Spatial enstrophy dissipation for a native whole-space evolution
under spatial L² bounds on vorticity derivatives and bounded velocity
components and their diagonal derivatives. -/
theorem planar_euclidean_native_enstrophy_rate {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) {t : ℝ} (ht : 0 < t)
    (htτ : ENNReal.ofReal t < τ)
    (hvel : ∀ i : Fin 2, MemLp (fun z : ℝ × ℝ => u t (planarPoint z.1 z.2) i)
      ⊤ (volume.prod volume))
    (hgrad : ∀ i : Fin 2, MemLp (fun z : ℝ × ℝ =>
      planarD i (fun x => u t x i) (planarPoint z.1 z.2)) ⊤ (volume.prod volume))
    (hw : MemLp (fun z : ℝ × ℝ => planarEuclideanVort u t (planarPoint z.1 z.2))
      2 (volume.prod volume))
    (hwD : ∀ i : Fin 2, MemLp (fun z : ℝ × ℝ =>
      planarD i (planarEuclideanVort u t) (planarPoint z.1 z.2)) 2 (volume.prod volume))
    (hwDD : ∀ i : Fin 2, MemLp (fun z : ℝ × ℝ =>
      planarD i (planarD i (planarEuclideanVort u t)) (planarPoint z.1 z.2)) 2 (volume.prod volume)) :
    let w := planarEuclideanVort u
    (∫ z, (w t (planarPoint z.1 z.2) * deriv (fun s => w s (planarPoint z.1 z.2)) t)
      ∂(volume.prod volume)) =
      -ν * ∫ z, (planarD 0 (w t) (planarPoint z.1 z.2) ^ 2 +
        planarD 1 (w t) (planarPoint z.1 z.2) ^ 2) ∂(volume.prod volume) := by
  dsimp only
  let V (i : Fin 2) (x : Euclidean.Space 2) := u t x i
  let w := planarEuclideanVort u t
  let pull (f : Euclidean.Space 2 → ℝ) (z : ℝ × ℝ) := f (planarPoint z.1 z.2)
  have slice : ContDiff ℝ ∞ (u t) :=
    contDiffOn_univ.mp (e.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht.le, htτ⟩))
  have hs (i : Fin 2) : ContDiff ℝ ∞ (V i) := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact proj.contDiff.comp slice
  have hws : ContDiff ℝ ∞ w := (planarD_smooth (hs 1) 0).sub (planarD_smooth (hs 0) 1)
  let rate (x : Euclidean.Space 2) := ν * planarLap w x -
    V 0 x * planarD 0 w x - V 1 x * planarD 1 w x
  have rateEq (x : Euclidean.Space 2) : deriv (fun s => planarEuclideanVort u s x) t = rate x :=
    (planar_euclidean_vorticity e ht htτ x).deriv
  simp_rw [rateEq]
  have hr : MemLp (pull rate) 2 (volume.prod volume) := by
    have hl := ((hwDD 0).add (hwDD 1)).const_mul ν
    have h0 := (hwD 0).mul (r := 2) (hvel 0)
    have h1 := (hwD 1).mul (r := 2) (hvel 1)
    exact (hl.sub h0).sub h1
  apply planar_whole_space_enstrophy_rate ν (pull (V 0)) (pull (V 1))
    (pull (planarD 0 (V 0))) (pull (planarD 1 (V 1))) (pull w) (pull rate)
    (pull (planarD 0 w)) (pull (planarD 1 w))
    (pull (planarD 0 (planarD 0 w))) (pull (planarD 1 (planarD 1 w)))
    (hvel 0) (hvel 1) (hgrad 0) (hgrad 1) hw hr (hwD 0) (hwD 1) (hwDD 0) (hwDD 1)
    (planar_pullback_partial_first (hws.differentiable (by simp)))
    (planar_pullback_partial_second (hws.differentiable (by simp)))
    (planar_pullback_partial_first ((planarD_smooth hws 0).differentiable (by simp)))
    (planar_pullback_partial_second ((planarD_smooth hws 1).differentiable (by simp)))
    (planar_pullback_partial_first ((hs 0).differentiable (by simp)))
    (planar_pullback_partial_second ((hs 1).differentiable (by simp)))
  · intro z
    have H := (planar_euclidean_evolution_equations e t ⟨ht.le, htτ⟩ z.1 z.2).1
    rw [(planar_pullback_partial_first ((hs 0).differentiable (by simp)) z.1 z.2).deriv,
      (planar_pullback_partial_second ((hs 1).differentiable (by simp)) z.1 z.2).deriv] at H
    exact H
  · intro z
    simp only [pull, rate, planarLap]
    ring

#print axioms planar_euclidean_native_enstrophy_rate


private theorem planarPoint_measurePreserving :
    MeasurePreserving (fun z : ℝ × ℝ => planarPoint z.1 z.2)
      (volume.prod volume) volume := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_finTwoArrow volume
  have ht := (PiLp.volume_preserving_toLp (Fin 2)).comp he.symm
  exact ht

private noncomputable def planarDerivatives (dirs : List (Fin 2))
    (f : Euclidean.Space 2 → ℝ) : Euclidean.Space 2 → ℝ :=
  match dirs with
  | [] => f
  | i :: rest => planarD i (planarDerivatives rest f)

private theorem planarDerivatives_smooth {f : Euclidean.Space 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (dirs : List (Fin 2)) : ContDiff ℝ ∞ (planarDerivatives dirs f) := by
  induction dirs with
  | nil => exact hf
  | cons i rest ih => exact planarD_smooth ih i

private theorem directionalDerivatives_ofReal (dirs : List (Fin 2))
    {f : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    directionalDerivatives (dirs.map Euclidean.basis) (fun x => (f x : ℂ)) =
      fun x => (planarDerivatives dirs f x : ℂ) := by
  induction dirs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, directionalDerivatives, ih, planarDerivatives]
    funext x
    exact congrArg (fun L : Euclidean.Space 2 →L[ℝ] ℂ => L (Euclidean.basis i))
      (Complex.ofRealCLM.hasFDerivAt.comp x
        ((planarDerivatives_smooth hf rest).differentiable (by simp) x).hasFDerivAt).fderiv

/-- The physical derivative bounds needed in the whole-space spatial
enstrophy identity follow from the native Fourier-moment contract. -/
theorem planar_euclidean_native_enstrophy_rate_of_moments {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) {t : ℝ} (ht : 0 < t)
    (htτ : ENNReal.ofReal t < τ) :
    let w := planarEuclideanVort u
    (∫ z, (w t (planarPoint z.1 z.2) * deriv (fun s => w s (planarPoint z.1 z.2)) t)
      ∂(volume.prod volume)) =
      -ν * ∫ z, (planarD 0 (w t) (planarPoint z.1 z.2) ^ 2 +
        planarD 1 (w t) (planarPoint z.1 z.2) ^ 2) ∂(volume.prod volume) := by
  have hc : ContDiff ℝ ∞ (u t) :=
    contDiffOn_univ.mp (e.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht.le, htτ⟩))
  have hs (i : Fin 2) : ContDiff ℝ ∞ (fun x => u t x i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Euclidean.Space 2 →L[ℝ] ℝ).contDiff.comp hc
  have hf (m : ℕ) : Euclidean.fieldMoment m (u t) < ⊤ := by
    obtain ⟨K, hK, hb⟩ := e.sobolev_windows m t ht.le htτ
    exact (hb t ⟨ht.le, le_rfl⟩).trans_lt hK
  have hLp (dirs : List (Fin 2)) (i : Fin 2) :
      MemLp (planarDerivatives dirs (fun x => u t x i)) 2 volume ∧
      MemLp (planarDerivatives dirs (fun x => u t x i)) ⊤ volume := by
    have hunit : ∀ b ∈ dirs.map Euclidean.basis, ‖b‖ ≤ 1 := by
      intro b hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      simp [Euclidean.basis, EuclideanSpace.single, PiLp.norm_single]
    have h := directionalDerivatives_memLp_of_fieldMoments
      (u t) (e.finite_slices t ⟨ht.le, htτ⟩) hc.continuous i hf (dirs.map Euclidean.basis) hunit
    rw [show Euclidean.vectorComponent (u t) i = (fun x => (u t x i : ℂ)) from rfl,
      directionalDerivatives_ofReal dirs (hs i)] at h
    have hm := (planarDerivatives_smooth (hs i) dirs).continuous.aestronglyMeasurable (μ := volume)
    exact ⟨h.1.of_le hm (Filter.Eventually.of_forall (fun x => by simp)),
      h.2.of_le hm (Filter.Eventually.of_forall (fun x => by simp))⟩
  have diff (dirs : List (Fin 2)) :
      MemLp (fun x => planarDerivatives (dirs ++ [0]) (fun y => u t y 1) x -
        planarDerivatives (dirs ++ [1]) (fun y => u t y 0) x) 2 volume :=
    (hLp (dirs ++ [0]) 1).1.sub (hLp (dirs ++ [1]) 0).1
  have curl (dirs : List (Fin 2)) :
      planarDerivatives dirs (planarEuclideanVort u t) =
        fun x => planarDerivatives (dirs ++ [0]) (fun y => u t y 1) x -
          planarDerivatives (dirs ++ [1]) (fun y => u t y 0) x := by
    induction dirs with
    | nil => rfl
    | cons i rest ih =>
      simp only [planarDerivatives, ih, List.cons_append]
      exact planarD_sub ((planarDerivatives_smooth (hs 1) _).differentiable (by simp))
        ((planarDerivatives_smooth (hs 0) _).differentiable (by simp)) i
  have curlLp (dirs : List (Fin 2)) : MemLp (planarDerivatives dirs (planarEuclideanVort u t)) 2 volume :=
    curl dirs ▸ diff dirs
  apply planar_euclidean_native_enstrophy_rate e ht htτ
  · intro i
    exact (hLp [] i).2.comp_measurePreserving planarPoint_measurePreserving
  · intro i
    exact (hLp [i] i).2.comp_measurePreserving planarPoint_measurePreserving
  · exact (curlLp []).comp_measurePreserving planarPoint_measurePreserving
  · intro i
    exact (curlLp [i]).comp_measurePreserving planarPoint_measurePreserving
  · intro i
    exact (curlLp [i,i]).comp_measurePreserving planarPoint_measurePreserving

#print axioms planar_euclidean_native_enstrophy_rate_of_moments


/-- Pointwise time integration followed by Fubini gives the integrated
balance on a noncompact spatial domain from a uniform L¹ bound on the rate. -/
theorem planar_balance_via_fubini {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {t : ℝ} (ht : 0 ≤ t) (F G : ℝ → X → ℝ)
    (hm : AEStronglyMeasurable (fun z : ℝ × X => G z.1 z.2)
      ((volume.restrict (Set.Ioc 0 t)).prod μ))
    (hF0 : Integrable (F 0) μ) (hFt : Integrable (F t) μ)
    (hcon : ∀ x, ContinuousOn (fun s => F s x) (Set.Icc 0 t))
    (hder : ∀ x s, s ∈ Set.Ioo 0 t → HasDerivAt (fun r => F r x) (G s x) s)
    (C : ℝ)
    (hb : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      Integrable (G s) μ ∧ ∫ x, ‖G s x‖ ∂μ ≤ C) :
    (∫ x, F t x ∂μ) - (∫ x, F 0 x ∂μ) =
      ∫ s in 0..t, ∫ x, G s x ∂μ := by
  let m := volume.restrict (Set.Ioc 0 t)
  let g (z : ℝ × X) := G z.1 z.2
  have hg : Integrable g (m.prod μ) := by
    refine (integrable_prod_iff hm).2 ⟨hb.mono (fun _ hs => hs.1), ?_⟩
    refine (integrable_const C : Integrable (fun _ : ℝ => C) m).mono'
      hm.norm.integral_prod_right' ?_
    filter_upwards [hb] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hs.2
  have he : (fun x => ∫ s, G s x ∂m) =ᵐ[μ] fun x => F t x - F 0 x := by
    filter_upwards [hg.prod_left_ae] with x hx
    have hi : IntervalIntegrable (fun s => G s x) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hx
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hcon x) (hder x) hi
  rw [← integral_sub hFt hF0, ← integral_congr_ae he, intervalIntegral.integral_of_le ht]
  exact (integral_prod_symm g hg).symm.trans (integral_prod g hg)

#print axioms planar_balance_via_fubini


/-- The native planar moment windows supply a uniform pointwise velocity
bound and uniform L² bounds on each chosen list of coordinate derivatives. -/
theorem planar_euclidean_window_derivative_bounds {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) {H : ℝ} (hH : 0 ≤ H)
    (hHτ : ENNReal.ofReal H < τ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ (i : Fin 2) (x : Euclidean.Space 2),
      ‖u t x i‖ ≤ C) ∧
    ∀ n : ℕ, ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (dirs : List (Fin 2)), dirs.length = n → ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i : Fin 2,
        (eLpNorm (fun z : ℝ × ℝ =>
          planarDerivatives dirs (fun x => u t x i) (planarPoint z.1 z.2))
          2 (volume.prod volume)) ^ 2 ≤ K := by
  have act (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : Euclidean.Active τ t :=
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hHτ⟩
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : ContDiff ℝ ∞ (u t) :=
    contDiffOn_univ.mp (e.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => act t ht))
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) (m : ℕ) :
      Euclidean.fieldMoment m (u t) < ⊤ := by
    obtain ⟨K, hK, hb⟩ := e.sobolev_windows m H hH hHτ
    exact (hb t ht).trans_lt hK
  constructor
  · obtain ⟨K₀, hK₀, hb₀⟩ := e.sobolev_windows 0 H hH hHτ
    obtain ⟨K₄, hK₄, hb₄⟩ := e.sobolev_windows 4 H hH hHτ
    let B := eLpNorm (fun z : Euclidean.Space 2 => (1 + ‖z‖ ^ 2 : ℝ) ^ (-(1 : ℝ))) 2 volume
    have hB : B < ⊤ := by
      have h := memLp_inverse_bessel_weight (d := 2) (s := 1) (by norm_num)
      exact h.eLpNorm_lt_top
    let C := B * (K₀ ^ (1 / 2 : ℝ) + K₄ ^ (1 / 2 : ℝ))
    have hC : C < ⊤ := ENNReal.mul_lt_top hB (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK₀.ne,
       ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK₄.ne⟩)
    refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
    intro t ht i x
    have H := planar_vectorComponent_pointwise_bound (e.finite_slices t (act t ht))
      (hs t ht).continuous i (hm t ht) x
    have H' : ENNReal.ofReal ‖u t x i‖ ≤ C := by
      rw [Euclidean.vectorComponent, Complex.norm_real] at H
      exact H.trans (mul_le_mul_right (add_le_add
        (ENNReal.rpow_le_rpow (hb₀ t ht) (by norm_num))
        (ENNReal.rpow_le_rpow (hb₄ t ht) (by norm_num))) B)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hC.ne H'
  · intro n
    obtain ⟨K, hK, hb⟩ := e.sobolev_windows (2 * n) H hH hHτ
    refine ⟨K, hK, ?_⟩
    intro dirs hlen t ht i
    have hunit : ∀ b ∈ dirs.map Euclidean.basis, ‖b‖ ≤ 1 := by
      intro b hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      simp [Euclidean.basis, EuclideanSpace.single, PiLp.norm_single]
    have hsi : ContDiff ℝ ∞ (fun x => u t x i) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Euclidean.Space 2 →L[ℝ] ℝ).contDiff.comp (hs t ht)
    have h := directionalDerivatives_eLpNorm_sq_le_fieldMoment
      (u t) (e.finite_slices t (act t ht)) (hs t ht).continuous i (hm t ht)
      (dirs.map Euclidean.basis) hunit
    rw [show Euclidean.vectorComponent (u t) i = (fun x => (u t x i : ℂ)) from rfl,
      directionalDerivatives_ofReal dirs hsi, List.length_map, hlen] at h
    have eqnorm : eLpNorm (fun x => (planarDerivatives dirs (fun y => u t y i) x : ℂ)) 2 volume =
        eLpNorm (planarDerivatives dirs (fun y => u t y i)) 2 volume := by
      apply le_antisymm <;> apply eLpNorm_mono <;> intro x <;> simp
    rw [eqnorm] at h
    have eqPull := eLpNorm_comp_measurePreserving
      ((planarDerivatives_smooth hsi dirs).continuous.aestronglyMeasurable) planarPoint_measurePreserving (p := 2)
    change (eLpNorm ((planarDerivatives dirs (fun y => u t y i)) ∘
      (fun z : ℝ × ℝ => planarPoint z.1 z.2)) 2 (volume.prod volume)) ^ 2 ≤ K
    rw [eqPull]
    exact h.trans (hb t ht)

#print axioms planar_euclidean_window_derivative_bounds


/-- A uniform velocity bound and L² bounds on vorticity and its first
two derivatives yield a uniform L¹ bound on the enstrophy production rate. -/
theorem planar_vorticity_rate_L1_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ν C : ℝ) (hc : 0 ≤ C) (u v w wx wy wxx wyy : X → ℝ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hU : ∀ᵐ x ∂μ, ‖u x‖ ≤ C) (hV : ∀ᵐ x ∂μ, ‖v x‖ ≤ C)
    (hw : MemLp w 2 μ) (hx : MemLp wx 2 μ) (hy : MemLp wy 2 μ)
    (hxx : MemLp wxx 2 μ) (hyy : MemLp wyy 2 μ)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (bw : eLpNorm w 2 μ ≤ B) (bx : eLpNorm wx 2 μ ≤ B) (by' : eLpNorm wy 2 μ ≤ B)
    (bxx : eLpNorm wxx 2 μ ≤ B) (byy : eLpNorm wyy 2 μ ≤ B) :
    let r (x : X) := w x * (ν * (wxx x + wyy x) - u x * wx x - v x * wy x)
    Integrable r μ ∧ ∫ x, ‖r x‖ ∂μ ≤
      (B * (‖ν‖ₑ * (B + B) + ENNReal.ofReal C * B + ENNReal.ofReal C * B)).toReal := by
  dsimp only
  let d : X → ℝ := fun x => ν * (wxx x + wyy x)
  let a : X → ℝ := fun x => u x * wx x
  let b : X → ℝ := fun x => v x * wy x
  have ha : MemLp a 2 μ := hx.mul (memLp_top_of_bound hu C hU)
  have hb : MemLp b 2 μ := hy.mul (memLp_top_of_bound hv C hV)
  have hd : MemLp d 2 μ := (hxx.add hyy).const_mul ν
  have mulBound (j k : X → ℝ) (hj : ∀ᵐ x ∂μ, ‖j x‖ ≤ C)
      (hk : eLpNorm k 2 μ ≤ B) : eLpNorm (j * k) 2 μ ≤ ENNReal.ofReal C * B := by
    calc
      _ ≤ eLpNorm (C • k) 2 μ := by
        apply eLpNorm_mono_ae
        filter_upwards [hj] with x hx'
        change ‖j x * k x‖ ≤ ‖C * k x‖
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
      _ ≤ _ := (eLpNorm_const_smul_le (c := C) (f := k)).trans
        (by rw [← ofReal_norm, Real.norm_of_nonneg hc]; exact mul_le_mul_right hk _)
  have na : eLpNorm a 2 μ ≤ ENNReal.ofReal C * B := mulBound u wx hU bx
  have nb : eLpNorm b 2 μ ≤ ENNReal.ofReal C * B := mulBound v wy hV by'
  have nd : eLpNorm d 2 μ ≤ ‖ν‖ₑ * (B + B) := by
    calc
      _ ≤ ‖ν‖ₑ * eLpNorm (wxx + wyy) 2 μ := eLpNorm_const_smul_le
      _ ≤ _ := mul_le_mul_right
        ((eLpNorm_add_le hxx.aestronglyMeasurable hyy.aestronglyMeasurable
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add bxx byy)) _
  let M := ‖ν‖ₑ * (B + B) + ENNReal.ofReal C * B + ENNReal.ofReal C * B
  have hm : eLpNorm (d - a - b) 2 μ ≤ M := by
    exact (eLpNorm_sub_le (hd.sub ha).aestronglyMeasurable hb.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add
        ((eLpNorm_sub_le hd.aestronglyMeasurable ha.aestronglyMeasurable
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add nd na)) nb)
  have h : MemLp (w * (d - a - b)) 1 μ := ((hd.sub ha).sub hb).mul hw
  refine ⟨memLp_one_iff_integrable.mp h, ?_⟩
  have hn : eLpNorm (w * (d - a - b)) 1 μ ≤ B * M :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      ((hd.sub ha).sub hb).aestronglyMeasurable hw.aestronglyMeasurable).trans
        (mul_le_mul' bw hm)
  have hfinite : B * M < ⊤ := by
    unfold M
    finiteness
  change (∫ x, ‖(w * (d - a - b)) x‖ ∂μ) ≤ _
  rw [integral_norm_eq_lintegral_enorm h.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono hfinite.ne hn

#print axioms planar_vorticity_rate_L1_bound


set_option maxHeartbeats 700000 in
/-- The native whole-space planar evolution satisfies the exact enstrophy
balance from time zero to every preterminal time. -/
theorem planar_euclidean_native_enstrophy_balance {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) {T : ℝ} (hT : 0 < T)
    (hTτ : ENNReal.ofReal T < τ) :
    let w := planarEuclideanVort u
    let E (s : ℝ) := ∫ z : ℝ × ℝ, w s (planarPoint z.1 z.2) ^ 2 / 2 ∂(volume.prod volume)
    let D (s : ℝ) := ∫ z : ℝ × ℝ, (planarD 0 (w s) (planarPoint z.1 z.2) ^ 2 +
      planarD 1 (w s) (planarPoint z.1 z.2) ^ 2) ∂(volume.prod volume)
    E T + ν * (∫ s in 0..T, D s) = E 0 := by
  dsimp only
  let J := Set.Icc (0 : ℝ) T
  let Q (z : ℝ × ℝ) := planarPoint z.1 z.2
  let U (i : Fin 2) (s : ℝ) (x : Euclidean.Space 2) := u s x i
  let w := planarEuclideanVort u
  let W (ds : List (Fin 2)) (s : ℝ) (z : ℝ × ℝ) :=
    planarDerivatives ds (w s) (Q z)
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let F (s : ℝ) (z : ℝ × ℝ) := W [] s z ^ 2 / 2
  let R (s : ℝ) (z : ℝ × ℝ) := ν * (W [0,0] s z + W [1,1] s z) -
    U 0 s (Q z) * W [0] s z - U 1 s (Q z) * W [1] s z
  let G (s : ℝ) (z : ℝ × ℝ) := W [] s z * R s z
  let D (s : ℝ) := ∫ z, (W [0] s z ^ 2 + W [1] s z ^ 2) ∂μ
  have act (s : ℝ) (hs : s ∈ J) : Euclidean.Active τ s :=
    ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hTτ⟩
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hT
  have hU (i : Fin 2) : ContDiffOn ℝ ∞ (fun q : ℝ × Euclidean.Space 2 => U i q.1 q.2)
      (J ×ˢ Set.univ) := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact proj.contDiff.comp_contDiffOn (e.velocity_smooth.mono (fun q hq => act q.1 hq.1))
  have hs (i : Fin 2) (s : ℝ) (hs : s ∈ J) : ContDiff ℝ ∞ (U i s) :=
    contDiffOn_univ.mp ((hU i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hs, Set.mem_univ _⟩))
  have hws : ContDiffOn ℝ ∞ (fun q : ℝ × Euclidean.Space 2 => w q.1 q.2) (J ×ˢ Set.univ) :=
    (planar_spatial_derivative_on_slab hJ (hU 1) 0).sub
      (planar_spatial_derivative_on_slab hJ (hU 0) 1)
  have cq : Continuous Q := by
    unfold Q planarPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have pull {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f (J ×ˢ Set.univ)) :
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f (q.1,Q q.2)) (J ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.prodMk (cq.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have cW (ds : List (Fin 2)) :
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => W ds q.1 q.2) (J ×ˢ Set.univ) := by
    apply pull (f := fun q => planarDerivatives ds (w q.1) q.2)
    induction ds with
    | nil => exact hws
    | cons i rest ih => exact planar_spatial_derivative_on_slab hJ ih i
  have cG : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (J ×ˢ Set.univ) :=
    (cW []).mul ((((cW [0,0]).add (cW [1,1])).const_mul ν).sub
      ((pull (hU 0)).mul (cW [0])) |>.sub ((pull (hU 1)).mul (cW [1])))
  obtain ⟨⟨C, hC, hCb⟩, hK⟩ := planar_euclidean_window_derivative_bounds e hT.le hTτ
  obtain ⟨K₁, hf₁, hk₁⟩ := hK 1
  obtain ⟨K₂, hf₂, hk₂⟩ := hK 2
  obtain ⟨K₃, hf₃, hk₃⟩ := hK 3
  let K := K₁ + K₂ + K₃
  have hfK : K < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hf₁,hf₂⟩,hf₃⟩
  have bK (ds : List (Fin 2)) (hl : ds.length ≤ 2) (i j : Fin 2) (s : ℝ)
      (hs : s ∈ J) :
      (eLpNorm (fun z : ℝ × ℝ => planarDerivatives (ds ++ [j]) (U i s) (Q z)) 2 μ) ^ 2 ≤ K := by
    have H : ds.length = 0 ∨ ds.length = 1 ∨ ds.length = 2 := by omega
    rcases H with h | h | h
    · exact (hk₁ _ (by simp [h]) s hs i).trans (by dsimp [K]; exact le_self_add.trans le_self_add)
    · exact (hk₂ _ (by simp [h]) s hs i).trans (by dsimp [K]; exact le_add_self.trans le_self_add)
    · exact (hk₃ _ (by simp [h]) s hs i).trans (by dsimp [K]; exact le_add_self)
  let L := K ^ (1 / 2 : ℝ)
  have hfL : L < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfK.ne
  have root (A : ℝ≥0∞) (ha : A ^ 2 ≤ K) : A ≤ L := by
    have h := ENNReal.rpow_le_rpow ha (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) * (1 / 2 : ℝ)) = 1 by norm_num,
      ENNReal.rpow_one] at h
  have curl (ds : List (Fin 2)) (s : ℝ) (ht : s ∈ J) :
      planarDerivatives ds (w s) =
        fun x => planarDerivatives (ds ++ [0]) (U 1 s) x -
          planarDerivatives (ds ++ [1]) (U 0 s) x := by
    induction ds with
    | nil => rfl
    | cons i rest ih =>
      simp only [planarDerivatives, ih, List.cons_append]
      exact planarD_sub ((planarDerivatives_smooth (hs 1 s ht) _).differentiable (by simp))
        ((planarDerivatives_smooth (hs 0 s ht) _).differentiable (by simp)) i
  have cWp (ds : List (Fin 2)) (s : ℝ) (ht : s ∈ J) : Continuous (W ds s) :=
    continuousOn_univ.mp ((cW ds).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, Set.mem_univ _⟩))
  have bW (ds : List (Fin 2)) (hl : ds.length ≤ 2) (s : ℝ) (ht : s ∈ J) :
      eLpNorm (W ds s) 2 μ ≤ L + L := by
    let f (z : ℝ × ℝ) := planarDerivatives (ds ++ [0]) (U 1 s) (Q z)
    let g (z : ℝ × ℝ) := planarDerivatives (ds ++ [1]) (U 0 s) (Q z)
    have hfg : W ds s = f - g := by
      funext z
      exact congrFun (curl ds s ht) (Q z)
    rw [hfg]
    exact (eLpNorm_sub_le ((planarDerivatives_smooth (hs 1 s ht) _).continuous.comp cq).aestronglyMeasurable
      ((planarDerivatives_smooth (hs 0 s ht) _).continuous.comp cq).aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        (add_le_add (root _ (bK ds hl 1 0 s ht)) (root _ (bK ds hl 0 1 s ht)))
  have hW (ds : List (Fin 2)) (hl : ds.length ≤ 2) (s : ℝ) (ht : s ∈ J) :
      MemLp (W ds s) 2 μ :=
    ⟨(cWp ds s ht).aestronglyMeasurable,
      (bW ds hl s ht).trans_lt (ENNReal.add_lt_top.mpr ⟨hfL,hfL⟩)⟩
  let B := L + L
  let P := (B * (‖ν‖ₑ * (B + B) + ENNReal.ofReal C * B + ENNReal.ofReal C * B)).toReal
  have bound (s : ℝ) (ht : s ∈ J) : Integrable (G s) μ ∧ ∫ z, ‖G s z‖ ∂μ ≤ P :=
    planar_vorticity_rate_L1_bound ν C hC (fun z => U 0 s (Q z)) (fun z => U 1 s (Q z))
      (W [] s) (W [0] s) (W [1] s) (W [0,0] s) (W [1,1] s)
      ((hs 0 s ht).continuous.comp cq).aestronglyMeasurable
      ((hs 1 s ht).continuous.comp cq).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => hCb s ht 0 (Q z)))
      (Filter.Eventually.of_forall (fun z => hCb s ht 1 (Q z)))
      (hW [] (by decide) s ht) (hW [0] (by decide) s ht) (hW [1] (by decide) s ht)
      (hW [0,0] (by decide) s ht) (hW [1,1] (by decide) s ht)
      B (ENNReal.add_lt_top.mpr ⟨hfL,hfL⟩)
      (bW [] (by decide) s ht) (bW [0] (by decide) s ht) (bW [1] (by decide) s ht)
      (bW [0,0] (by decide) s ht) (bW [1,1] (by decide) s ht)
  have hF (s : ℝ) (ht : s ∈ J) : Integrable (F s) μ := by
    have h := hW [] (by decide) s ht
    simpa [F, div_eq_mul_inv, pow_two] using
      memLp_one_iff_integrable.mp ((h.mul h : MemLp (W [] s * W [] s) 1 μ).mul_const (2⁻¹ : ℝ))
  have hder (s : ℝ) (ht : s ∈ J) (ht0 : 0 < s) (z : ℝ × ℝ) :
      HasDerivAt (fun r => W [] r z) (R s z) s :=
    planar_euclidean_vorticity e ht0 (act s ht).2 (Q z)
  have hmG : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => G z.1 z.2)
      ((volume.restrict (Set.Ioc 0 T)).prod μ) := by
    have hme : ((volume.restrict (Set.Ioc 0 T)).prod μ) =
        (volume.prod μ).restrict (Set.Ioc 0 T ×ˢ Set.univ) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := μ) (Set.Ioc 0 T) Set.univ)
    rw [hme]
    have hm : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => G z.1 z.2) (Set.Ioc 0 T ×ˢ Set.univ) :=
      cG.mono (fun _ hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩)
    exact hm.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hcF (z : ℝ × ℝ) : ContinuousOn (fun s => F s z) (Set.Icc 0 T) := by
    have hh : ContinuousOn (fun s => W [] s z) J :=
      (cW []).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨hs, Set.mem_univ _⟩)
    exact (hh.pow 2).div_const 2
  have hdF (z : ℝ × ℝ) (s : ℝ) (hs : s ∈ Set.Ioo 0 T) :
      HasDerivAt (fun r => F r z) (G s z) s := by
    have hh := ((hder s ⟨hs.1.le, hs.2.le⟩ hs.1 z).pow 2).div_const 2
    have eqR : ((2 : ℕ) : ℝ) * W [] s z ^ (2 - 1) * R s z / 2 = G s z := by
      simp only [G, show (2 - 1 : ℕ) = 1 by decide, pow_one]
      ring
    rw [eqR] at hh
    exact hh
  have hbG : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      Integrable (G s) μ ∧ ∫ z, ‖G s z‖ ∂μ ≤ P := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    exact bound s ⟨hs.1.le,hs.2⟩
  have hbal := planar_balance_via_fubini μ hT.le F G hmG
    (hF 0 ⟨le_rfl,hT.le⟩) (hF T ⟨hT.le,le_rfl⟩) hcF hdF P hbG
  have rate : (fun s => ∫ z, G s z ∂μ) =ᵐ[volume.restrict (Set.Ioc 0 T)]
      fun s => -ν * D s := by
    change ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), (∫ z, G s z ∂μ) = -ν * D s
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    have hh := planar_euclidean_native_enstrophy_rate_of_moments e hs.1
      (act s ⟨hs.1.le,hs.2⟩).2
    change (∫ z, (w s (Q z) * deriv (fun r => w r (Q z)) s) ∂μ) = -ν * D s at hh
    simp_rw [show ∀ z : ℝ × ℝ, deriv (fun r => w r (Q z)) s = R s z from
      fun z => (hder s ⟨hs.1.le,hs.2⟩ hs.1 z).deriv] at hh
    exact hh
  rw [intervalIntegral.integral_of_le hT.le, integral_congr_ae rate, integral_const_mul,
    ← intervalIntegral.integral_of_le hT.le] at hbal
  change (∫ z, F T z ∂μ) + ν * (∫ s in 0..T, D s) = ∫ z, F 0 z ∂μ
  linarith only [hbal]

#print axioms planar_euclidean_native_enstrophy_balance


/-- A positive lifetime with a uniform restart interval cannot be finite
when every restart gives a witness for the original initial datum. -/
private theorem lifetime_top_of_uniform_restart {τ : ℝ≥0∞}
    (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ)
    (restart : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < τ →
      ENNReal.ofReal (s + δ) ≤ τ) : τ = ⊤ := by
  by_contra ht
  have hpos : 0 < τ.toReal := ENNReal.toReal_pos hτ.ne' ht
  obtain ⟨s, hlo, hhi⟩ : ∃ s : ℝ, max 0 (τ.toReal - δ) < s ∧ s < τ.toReal :=
    exists_between (max_lt hpos (sub_lt_self _ hδ))
  have hs : 0 < s := (le_max_left _ _).trans_lt hlo
  have hcross : τ.toReal < s + δ := by
    have := (le_max_right 0 (τ.toReal - δ)).trans_lt hlo
    linarith
  have hsτ : ENNReal.ofReal s < τ := by
    rw [← ENNReal.ofReal_toReal ht]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).2 hhi
  have hbad := restart s hs hsτ
  rw [← ENNReal.ofReal_toReal ht] at hbad
  exact (not_lt_of_ge hbad)
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hcross)

private noncomputable def planarEnstrophy (μ : Measure (ℝ × ℝ))
    (f : Euclidean.Space 2 → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, f (planarPoint z.1 z.2) ^ 2 / 2 ∂μ

/-- The uniform enstrophy bound on the plane suffices for the maximal
lifetime argument given a uniform restart-and-extension theorem. -/
theorem planar_euclidean_regular_of_enstrophy_restart {ν : ℝ} (hν : 0 < ν)
    {a : Euclidean.Datum 2} {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2}
    {τ : ℝ≥0∞} (e : Euclidean.MaximalFront ν a u p τ)
    (restart : ∃ δ > 0, ∀ s : ℝ, 0 < s → ENNReal.ofReal s < τ →
      planarEnstrophy (volume.prod volume) (planarEuclideanVort u s) ≤
        planarEnstrophy (volume.prod volume) (planarEuclideanVort u 0) →
      ∃ (v : Euclidean.Velocity 2) (q : Euclidean.Pressure 2),
        Euclidean.Evolution ν a v q (ENNReal.ofReal (s + δ))) :
    Euclidean.Regular ν a := by
  obtain ⟨δ, hδ, step⟩ := restart
  apply (Euclidean.regular_iff_top e).mpr
  apply lifetime_top_of_uniform_restart e.positive hδ
  intro s hs hsτ
  have bal := planar_euclidean_native_enstrophy_balance e.toEvolution hs hsτ
  have hd : 0 ≤ ∫ t in 0..s, ∫ z : ℝ × ℝ,
      (planarD 0 (planarEuclideanVort u t) (planarPoint z.1 z.2) ^ 2 +
        planarD 1 (planarEuclideanVort u t) (planarPoint z.1 z.2) ^ 2) ∂(volume.prod volume) :=
    intervalIntegral.integral_nonneg_of_forall hs.le
      (fun _ => integral_nonneg (fun _ => by positivity))
  have hE : planarEnstrophy (volume.prod volume) (planarEuclideanVort u s) ≤
      planarEnstrophy (volume.prod volume) (planarEuclideanVort u 0) := by
    unfold planarEnstrophy
    exact (le_add_of_nonneg_right (mul_nonneg hν.le hd)).trans_eq bal
  obtain ⟨v,q,h⟩ := step s hs hsτ hE
  exact e.maximal _ v q h

/-- The periodic enstrophy bound gives the corresponding maximal
lifetime argument, with the restarted solution expressed in the native
finite-window contract. -/
theorem planar_periodic_regular_of_enstrophy_restart {ν : ℝ} (hν : 0 < ν)
    {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    {τ : ℝ≥0∞} (e : Periodic.MaximalFront ν a u p τ)
    (restart : ∃ δ > 0, ∀ s : ℝ, 0 < s → ENNReal.ofReal s < τ →
      planarEnstrophy planarSquareMeasure (planarPeriodicVort u s) ≤
        planarEnstrophy planarSquareMeasure (planarPeriodicVort u 0) →
      ∃ (v : Physical.Velocity 2) (q : Periodic.Pressure 2),
        Periodic.ClassicalOn ν a v q (s + δ)) :
    Periodic.Regular ν a := by
  obtain ⟨δ, hδ, step⟩ := restart
  apply (Periodic.regular_iff_lifetime_top e).mpr
  apply lifetime_top_of_uniform_restart e.positive hδ
  intro s hs hsτ
  obtain ⟨T, hsT, hTτ⟩ := exists_between hsτ
  have hT : T ≠ ⊤ := ne_top_of_lt hTτ
  have hsT' : s < T.toReal := by
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hT).mpr hsT
    simpa only [ENNReal.toReal_ofReal hs.le] using hh
  have hwin := e.classical T.toReal (hs.trans hsT')
    (by simpa only [ENNReal.ofReal_toReal hT] using hTτ)
  have hE : planarEnstrophy planarSquareMeasure (planarPeriodicVort u s) ≤
      planarEnstrophy planarSquareMeasure (planarPeriodicVort u 0) :=
    (planar_periodic_native_enstrophy_window hwin hν hs hsT' s ⟨hs.le,le_rfl⟩).2.1
  obtain ⟨v,q,h⟩ := step s hs hsτ hE
  exact e.maximal _ v q (add_pos hs hδ) h

#print axioms planar_euclidean_regular_of_enstrophy_restart
#print axioms planar_periodic_regular_of_enstrophy_restart


/-- For divergence-free periodic planar fields, the integrated gradient
square equals the integrated curl square. The determinant term is the
divergence of a periodic flux and vanishes on the square. -/
theorem planar_periodic_gradient_sq_eq_curl_sq
    (v ux uy vx vy uxy : ℝ × ℝ → ℝ)
    (cv : Continuous v) (cux : Continuous ux) (cuy : Continuous uy)
    (cvx : Continuous vx) (cvy : Continuous vy) (cuxy : Continuous uxy)
    (hvx : ∀ x y, HasDerivAt (fun z => v (z,y)) (vx (x,y)) x)
    (hvy : ∀ x y, HasDerivAt (fun z => v (x,z)) (vy (x,y)) y)
    (huyx : ∀ x y, HasDerivAt (fun z => uy (z,y)) (uxy (x,y)) x)
    (huxy : ∀ x y, HasDerivAt (fun z => ux (x,z)) (uxy (x,y)) y)
    (hfaceX : ∀ y, v (1,y) * uy (1,y) = v (0,y) * uy (0,y))
    (hfaceY : ∀ x, v (x,1) * ux (x,1) = v (x,0) * ux (x,0))
    (hdiv : ∀ z, ux z + vy z = 0) :
    (∫ z, (ux z ^ 2 + uy z ^ 2 + vx z ^ 2 + vy z ^ 2) ∂planarSquareMeasure) =
      ∫ z, (vx z - uy z) ^ 2 ∂planarSquareMeasure := by
  let fx (z : ℝ × ℝ) := vx z * uy z + v z * uxy z
  let gy (z : ℝ × ℝ) := -(vy z * ux z + v z * uxy z)
  have cfx : Continuous fx := (cvx.mul cuy).add (cv.mul cuxy)
  have cgy : Continuous gy := ((cvy.mul cux).add (cv.mul cuxy)).neg
  have int {f : ℝ × ℝ → ℝ} (hc : Continuous f) : Integrable f planarSquareMeasure :=
    memLp_one_iff_integrable.mp (memLp_unit_square f hc 1)
  have hflux : (∫ z, (fx z + gy z) ∂planarSquareMeasure) = 0 := by
    refine planar_periodic_flux_integral_zero
      (fun x y => v (x,y) * uy (x,y)) (fun x y => -(v (x,y) * ux (x,y)))
      (fun x y => fx (x,y)) (fun x y => gy (x,y)) ?_ ?_ hfaceX
      (fun x => congrArg Neg.neg (hfaceY x))
      (fun y => (cfx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x => (cgy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (int cfx) (int cgy)
    · intro x y
      exact (hvx x y).mul (huyx x y)
    · intro x y
      exact ((hvy x y).mul (huxy x y)).neg
  have hpoint (z : ℝ × ℝ) : ux z ^ 2 + uy z ^ 2 + vx z ^ 2 + vy z ^ 2 =
      (vx z - uy z) ^ 2 + 2 * (fx z + gy z) := by
    have hz : ux z = -vy z := by linarith only [hdiv z]
    rw [hz]
    unfold fx gy
    rw [hz]
    ring
  have curlInt : Integrable (fun z => (vx z - uy z) ^ 2) planarSquareMeasure :=
    int ((cvx.sub cuy).pow 2)
  have fluxInt : Integrable (fun z => fx z + gy z) planarSquareMeasure := (int cfx).add (int cgy)
  simp_rw [hpoint]
  rw [integral_add curlInt (fluxInt.const_mul 2), integral_const_mul, hflux, mul_zero, add_zero]

#print axioms planar_periodic_gradient_sq_eq_curl_sq


private noncomputable def planarPeriodicGradientSq (u : Physical.Velocity 2) (t : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ,
    (planarD 0 (planarPeriodicComp u 0 t) (planarPoint z.1 z.2) ^ 2 +
     planarD 1 (planarPeriodicComp u 0 t) (planarPoint z.1 z.2) ^ 2 +
     planarD 0 (planarPeriodicComp u 1 t) (planarPoint z.1 z.2) ^ 2 +
     planarD 1 (planarPeriodicComp u 1 t) (planarPoint z.1 z.2) ^ 2) ∂planarSquareMeasure

/-- The native periodic gradient square is twice the normalized
enstrophy, including at the initial time. -/
theorem planar_periodic_native_gradient_sq_eq_enstrophy {ν T : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (e : Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    planarPeriodicGradientSq u t =
      2 * planarEnstrophy planarSquareMeasure (planarPeriodicVort u t) := by
  let U := planarPeriodicComp u 0 t
  let V := planarPeriodicComp u 1 t
  let Q (z : ℝ × ℝ) := planarPoint z.1 z.2
  let pull (f : Euclidean.Space 2 → ℝ) := f ∘ Q
  have slice : ContDiff ℝ ∞ (fun x : Euclidean.Space 2 => u t (Periodic.quotientPoint x)) :=
    contDiffOn_univ.mp (e.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht, Set.mem_univ _⟩))
  have hs (i : Fin 2) : ContDiff ℝ ∞ (planarPeriodicComp u i t) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Euclidean.Space 2 →L[ℝ] ℝ).contDiff.comp slice
  have cq : Continuous Q := by
    unfold Q planarPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have pc {f : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (pull f) :=
    hf.continuous.comp cq
  have hpu := planar_torus_pullback_periodic (fun x => u t x 0)
  have hpv := planar_torus_pullback_periodic (fun x => u t x 1)
  have ux := planar_periodic_partial_x (pull U) (pull (planarD 0 U)) hpu.1 hpu.2
    (planar_pullback_partial_first ((hs 0).differentiable (by simp)))
  have uy := planar_periodic_partial_y (pull U) (pull (planarD 1 U)) hpu.1 hpu.2
    (planar_pullback_partial_second ((hs 0).differentiable (by simp)))
  have hxy (x y : ℝ) : HasDerivAt (fun z => pull (planarD 0 U) (x,z))
      (pull (planarD 0 (planarD 1 U)) (x,y)) y := by
    rw [planarD_comm (hs 0) 0 1]
    exact planar_pullback_partial_second ((planarD_smooth (hs 0) 0).differentiable (by simp)) x y
  have hfaceX (y : ℝ) : pull V (1,y) * pull (planarD 1 U) (1,y) =
      pull V (0,y) * pull (planarD 1 U) (0,y) := by
    have hv : pull V (1,y) = pull V (0,y) := by simpa [pull, V, Q, planarPoint, planarPeriodicComp] using hpv.1 y 0
    have hu : pull (planarD 1 U) (1,y) = pull (planarD 1 U) (0,y) := by simpa using uy.1 y 0
    rw [hv, hu]
  have hfaceY (x : ℝ) : pull V (x,1) * pull (planarD 0 U) (x,1) =
      pull V (x,0) * pull (planarD 0 U) (x,0) := by
    have hv : pull V (x,1) = pull V (x,0) := by simpa [pull, V, Q, planarPoint, planarPeriodicComp] using hpv.2 x 0
    have hu : pull (planarD 0 U) (x,1) = pull (planarD 0 U) (x,0) := by simpa using ux.2 x 0
    rw [hv, hu]
  have hdiv (z : ℝ × ℝ) : pull (planarD 0 U) z + pull (planarD 1 V) z = 0 := by
    have H := e.solenoidal t ht (Periodic.quotientPoint (Q z))
    unfold Periodic.divergence at H
    rw [Fin.sum_univ_two, planar_torus_D _ _ 0 ((hs 0).differentiable (by simp) _),
      planar_torus_D _ _ 1 ((hs 1).differentiable (by simp) _)] at H
    exact H
  have h := planar_periodic_gradient_sq_eq_curl_sq (pull V)
    (pull (planarD 0 U)) (pull (planarD 1 U)) (pull (planarD 0 V)) (pull (planarD 1 V))
    (pull (planarD 0 (planarD 1 U))) (pc (hs 1))
    (pc (planarD_smooth (hs 0) 0)) (pc (planarD_smooth (hs 0) 1))
    (pc (planarD_smooth (hs 1) 0)) (pc (planarD_smooth (hs 1) 1))
    (pc (planarD_smooth (planarD_smooth (hs 0) 1) 0))
    (planar_pullback_partial_first ((hs 1).differentiable (by simp)))
    (planar_pullback_partial_second ((hs 1).differentiable (by simp)))
    (planar_pullback_partial_first ((planarD_smooth (hs 0) 1).differentiable (by simp)))
    hxy hfaceX hfaceY hdiv
  change planarPeriodicGradientSq u t = ∫ z, (planarPeriodicVort u t (Q z)) ^ 2 ∂planarSquareMeasure at h
  rw [h, planarEnstrophy, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- The native periodic solution's full spatial gradient is uniformly
bounded on all preterminal times by its initial gradient. -/
theorem planar_periodic_native_gradient_sq_le_initial {ν T : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (e : Periodic.ClassicalOn ν a u p T) (hν : 0 < ν)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    planarPeriodicGradientSq u t ≤ planarPeriodicGradientSq u 0 := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0]
  have ht0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hpos.trans ht.2⟩
  rw [planar_periodic_native_gradient_sq_eq_enstrophy e ht,
    planar_periodic_native_gradient_sq_eq_enstrophy e ht0]
  exact mul_le_mul_of_nonneg_left
    (planar_periodic_native_enstrophy_window e hν hpos ht.2 t ⟨ht.1, le_rfl⟩).2.1 (by norm_num)

#print axioms planar_periodic_native_gradient_sq_eq_enstrophy
#print axioms planar_periodic_native_gradient_sq_le_initial

/-- The full planar velocity-gradient square equals the curl square for a divergence-free whole-space field with square-integrable derivatives. -/
theorem planar_whole_space_gradient_sq_eq_curl_sq
    (v ux uy vx vy uxy : ℝ × ℝ → ℝ)
    (hv : MemLp v 2 (volume.prod volume)) (hux : MemLp ux 2 (volume.prod volume))
    (huy : MemLp uy 2 (volume.prod volume)) (hvxL : MemLp vx 2 (volume.prod volume))
    (hvyL : MemLp vy 2 (volume.prod volume)) (huxyL : MemLp uxy 2 (volume.prod volume))
    (hvx : ∀ x y, HasDerivAt (fun z => v (z,y)) (vx (x,y)) x)
    (hvy : ∀ x y, HasDerivAt (fun z => v (x,z)) (vy (x,y)) y)
    (huyx : ∀ x y, HasDerivAt (fun z => uy (z,y)) (uxy (x,y)) x)
    (huxy : ∀ x y, HasDerivAt (fun z => ux (x,z)) (uxy (x,y)) y)
    (hdiv : ∀ z, ux z + vy z = 0) :
    (∫ z, (ux z ^ 2 + uy z ^ 2 + vx z ^ 2 + vy z ^ 2) ∂(volume.prod volume)) =
      ∫ z, (vx z - uy z) ^ 2 ∂(volume.prod volume) := by
  let fx (z : ℝ × ℝ) := vx z * uy z + v z * uxy z
  let gy (z : ℝ × ℝ) := -(vy z * ux z + v z * uxy z)
  have mulInt {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.prod volume))
      (hg : MemLp g 2 (volume.prod volume)) :
      Integrable (fun z => f z * g z) (volume.prod volume) :=
    memLp_one_iff_integrable.mp (hg.mul hf)
  have fxInt : Integrable fx (volume.prod volume) :=
    (mulInt hvxL huy).add (mulInt hv huxyL)
  have gyInt : Integrable gy (volume.prod volume) :=
    ((mulInt hvyL hux).add (mulInt hv huxyL)).neg
  have hflux : (∫ z, (fx z + gy z) ∂(volume.prod volume)) = 0 := by
    refine planar_whole_space_flux_integral_zero
      (fun x y => v (x,y) * uy (x,y)) (fun x y => -(v (x,y) * ux (x,y)))
      (fun x y => fx (x,y)) (fun x y => gy (x,y)) ?_ ?_
      (mulInt hv huy) (mulInt hv hux).neg fxInt gyInt
    · intro x y
      exact (hvx x y).mul (huyx x y)
    · intro x y
      exact ((hvy x y).mul (huxy x y)).neg
  have hpoint (z : ℝ × ℝ) : ux z ^ 2 + uy z ^ 2 + vx z ^ 2 + vy z ^ 2 =
      (vx z - uy z) ^ 2 + 2 * (fx z + gy z) := by
    have hz : ux z = -vy z := by linarith only [hdiv z]
    rw [hz]
    unfold fx gy
    rw [hz]
    ring
  have hd : MemLp (fun z => vx z - uy z) 2 (volume.prod volume) := hvxL.sub huy
  have curlInt : Integrable (fun z => (vx z - uy z) ^ 2) (volume.prod volume) := by
    simpa only [pow_two] using mulInt hd hd
  have fluxInt : Integrable (fun z => fx z + gy z) (volume.prod volume) := fxInt.add gyInt
  simp_rw [hpoint]
  rw [integral_add curlInt (fluxInt.const_mul 2), integral_const_mul, hflux, mul_zero, add_zero]

#print axioms planar_whole_space_gradient_sq_eq_curl_sq

private noncomputable def planarEuclideanGradientSq (u : Euclidean.Velocity 2) (t : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ,
    (planarD 0 (fun x => u t x 0) (planarPoint z.1 z.2) ^ 2 +
     planarD 1 (fun x => u t x 0) (planarPoint z.1 z.2) ^ 2 +
     planarD 0 (fun x => u t x 1) (planarPoint z.1 z.2) ^ 2 +
     planarD 1 (fun x => u t x 1) (planarPoint z.1 z.2) ^ 2) ∂(volume.prod volume)

/-- The native Euclidean gradient square equals twice the normalized
enstrophy at every active time. -/
theorem planar_euclidean_native_gradient_sq_eq_enstrophy {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) {t : ℝ} (ht : Euclidean.Active τ t) :
    planarEuclideanGradientSq u t =
      2 * planarEnstrophy (volume.prod volume) (planarEuclideanVort u t) := by
  have hc : ContDiff ℝ ∞ (u t) :=
    contDiffOn_univ.mp (e.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ht))
  have hs (i : Fin 2) : ContDiff ℝ ∞ (fun x => u t x i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Euclidean.Space 2 →L[ℝ] ℝ).contDiff.comp hc
  have hf (m : ℕ) : Euclidean.fieldMoment m (u t) < ⊤ := by
    obtain ⟨K, hK, hb⟩ := e.sobolev_windows m t ht.1 ht.2
    exact (hb t ⟨ht.1, le_rfl⟩).trans_lt hK
  have hLp (dirs : List (Fin 2)) (i : Fin 2) :
      MemLp (planarDerivatives dirs (fun x => u t x i)) 2 volume ∧
      MemLp (planarDerivatives dirs (fun x => u t x i)) ⊤ volume := by
    have hunit : ∀ b ∈ dirs.map Euclidean.basis, ‖b‖ ≤ 1 := by
      intro b hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      simp [Euclidean.basis, EuclideanSpace.single, PiLp.norm_single]
    have h := directionalDerivatives_memLp_of_fieldMoments
      (u t) (e.finite_slices t ht) hc.continuous i hf (dirs.map Euclidean.basis) hunit
    rw [show Euclidean.vectorComponent (u t) i = (fun x => (u t x i : ℂ)) from rfl,
      directionalDerivatives_ofReal dirs (hs i)] at h
    have hm := (planarDerivatives_smooth (hs i) dirs).continuous.aestronglyMeasurable (μ := volume)
    exact ⟨h.1.of_le hm (Filter.Eventually.of_forall (fun x => by simp)),
      h.2.of_le hm (Filter.Eventually.of_forall (fun x => by simp))⟩
  let U (i : Fin 2) (x : Euclidean.Space 2) := u t x i
  let Q (z : ℝ × ℝ) := planarPoint z.1 z.2
  let pull (f : Euclidean.Space 2 → ℝ) := f ∘ Q
  have lp (ds : List (Fin 2)) (i : Fin 2) :
      MemLp (pull (planarDerivatives ds (U i))) 2 (volume.prod volume) :=
    (hLp ds i).1.comp_measurePreserving planarPoint_measurePreserving
  have hxy (x y : ℝ) : HasDerivAt (fun z => pull (planarD 0 (U 0)) (x,z))
      (pull (planarD 0 (planarD 1 (U 0))) (x,y)) y := by
    rw [planarD_comm (hs 0) 0 1]
    exact planar_pullback_partial_second ((planarD_smooth (hs 0) 0).differentiable (by simp)) x y
  have hdiv (z : ℝ × ℝ) : pull (planarD 0 (U 0)) z + pull (planarD 1 (U 1)) z = 0 := by
    have H := (planar_euclidean_evolution_equations e t ht z.1 z.2).1
    rw [(planar_pullback_partial_first ((hs 0).differentiable (by simp)) z.1 z.2).deriv,
      (planar_pullback_partial_second ((hs 1).differentiable (by simp)) z.1 z.2).deriv] at H
    exact H
  have h := planar_whole_space_gradient_sq_eq_curl_sq (pull (U 1))
    (pull (planarD 0 (U 0))) (pull (planarD 1 (U 0)))
    (pull (planarD 0 (U 1))) (pull (planarD 1 (U 1))) (pull (planarD 0 (planarD 1 (U 0))))
    (lp [] 1) (lp [0] 0) (lp [1] 0) (lp [0] 1) (lp [1] 1) (lp [0,1] 0)
    (planar_pullback_partial_first ((hs 1).differentiable (by simp)))
    (planar_pullback_partial_second ((hs 1).differentiable (by simp)))
    (planar_pullback_partial_first ((planarD_smooth (hs 0) 1).differentiable (by simp)))
    hxy hdiv
  change planarEuclideanGradientSq u t = ∫ z, (planarEuclideanVort u t (Q z)) ^ 2 ∂(volume.prod volume) at h
  rw [h, planarEnstrophy, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- All active whole-space slices have gradient square bounded by the
initial gradient square at positive viscosity. -/
theorem planar_euclidean_native_gradient_sq_le_initial {ν : ℝ} {a : Euclidean.Datum 2}
    {u : Euclidean.Velocity 2} {p : Euclidean.Pressure 2} {τ : ℝ≥0∞}
    (e : Euclidean.Evolution ν a u p τ) (hν : 0 < ν)
    {t : ℝ} (ht : Euclidean.Active τ t) :
    planarEuclideanGradientSq u t ≤ planarEuclideanGradientSq u 0 := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0]
  have ht0 : Euclidean.Active τ 0 := ⟨le_rfl, by simpa using e.positive⟩
  rw [planar_euclidean_native_gradient_sq_eq_enstrophy e ht,
    planar_euclidean_native_gradient_sq_eq_enstrophy e ht0]
  have bal := planar_euclidean_native_enstrophy_balance e hpos ht.2
  have hd : 0 ≤ ∫ s in 0..t, ∫ z : ℝ × ℝ,
      (planarD 0 (planarEuclideanVort u s) (planarPoint z.1 z.2) ^ 2 +
        planarD 1 (planarEuclideanVort u s) (planarPoint z.1 z.2) ^ 2) ∂(volume.prod volume) :=
    intervalIntegral.integral_nonneg_of_forall ht.1
      (fun _ => integral_nonneg (fun _ => by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold planarEnstrophy
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hd)).trans_eq bal

#print axioms planar_euclidean_native_gradient_sq_eq_enstrophy
#print axioms planar_euclidean_native_gradient_sq_le_initial


/-- A periodic classical solution can be extended by a later solution
in absolute time when velocity and normalized pressure agree on the
overlap. The gluing time is chosen strictly inside that overlap. -/
theorem periodic_classicalOn_glue {d : ℕ} {ν S T₀ T : ℝ} {a : Physical.Field d}
    {u v : Physical.Velocity d} {p q : Periodic.Pressure d}
    (hS : 0 ≤ S) (hST : S < T₀)
    (left : Periodic.ClassicalOn ν a u p T₀)
    (sv : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => v z.1 (Periodic.quotientPoint z.2))
      (Set.Ioo S T ×ˢ Set.univ))
    (sq : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => q z.1 (Periodic.quotientPoint z.2))
      (Set.Ioo S T ×ˢ Set.univ))
    (eq : ∀ t ∈ Set.Ioo S T, Periodic.EquationAt ν v q t)
    (div : ∀ t ∈ Set.Ioo S T, ∀ x, Periodic.divergence (v t) x = 0)
    (meanV : ∀ t ∈ Set.Ioo S T, (∫ x, v t x) = 0)
    (meanQ : ∀ t ∈ Set.Ioo S T, (∫ x, q t x) = 0)
    (ovu : Set.EqOn u v (Set.Ioo S T₀))
    (ovp : Set.EqOn p q (Set.Ioo S T₀)) :
    ∃ (U : Physical.Velocity d) (P : Periodic.Pressure d), Periodic.ClassicalOn ν a U P T := by
  obtain ⟨b, hbS, hbT⟩ := exists_between hST
  have hb0 := hS.trans_lt hbS
  let U (t : ℝ) := if t < b then u t else v t
  let P (t : ℝ) := if t < b then p t else q t
  have patch {A : Type} (f g : ℝ → A) (hfg : Set.EqOn f g (Set.Ioo S T₀)) :
      Set.EqOn (fun t => if t < b then f t else g t) f (Set.Ico 0 T₀) ∧
      Set.EqOn (fun t => if t < b then f t else g t) g (Set.Ioo S T) := by
    constructor
    · intro t ht
      by_cases h : t < b
      · exact if_pos h
      · exact (if_neg h).trans (hfg ⟨hbS.trans_le (le_of_not_gt h), ht.2⟩).symm
    · intro t ht
      by_cases h : t < b
      · exact (if_pos h).trans (hfg ⟨ht.1, h.trans hbT⟩)
      · exact if_neg h
  have hu : Set.EqOn U u (Set.Ico 0 T₀) ∧ Set.EqOn U v (Set.Ioo S T) := patch u v ovu
  have hp : Set.EqOn P p (Set.Ico 0 T₀) ∧ Set.EqOn P q (Set.Ioo S T) := patch p q ovp
  have smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f g k : ℝ → Periodic.Torus d → E)
      (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => f z.1 (Periodic.quotientPoint z.2))
        (Set.Ico 0 T₀ ×ˢ Set.univ))
      (hg : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => g z.1 (Periodic.quotientPoint z.2))
        (Set.Ioo S T ×ˢ Set.univ))
      (hfk : Set.EqOn k f (Set.Ico 0 T₀)) (hgk : Set.EqOn k g (Set.Ioo S T)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => k z.1 (Periodic.quotientPoint z.2))
        (Set.Ico 0 T ×ˢ Set.univ) := by
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases hz' : z.1 < T₀
    · refine ⟨Set.Iio T₀ ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ, ⟨hz', Set.mem_univ _⟩, ?_⟩
      have hs : (Set.Ico 0 T ×ˢ (Set.univ : Set (Periodic.Space d))) ∩ (Set.Iio T₀ ×ˢ Set.univ)
          ⊆ Set.Ico 0 T₀ ×ˢ Set.univ :=
        fun _ h => ⟨⟨h.1.1.1, h.2.1⟩, Set.mem_univ _⟩
      exact (hf.mono hs).congr (fun w hw => congrFun (hfk (hs hw).1) _)
    · refine ⟨Set.Ioi S ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ,
        ⟨hST.trans_le (le_of_not_gt hz'), Set.mem_univ _⟩, ?_⟩
      have hs : (Set.Ico 0 T ×ˢ (Set.univ : Set (Periodic.Space d))) ∩ (Set.Ioi S ×ˢ Set.univ)
          ⊆ Set.Ioo S T ×ˢ Set.univ :=
        fun _ h => ⟨⟨h.2.1, h.1.1.2⟩, Set.mem_univ _⟩
      exact (hg.mono hs).congr (fun w hw => congrFun (hgk (hs hw).1) _)
  refine ⟨U, P, ⟨?_, smooth u v U left.smooth_velocity sv hu.1 hu.2,
    smooth p q P left.smooth_pressure sq hp.1 hp.2, ?_, ?_, ?_, ?_⟩⟩
  · exact (hu.1 ⟨le_rfl, hb0.trans hbT⟩).trans left.initial
  · intro t ht x i
    by_cases h : t < T₀
    · have hleft : t ∈ Set.Ico 0 T₀ := ⟨ht.1,h⟩
      have he : (fun r => U r x i) =ᶠ[nhdsWithin t (Set.Ici 0)] fun r => u r x i := by
        filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h)] with s h₀ h₁
        exact congrArg (fun w : Physical.Field d => w x i) (hu.1 ⟨h₀,h₁⟩)
      change derivWithin (fun r => U r x i) (Set.Ici 0) t + _ + _ = _
      rw [he.derivWithin_eq_of_mem ht.1, hu.1 hleft, hp.1 hleft]
      exact left.equation t hleft x i
    · have hright : t ∈ Set.Ioo S T := ⟨hST.trans_le (le_of_not_gt h),ht.2⟩
      have he : (fun r => U r x i) =ᶠ[nhds t] fun r => v r x i := by
        filter_upwards [isOpen_Ioo.mem_nhds hright] with s hs
        exact congrArg (fun w : Physical.Field d => w x i) (hu.2 hs)
      change derivWithin (fun r => U r x i) (Set.Ici 0) t + _ + _ = _
      rw [he.derivWithin_eq_of_nhds, hu.2 hright, hp.2 hright]
      exact eq t hright x i
  · intro t ht
    by_cases h : t < T₀
    · rw [hu.1 ⟨ht.1,h⟩]
      exact left.solenoidal t ⟨ht.1,h⟩
    · have hr : t ∈ Set.Ioo S T := ⟨hST.trans_le (le_of_not_gt h),ht.2⟩
      rw [hu.2 hr]
      exact div t hr
  · intro t ht
    by_cases h : t < T₀
    · rw [hu.1 ⟨ht.1,h⟩]
      exact left.mean_zero t ⟨ht.1,h⟩
    · have hr : t ∈ Set.Ioo S T := ⟨hST.trans_le (le_of_not_gt h),ht.2⟩
      rw [hu.2 hr]
      exact meanV t hr
  · intro t ht
    by_cases h : t < T₀
    · rw [hp.1 ⟨ht.1,h⟩]
      exact left.pressure_mean_zero t ⟨ht.1,h⟩
    · have hr : t ∈ Set.Ioo S T := ⟨hST.trans_le (le_of_not_gt h),ht.2⟩
      rw [hp.2 hr]
      exact meanQ t hr

#print axioms periodic_classicalOn_glue


/-- Glue a restarted periodic solution to the original one after
translating the restart from relative to absolute time. -/
theorem periodic_classicalOn_glue_restart {d : ℕ} {ν S T₀ δ : ℝ} {a : Physical.Field d}
    {u v : Physical.Velocity d} {p q : Periodic.Pressure d}
    (hS : 0 ≤ S) (hST : S < T₀)
    (left : Periodic.ClassicalOn ν a u p T₀)
    (right : Periodic.ClassicalOn ν (u S) v q δ)
    (ovu : ∀ t ∈ Set.Ioo S T₀, u t = v (t - S))
    (ovp : ∀ t ∈ Set.Ioo S T₀, p t = q (t - S)) :
    ∃ (U : Physical.Velocity d) (P : Periodic.Pressure d),
      Periodic.ClassicalOn ν a U P (S + δ) := by
  let V (t : ℝ) := v (t - S)
  let Q (t : ℝ) := q (t - S)
  have rel (t : ℝ) (ht : t ∈ Set.Ioo S (S + δ)) : t - S ∈ Set.Ico 0 δ := by
    exact ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
  have shift : ContDiff ℝ ∞ (fun z : ℝ × Periodic.Space d => (z.1 - S, z.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have maps : Set.MapsTo (fun z : ℝ × Periodic.Space d => (z.1 - S, z.2))
      (Set.Ioo S (S + δ) ×ˢ Set.univ) (Set.Ico 0 δ ×ˢ Set.univ) :=
    fun z hz => ⟨rel z.1 hz.1, Set.mem_univ _⟩
  apply periodic_classicalOn_glue (v := V) (q := Q) (T := S + δ) hS hST left
    (right.smooth_velocity.comp shift.contDiffOn maps)
    (right.smooth_pressure.comp shift.contDiffOn maps) ?_
    (fun t ht => right.solenoidal _ (rel t ht))
    (fun t ht => right.mean_zero _ (rel t ht))
    (fun t ht => right.pressure_mean_zero _ (rel t ht)) ovu ovp
  intro t ht x i
  have srj : Function.Surjective (@Periodic.quotientPoint d) := by
    intro x
    choose y hy using fun j => QuotientAddGroup.mk_surjective (x j)
    exact ⟨WithLp.toLp 2 y, funext hy⟩
  obtain ⟨y, rfl⟩ := srj x
  let f (s : ℝ) := v s (Periodic.quotientPoint y) i
  let proj : Periodic.Space d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have ha : t - S ∈ Set.Ioo 0 δ := ⟨sub_pos.mpr ht.1, (rel t ht).2⟩
  have hsm : ContDiffOn ℝ ∞
      (fun z : ℝ × Periodic.Space d => v z.1 (Periodic.quotientPoint z.2))
      (Set.Ioo 0 δ ×ˢ Set.univ) :=
    right.smooth_velocity.mono (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩)
  have hs : ContDiffAt ℝ ∞
      (fun z : ℝ × Periodic.Space d => v z.1 (Periodic.quotientPoint z.2)) (t - S,y) :=
    hsm.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ha, Set.mem_univ _⟩)
  have he : ContDiffAt ℝ ∞ f (t - S) :=
    proj.contDiff.contDiffAt.comp (t - S)
      (hs.comp (t - S) (contDiff_id.prodMk contDiff_const).contDiffAt)
  have hc := (he.differentiableAt (by simp)).hasDerivAt.comp t
    ((hasDerivAt_id t).sub_const S)
  have hd : derivWithin (fun s => V s (Periodic.quotientPoint y) i) (Set.Ici 0) t =
      derivWithin f (Set.Ici 0) (t - S) := by
    have hpos : 0 < t := hS.trans_lt ht.1
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos),
      derivWithin_of_mem_nhds (Ici_mem_nhds ha.1)]
    simpa [V, f, Function.comp_def] using hc.deriv
  change derivWithin (fun s => V s (Periodic.quotientPoint y) i) (Set.Ici 0) t + _ + _ = _
  rw [hd]
  exact right.equation (t - S) (rel t ht) (Periodic.quotientPoint y) i

#print axioms periodic_classicalOn_glue_restart


/-- Recenter a periodic classical window at a positive restart time.
The shifted original and the restarted solution then have the same datum
in the native relative-time contract. -/
theorem periodic_classicalOn_recenter {d : ℕ} {ν S T : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Periodic.Pressure d}
    (hS : 0 < S) (e : Periodic.ClassicalOn ν a u p T) :
    Periodic.ClassicalOn ν (u S) (fun t => u (t + S)) (fun t => p (t + S)) (T - S) := by
  have mapsTime (t : ℝ) (ht : t ∈ Set.Ico 0 (T - S)) : t + S ∈ Set.Ico 0 T :=
    ⟨add_nonneg ht.1 hS.le, by linarith [ht.2]⟩
  have shift : ContDiff ℝ ∞ (fun z : ℝ × Periodic.Space d => (z.1 + S, z.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have maps : Set.MapsTo (fun z : ℝ × Periodic.Space d => (z.1 + S, z.2))
      (Set.Ico 0 (T - S) ×ˢ Set.univ) (Set.Ico 0 T ×ˢ Set.univ) :=
    fun z hz => ⟨mapsTime z.1 hz.1, Set.mem_univ _⟩
  refine ⟨by simp, e.smooth_velocity.comp shift.contDiffOn maps,
    e.smooth_pressure.comp shift.contDiffOn maps, ?_, ?_, ?_, ?_⟩
  · intro t ht x i
    have surj : Function.Surjective (@Periodic.quotientPoint d) := by
      intro x
      choose y hy using fun j => QuotientAddGroup.mk_surjective (x j)
      exact ⟨WithLp.toLp 2 y, funext hy⟩
    obtain ⟨y, rfl⟩ := surj x
    let f (s : ℝ) := u s (Periodic.quotientPoint y) i
    let proj : Periodic.Space d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have hpos : 0 < t + S := add_pos_of_nonneg_of_pos ht.1 hS
    have hs : ContDiffOn ℝ ∞
        (fun z : ℝ × Periodic.Space d => u z.1 (Periodic.quotientPoint z.2))
        (Set.Ioo 0 T ×ˢ Set.univ) :=
      e.smooth_velocity.mono (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩)
    have hc : ContDiffAt ℝ ∞
        (fun z : ℝ × Periodic.Space d => u z.1 (Periodic.quotientPoint z.2)) (t + S,y) :=
      hs.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨hpos, (mapsTime t ht).2⟩, Set.mem_univ _⟩)
    have hf : ContDiffAt ℝ ∞ f (t + S) :=
      proj.contDiff.contDiffAt.comp (t + S)
        (hc.comp (t + S) (contDiff_id.prodMk contDiff_const).contDiffAt)
    have h := (hf.differentiableAt (by simp)).hasDerivAt.comp t ((hasDerivAt_id t).add_const S)
    have hd : derivWithin (fun s => f (s + S)) (Set.Ici 0) t =
        derivWithin f (Set.Ici 0) (t + S) := by
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]
      exact (by simpa [Function.comp_def] using h : HasDerivAt
        (fun s => f (s + S)) (deriv f (t + S)) t).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 t ht.1)
    change derivWithin (fun s => f (s + S)) (Set.Ici 0) t + _ + _ = _
    rw [hd]
    exact e.equation (t + S) (mapsTime t ht) (Periodic.quotientPoint y) i
  · exact fun t ht => e.solenoidal (t + S) (mapsTime t ht)
  · exact fun t ht => e.mean_zero (t + S) (mapsTime t ht)
  · exact fun t ht => e.pressure_mean_zero (t + S) (mapsTime t ht)

#print axioms periodic_classicalOn_recenter


theorem periodic_classicalOn_restrict {d : ℕ} {ν T₀ T : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Periodic.Pressure d}
    (e : Periodic.ClassicalOn ν a u p T) (h : T₀ ≤ T) :
    Periodic.ClassicalOn ν a u p T₀ := by
  have inc : Set.Ico (0 : ℝ) T₀ ⊆ Set.Ico 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le h⟩
  exact ⟨e.initial, e.smooth_velocity.mono (fun _ hz => ⟨inc hz.1,hz.2⟩),
    e.smooth_pressure.mono (fun _ hz => ⟨inc hz.1,hz.2⟩),
    fun t ht => e.equation t (inc ht), fun t ht => e.solenoidal t (inc ht),
    fun t ht => e.mean_zero t (inc ht), fun t ht => e.pressure_mean_zero t (inc ht)⟩

/-- Relative-time uniqueness identifies the overlap of a local restart
and the original window, giving a native witness with lifetime S + δ. -/
theorem periodic_extend_of_local_restart_and_unique {d : ℕ} {ν S T δ : ℝ}
    {a : Physical.Field d} {u v : Physical.Velocity d} {p q : Periodic.Pressure d}
    (hS : 0 < S) (hST : S < T) (hδ : 0 < δ)
    (left : Periodic.ClassicalOn ν a u p T)
    (right : Periodic.ClassicalOn ν (u S) v q δ)
    (unique : ∀ (b : Physical.Field d) (W : ℝ) (u₁ u₂ : Physical.Velocity d)
      (p₁ p₂ : Periodic.Pressure d),
      Periodic.ClassicalOn ν b u₁ p₁ W → Periodic.ClassicalOn ν b u₂ p₂ W →
      Set.EqOn u₁ u₂ (Set.Ico 0 W) ∧ Set.EqOn p₁ p₂ (Set.Ico 0 W)) :
    ∃ (U : Physical.Velocity d) (P : Periodic.Pressure d),
      Periodic.ClassicalOn ν a U P (S + δ) := by
  let T₀ := min T (S + δ)
  have hST₀ : S < T₀ := lt_min hST (lt_add_of_pos_right _ hδ)
  have left₀ := periodic_classicalOn_restrict left (min_le_left T (S + δ))
  have hl := periodic_classicalOn_recenter hS left₀
  have hlen : T₀ - S ≤ δ := by
    have := min_le_right T (S + δ)
    dsimp [T₀]
    linarith
  have hr := periodic_classicalOn_restrict right hlen
  obtain ⟨hu, hp⟩ := unique (u S) (T₀ - S) _ _ _ _ hl hr
  have rel (t : ℝ) (ht : t ∈ Set.Ioo S T₀) : t - S ∈ Set.Ico 0 (T₀ - S) :=
    ⟨sub_nonneg.mpr ht.1.le, sub_lt_sub_right ht.2 S⟩
  apply periodic_classicalOn_glue_restart hS.le hST₀ left₀ right
  · intro t ht
    simpa only [sub_add_cancel] using hu (rel t ht)
  · intro t ht
    simpa only [sub_add_cancel] using hp (rel t ht)

#print axioms periodic_extend_of_local_restart_and_unique


theorem planar_weighted_energy_le_initial {T C : ℝ} (hT : 0 ≤ T)
    (E D : ℝ → ℝ) (hc : ContinuousOn E (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (D t) t)
    (hb : ∀ t ∈ Set.Ioo 0 T, D t ≤ C * E t) :
    ∀ t ∈ Set.Icc 0 T, Real.exp (-C*t) * E t ≤ E 0 := by
  let F (t : ℝ) := Real.exp (-C * t) * E t
  have hf : ContinuousOn F (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hc
  have hm : AntitoneOn F (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hf ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hh := (((hasDerivAt_id t).const_mul (-C)).exp).mul (hd t ht)
      exact hh.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hh := (((hasDerivAt_id t).const_mul (-C)).exp).mul (hd t ht)
      have he : deriv F t = Real.exp (-C * t) * (D t - C * E t) := by
        change deriv (fun s => Real.exp (-C * s) * E s) t = _
        rw [show deriv (fun s => Real.exp (-C * s) * E s) t = _ from hh.deriv]
        simp only [id_eq, mul_one]
        ring
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb t ht))
  intro t ht
  have h := hm ⟨le_rfl,hT⟩ ht ht.1
  simpa only [F,mul_zero,Real.exp_zero,one_mul] using h

/-- The nonnegative difference energy vanishes on a closed comparison
window if the interior energy inequality has a bounded coefficient. -/
theorem planar_difference_energy_eq_zero {T C : ℝ} (hT : 0 ≤ T)
    (E D : ℝ → ℝ) (hc : ContinuousOn E (Set.Icc 0 T))
    (h₀ : E 0 = 0) (hn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (D t) t)
    (hb : ∀ t ∈ Set.Ioo 0 T, D t ≤ C * E t) :
    ∀ t ∈ Set.Icc 0 T, E t = 0 := by
  intro t ht
  have hb' := planar_weighted_energy_le_initial hT E D hc hd hb t ht
  rw [h₀] at hb'
  exact le_antisymm (nonpos_of_mul_nonpos_right hb' (Real.exp_pos _)) (hn t ht)

/-- Vanishing squared difference energy implies almost-everywhere
equality of the compared velocity slices. -/
theorem planar_slice_ae_eq_of_difference_energy_zero {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    (f g : X → E) (hi : Integrable (fun x => ‖f x - g x‖ ^ 2) μ)
    (hz : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) = 0) :
    f =ᵐ[μ] g := by
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => sq_nonneg ‖f x - g x‖)) hi).mp hz
  filter_upwards [h] with x hx
  change ‖f x - g x‖ ^ 2 = 0 at hx
  simpa only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero, sub_eq_zero] using hx

#print axioms planar_difference_energy_eq_zero
#print axioms planar_slice_ae_eq_of_difference_energy_zero


/-- Two integrable, normalized torus pressures with the same coordinate
gradient agree. The smooth lifts differ by a constant on the plane. -/
theorem planar_periodic_pressure_eq_of_gradient_eq (p q : Periodic.Torus 2 → ℝ)
    (hp : Differentiable ℝ (fun x : Periodic.Space 2 => p (Periodic.quotientPoint x)))
    (hq : Differentiable ℝ (fun x : Periodic.Space 2 => q (Periodic.quotientPoint x)))
    (hip : Integrable p) (hiq : Integrable q) (mp : ∫ x, p x = 0) (mq : ∫ x, q x = 0)
    (hg : ∀ i x, Periodic.coordinateDerivative p i x = Periodic.coordinateDerivative q i x) :
    p = q := by
  let f (x : Periodic.Space 2) := p (Periodic.quotientPoint x) - q (Periodic.quotientPoint x)
  have hf : Differentiable ℝ f := hp.sub hq
  have hb (x : Periodic.Space 2) (i : Fin 2) : fderiv ℝ f x (Euclidean.basis i) = 0 := by
    have H := hg i (Periodic.quotientPoint x)
    rw [planar_torus_D p x i (hp x), planar_torus_D q x i (hq x)] at H
    change planarD i f x = 0
    rw [planarD_sub hp hq]
    exact sub_eq_zero.mpr H
  have hn (x : Periodic.Space 2) : fderiv ℝ f x = 0 := by
    ext z
    have hz : z = z 0 • Euclidean.basis 0 + z 1 • Euclidean.basis 1 := by
      ext i
      fin_cases i <;> simp [Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
    conv_lhs => arg 2; rw [hz]
    simp only [map_add, map_smul, hb, smul_zero, add_zero, ContinuousLinearMap.zero_apply]
  have surj : Function.Surjective (@Periodic.quotientPoint 2) := by
    intro x
    choose y hy using fun j => QuotientAddGroup.mk_surjective (x j)
    exact ⟨WithLp.toLp 2 y, funext hy⟩
  have hconst (x : Periodic.Torus 2) : p x - q x = f 0 := by
    obtain ⟨y,rfl⟩ := surj x
    exact is_const_of_fderiv_eq_zero hf hn y 0
  have Hint := integral_sub hip hiq
  rw [mp, mq, sub_self] at Hint
  simp_rw [hconst] at Hint
  haveI : IsProbabilityMeasure (volume : Measure (Periodic.Torus 2)) := by
    rw [volume_pi]
    simp_rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    infer_instance
  have hz : f 0 = 0 := by simpa using Hint
  funext x
  exact sub_eq_zero.mp ((hconst x).trans hz)

/-- Agreement of velocities on a native classical window forces
agreement of the pressure gradients throughout that window. -/
theorem periodic_pressure_gradient_eq_of_velocity_eq {d : ℕ} {ν T : ℝ} {a : Physical.Field d}
    {u v : Physical.Velocity d} {p q : Periodic.Pressure d}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν a v q T)
    (he : Set.EqOn u v (Set.Ico 0 T)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∀ i x, Periodic.coordinateDerivative (p t) i x = Periodic.coordinateDerivative (q t) i x := by
  intro i x
  have htEq : u t = v t := he ht
  have heq : (fun r => u r x i) =ᶠ[nhdsWithin t (Set.Ici 0)] fun r => v r x i := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht.2)] with s h₀ h₁
    exact congrArg (fun w : Physical.Field d => w x i) (he ⟨h₀,h₁⟩)
  have h1 := hu.equation t ht x i
  have h2 := hv.equation t ht x i
  rw [heq.derivWithin_eq_of_mem ht.1, htEq] at h1
  linarith only [h1,h2]

#print axioms planar_periodic_pressure_eq_of_gradient_eq
#print axioms periodic_pressure_gradient_eq_of_velocity_eq


private theorem periodic_quotientPoint_isQuotientMap (d : ℕ) :
    Topology.IsQuotientMap (@Periodic.quotientPoint d) := by
  let c : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hc : IsOpenMap c :=
    QuotientAddGroup.isOpenMap_coe
  have hcc : Continuous c := QuotientAddGroup.continuous_mk
  have hcs : Function.Surjective c := QuotientAddGroup.mk_surjective
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let C : (Fin d → ℝ) → Periodic.Torus d := Pi.map (fun _ => c)
  have ho : IsOpenMap C := IsOpenMap.piMap (fun _ => hc) (Filter.Eventually.of_forall (fun _ => hcs))
  have hco : Continuous C := continuous_pi fun i => hcc.comp (continuous_apply i)
  have hsurj : Function.Surjective C := by
    intro x
    choose y hy using fun i => hcs (x i)
    exact ⟨y, funext hy⟩
  have hq : Topology.IsQuotientMap (C ∘ e) :=
    (ho.comp e.isOpenMap).isQuotientMap (hco.comp e.continuous) (hsurj.comp e.surjective)
  exact hq

/-- A continuous periodic lift descends to a continuous function on the
native torus, so the slice is integrable for its compact volume measure. -/
theorem periodic_integrable_of_continuous_lift {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {f : Periodic.Torus d → F}
    (hf : Continuous (fun x : Periodic.Space d => f (Periodic.quotientPoint x))) :
    Integrable f := by
  have h : Continuous f := (periodic_quotientPoint_isQuotientMap d).continuous_iff.mpr hf
  exact h.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))

/-- The normalized pressures of two planar classical periodic solutions
agree throughout any window on which their velocities agree. -/
theorem planar_periodic_pressure_eq_of_velocity_eq {ν T : ℝ} {a : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν a v q T)
    (he : Set.EqOn u v (Set.Ico 0 T)) : Set.EqOn p q (Set.Ico 0 T) := by
  intro t ht
  have smooth {r : Periodic.Pressure 2}
      (hr : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space 2 => r z.1 (Periodic.quotientPoint z.2))
        (Set.Ico 0 T ×ˢ Set.univ)) :
      ContDiff ℝ ∞ (fun x : Periodic.Space 2 => r t (Periodic.quotientPoint x)) :=
    contDiffOn_univ.mp (hr.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht, Set.mem_univ _⟩))
  have hp := smooth hu.smooth_pressure
  have hq := smooth hv.smooth_pressure
  exact planar_periodic_pressure_eq_of_gradient_eq (p t) (q t)
    (hp.differentiable (by simp)) (hq.differentiable (by simp))
    (periodic_integrable_of_continuous_lift hp.continuous)
    (periodic_integrable_of_continuous_lift hq.continuous)
    (hu.pressure_mean_zero t ht) (hv.pressure_mean_zero t ht)
    (periodic_pressure_gradient_eq_of_velocity_eq hu hv he ht)

#print axioms periodic_integrable_of_continuous_lift
#print axioms planar_periodic_pressure_eq_of_velocity_eq


/-- The non-cancelling convection term in the planar difference equation
is bounded by the squared velocity difference times twice the common
bound for the four entries of the reference velocity gradient. -/
theorem planar_difference_convection_bound (a b A B C D M : ℝ)
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hC : |C| ≤ M) (hD : |D| ≤ M) :
    -(a * (a * A + b * B) + b * (a * C + b * D)) ≤
      2 * M * (a ^ 2 + b ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg A).trans hA
  have hAB : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hsum : |a| * |a| + |a| * |b| + |b| * |a| + |b| * |b| ≤
      2 * (a ^ 2 + b ^ 2) := by
    nlinarith [hAB, sq_abs a, sq_abs b]
  calc
    _ ≤ |a * (a * A + b * B) + b * (a * C + b * D)| := neg_le_abs _
    _ ≤ |a| * (|a| * M + |b| * M) + |b| * (|a| * M + |b| * M) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
      · apply mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hC (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
    _ = M * (|a| * |a| + |a| * |b| + |b| * |a| + |b| * |b|) := by ring
    _ ≤ M * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left hsum hM
    _ = _ := by ring

#print axioms planar_difference_convection_bound


/-- Integration by parts in the first coordinate of the unit square for
smooth periodic factors. Only the matching product flux is required. -/
theorem planar_periodic_integral_mul_partial_first
    (f g fx gx : ℝ × ℝ → ℝ)
    (cf : Continuous f) (cg : Continuous g) (cfx : Continuous fx) (cgx : Continuous gx)
    (df : ∀ x y, HasDerivAt (fun z => f (z,y)) (fx (x,y)) x)
    (dg : ∀ x y, HasDerivAt (fun z => g (z,y)) (gx (x,y)) x)
    (hp : ∀ y, f (1,y) * g (1,y) = f (0,y) * g (0,y)) :
    (∫ z, (f z * gx z) ∂planarSquareMeasure) =
      -(∫ z, (fx z * g z) ∂planarSquareMeasure) := by
  let G (z : ℝ × ℝ) := fx z * g z + f z * gx z
  have int {h : ℝ × ℝ → ℝ} (hc : Continuous h) : Integrable h planarSquareMeasure :=
    memLp_one_iff_integrable.mp (memLp_unit_square h hc 1)
  have cG : Continuous G := (cfx.mul cg).add (cf.mul cgx)
  have hzero := planar_periodic_flux_integral_zero (fun x y => f (x,y) * g (x,y)) (fun _ _ => 0)
    (fun x y => G (x,y)) (fun _ _ => 0)
    (fun x y => (df x y).mul (dg x y)) (fun _ y => hasDerivAt_const y 0)
    hp (fun _ => rfl)
    (fun y => (cG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    (fun _ => continuous_const.intervalIntegrable _ _)
    (int cG) (integrable_zero _ _ _)
  simp only [add_zero] at hzero
  change (∫ z, (fx z * g z + f z * gx z) ∂planarSquareMeasure) = 0 at hzero
  have h₁ : Integrable (fun z => fx z * g z) planarSquareMeasure := int (cfx.mul cg)
  have h₂ : Integrable (fun z => f z * gx z) planarSquareMeasure := int (cf.mul cgx)
  rw [integral_add h₁ h₂] at hzero
  linarith only [hzero]

/-- Integration by parts in the second coordinate of the unit square. -/
theorem planar_periodic_integral_mul_partial_second
    (f g fy gy : ℝ × ℝ → ℝ)
    (cf : Continuous f) (cg : Continuous g) (cfy : Continuous fy) (cgy : Continuous gy)
    (df : ∀ x y, HasDerivAt (fun z => f (x,z)) (fy (x,y)) y)
    (dg : ∀ x y, HasDerivAt (fun z => g (x,z)) (gy (x,y)) y)
    (hp : ∀ x, f (x,1) * g (x,1) = f (x,0) * g (x,0)) :
    (∫ z, (f z * gy z) ∂planarSquareMeasure) =
      -(∫ z, (fy z * g z) ∂planarSquareMeasure) := by
  let G (z : ℝ × ℝ) := fy z * g z + f z * gy z
  have int {h : ℝ × ℝ → ℝ} (hc : Continuous h) : Integrable h planarSquareMeasure :=
    memLp_one_iff_integrable.mp (memLp_unit_square h hc 1)
  have cG : Continuous G := (cfy.mul cg).add (cf.mul cgy)
  have hzero := planar_periodic_flux_integral_zero (fun _ _ => 0) (fun x y => f (x,y) * g (x,y))
    (fun _ _ => 0) (fun x y => G (x,y))
    (fun x _ => hasDerivAt_const x 0) (fun x y => (df x y).mul (dg x y))
    (fun _ => rfl) hp
    (fun _ => continuous_const.intervalIntegrable _ _)
    (fun x => (cG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (integrable_zero _ _ _) (int cG)
  simp only [zero_add] at hzero
  change (∫ z, (fy z * g z + f z * gy z) ∂planarSquareMeasure) = 0 at hzero
  have h₁ : Integrable (fun z => fy z * g z) planarSquareMeasure := int (cfy.mul cg)
  have h₂ : Integrable (fun z => f z * gy z) planarSquareMeasure := int (cf.mul cgy)
  rw [integral_add h₁ h₂] at hzero
  linarith only [hzero]

#print axioms planar_periodic_integral_mul_partial_first
#print axioms planar_periodic_integral_mul_partial_second


private abbrev PlanarPeriodic (f : Euclidean.Space 2 → ℝ) : Prop :=
  (∀ y, Function.Periodic (fun x => f (planarPoint x y)) 1) ∧
  (∀ x, Function.Periodic (fun y => f (planarPoint x y)) 1)

private theorem planarPoint_continuous : Continuous (fun z : ℝ × ℝ => planarPoint z.1 z.2) := by
  unfold planarPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem PlanarPeriodic.D {f : Euclidean.Space 2 → ℝ} (hf : Differentiable ℝ f)
    (hp : PlanarPeriodic f) (i : Fin 2) : PlanarPeriodic (planarD i f) := by
  let pull (g : Euclidean.Space 2 → ℝ) (z : ℝ × ℝ) := g (planarPoint z.1 z.2)
  fin_cases i
  · exact planar_periodic_partial_x (pull f) (pull (planarD 0 f)) hp.1 hp.2
      (planar_pullback_partial_first hf)
  · exact planar_periodic_partial_y (pull f) (pull (planarD 1 f)) hp.1 hp.2
      (planar_pullback_partial_second hf)

/-- Periodic integration by parts stated using the native planar basis
directions. This also applies to a spatial derivative of a periodic lift. -/
theorem planar_periodic_integral_mul_D
    (f g : Euclidean.Space 2 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : PlanarPeriodic f) (pg : PlanarPeriodic g) (i : Fin 2) :
    (∫ z, (f (planarPoint z.1 z.2) * planarD i g (planarPoint z.1 z.2)) ∂planarSquareMeasure) =
      -(∫ z, (planarD i f (planarPoint z.1 z.2) * g (planarPoint z.1 z.2)) ∂planarSquareMeasure) := by
  let pull (h : Euclidean.Space 2 → ℝ) (z : ℝ × ℝ) := h (planarPoint z.1 z.2)
  have hc {h : Euclidean.Space 2 → ℝ} (hs : ContDiff ℝ ∞ h) : Continuous (pull h) :=
    hs.continuous.comp planarPoint_continuous
  fin_cases i
  · apply planar_periodic_integral_mul_partial_first (pull f) (pull g)
      (pull (planarD 0 f)) (pull (planarD 0 g)) (hc hf) (hc hg)
      (hc (planarD_smooth hf 0)) (hc (planarD_smooth hg 0))
      (planar_pullback_partial_first (hf.differentiable (by simp)))
      (planar_pullback_partial_first (hg.differentiable (by simp)))
    intro y
    have pe (h : Euclidean.Space 2 → ℝ) (hp : PlanarPeriodic h) :
        pull h (1,y) = pull h (0,y) := by simpa using hp.1 y 0
    rw [pe f pf, pe g pg]
  · apply planar_periodic_integral_mul_partial_second (pull f) (pull g)
      (pull (planarD 1 f)) (pull (planarD 1 g)) (hc hf) (hc hg)
      (hc (planarD_smooth hf 1)) (hc (planarD_smooth hg 1))
      (planar_pullback_partial_second (hf.differentiable (by simp)))
      (planar_pullback_partial_second (hg.differentiable (by simp)))
    intro x
    have pe (h : Euclidean.Space 2 → ℝ) (hp : PlanarPeriodic h) :
        pull h (x,1) = pull h (x,0) := by simpa using hp.2 x 0
    rw [pe f pf, pe g pg]

/-- The diagonal second derivative contributes exactly the negative
squared first derivative to the periodic energy estimate. -/
theorem planar_periodic_integral_mul_DD
    (f : Euclidean.Space 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : PlanarPeriodic f) (i : Fin 2) :
    (∫ z, (f (planarPoint z.1 z.2) *
      planarD i (planarD i f) (planarPoint z.1 z.2)) ∂planarSquareMeasure) =
      -(∫ z, planarD i f (planarPoint z.1 z.2) ^ 2 ∂planarSquareMeasure) := by
  simpa only [pow_two] using
    planar_periodic_integral_mul_D f (planarD i f) hf (planarD_smooth hf i) pf
      (pf.D (hf.differentiable (by simp)) i) i

#print axioms planar_periodic_integral_mul_D
#print axioms planar_periodic_integral_mul_DD


private noncomputable def planarCellIntegral (f : Euclidean.Space 2 → ℝ) : ℝ :=
  ∫ z, f (planarPoint z.1 z.2) ∂planarSquareMeasure

private theorem planarCellIntegral_add {f g : Euclidean.Space 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    planarCellIntegral (fun x => f x + g x) = planarCellIntegral f + planarCellIntegral g := by
  have int {h : Euclidean.Space 2 → ℝ} (hc : Continuous h) :
      Integrable (fun z : ℝ × ℝ => h (planarPoint z.1 z.2)) planarSquareMeasure :=
    memLp_one_iff_integrable.mp (memLp_unit_square _ (hc.comp planarPoint_continuous) 1)
  exact integral_add (int hf) (int hg)

/-- The pressure gradient does zero work against a smooth, divergence-free
periodic vector field on the planar cell. -/
theorem planar_periodic_integral_gradient_zero (a b p : Euclidean.Space 2 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (pa : PlanarPeriodic a) (pb : PlanarPeriodic b) (pp : PlanarPeriodic p)
    (hdiv : ∀ x, planarD 0 a x + planarD 1 b x = 0) :
    planarCellIntegral (fun x => a x * planarD 0 p x + b x * planarD 1 p x) = 0 := by
  rw [planarCellIntegral_add (f := fun x => a x * planarD 0 p x)
    (g := fun x => b x * planarD 1 p x) (ha.continuous.mul (planarD_smooth hp 0).continuous)
    (hb.continuous.mul (planarD_smooth hp 1).continuous)]
  have first := planar_periodic_integral_mul_D a p ha hp pa pp 0
  have second := planar_periodic_integral_mul_D b p hb hp pb pp 1
  change planarCellIntegral (fun x => a x * planarD 0 p x) =
    -planarCellIntegral (fun x => planarD 0 a x * p x) at first
  change planarCellIntegral (fun x => b x * planarD 1 p x) =
    -planarCellIntegral (fun x => planarD 1 b x * p x) at second
  rw [first, second, ← neg_add, ← planarCellIntegral_add
    (f := fun x => planarD 0 a x * p x) (g := fun x => planarD 1 b x * p x)
    ((planarD_smooth ha 0).continuous.mul hp.continuous)
    ((planarD_smooth hb 1).continuous.mul hp.continuous)]
  simp only [planarCellIntegral, ← add_mul, hdiv, zero_mul, integral_zero, neg_zero]

/-- Transport by a smooth divergence-free periodic field does zero work
against the transported scalar in its squared-energy identity. -/
theorem planar_periodic_integral_transport_zero (a b w : Euclidean.Space 2 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (pa : PlanarPeriodic a) (pb : PlanarPeriodic b) (pw : PlanarPeriodic w)
    (hdiv : ∀ x, planarD 0 a x + planarD 1 b x = 0) :
    planarCellIntegral (fun x => w x * (a x * planarD 0 w x + b x * planarD 1 w x)) = 0 := by
  let e (x : Euclidean.Space 2) := w x * (a x * planarD 0 w x + b x * planarD 1 w x)
  have he : Continuous e := hw.continuous.mul
    ((ha.continuous.mul (planarD_smooth hw 0).continuous).add
      (hb.continuous.mul (planarD_smooth hw 1).continuous))
  have pww : PlanarPeriodic (fun x => w x * w x) :=
    ⟨fun y x => congrArg (fun r : ℝ => r * r) (pw.1 y x),
     fun x y => congrArg (fun r : ℝ => r * r) (pw.2 x y)⟩
  have h := planar_periodic_integral_gradient_zero a b (fun x => w x * w x)
    ha hb (hw.mul hw) pa pb pww hdiv
  have eq : (fun x => a x * planarD 0 (fun z => w z * w z) x +
      b x * planarD 1 (fun z => w z * w z) x) = fun x => e x + e x := by
    funext x
    simp only [planarD_mul hw hw, e]
    ring
  rw [eq, planarCellIntegral_add he he] at h
  change planarCellIntegral e = 0
  linarith only [h]

#print axioms planar_periodic_integral_gradient_zero
#print axioms planar_periodic_integral_transport_zero


private abbrev planarVelocityLift (u : Physical.Velocity 2) (t : ℝ) (i : Fin 2)
    (x : Euclidean.Space 2) := u t (Periodic.quotientPoint x) i

private abbrev planarPressureLift (p : Periodic.Pressure 2) (t : ℝ)
    (x : Euclidean.Space 2) := p t (Periodic.quotientPoint x)

private theorem planar_periodic_smooth_slices {ν T t : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (ht : t ∈ Set.Ico 0 T) :
    (∀ i, ContDiff ℝ ∞ (planarVelocityLift u t i)) ∧
      ContDiff ℝ ∞ (planarPressureLift p t) := by
  have slice {f : ℝ × Euclidean.Space 2 → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 T ×ˢ Set.univ)) :
      ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht, Set.mem_univ _⟩))
  constructor
  · intro i
    let L : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    have hc := L.contDiff.comp_contDiffOn hu.smooth_velocity
    exact slice (f := fun z => L (u z.1 (Periodic.quotientPoint z.2))) hc
  · exact slice (f := fun z => p z.1 (Periodic.quotientPoint z.2)) hu.smooth_pressure

private theorem planar_periodic_momentum_derivative {ν T t : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (ht : t ∈ Set.Ioo 0 T) (i : Fin 2)
    (x : Euclidean.Space 2) :
    let U := planarVelocityLift u t
    HasDerivAt (fun s => planarVelocityLift u s i x)
      (ν * planarLap (U i) x - (U 0 x * planarD 0 (U i) x + U 1 x * planarD 1 (U i) x)
        - planarD i (planarPressureLift p t) x) t := by
  obtain ⟨hs,hp⟩ := planar_periodic_smooth_slices hu ⟨ht.1.le,ht.2⟩
  have hsp := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).contDiff.comp_contDiffOn hu.smooth_velocity
  have hall := hsp.contDiffAt (Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t,x) ∈ Set.Ioo 0 T ×ˢ Set.univ from ⟨ht,trivial⟩))
    (fun z hz => ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩))
  have hd := planar_time_slice_hasDerivAt (hall.differentiableAt (by simp))
  have H := hu.equation t ⟨ht.1.le,ht.2⟩ (Periodic.quotientPoint x) i
  have htime := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1.le)
  change derivWithin (fun s => u s (Periodic.quotientPoint x) i) (Set.Ici 0) t = _ at htime
  rw [htime, Fin.sum_univ_two, Fin.sum_univ_two,
    planar_torus_D _ x 0 ((hs i).differentiable (by simp) x),
    planar_torus_D _ x 1 ((hs i).differentiable (by simp) x),
    planar_torus_D _ x i (hp.differentiable (by simp) x),
    planar_torus_DD _ x 0 0 (hs i), planar_torus_DD _ x 1 1 (hs i)] at H
  apply hd.congr_deriv
  unfold planarLap
  dsimp [planarVelocityLift, planarPressureLift] at *
  linarith only [H]

/-- At each interior time the native periodic velocity difference satisfies
the linear transport equation with the reference gradient as its forcing. -/
theorem planar_periodic_difference_momentum {ν T t : ℝ} {a b : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν b v q T)
    (ht : t ∈ Set.Ioo 0 T) (i : Fin 2) (x : Euclidean.Space 2) :
    let U := planarVelocityLift u t
    let V := planarVelocityLift v t
    let W (j : Fin 2) (y : Euclidean.Space 2) := U j y - V j y
    HasDerivAt (fun s => planarVelocityLift u s i x - planarVelocityLift v s i x)
      (ν * planarLap (W i) x - (U 0 x * planarD 0 (W i) x + U 1 x * planarD 1 (W i) x)
        - (W 0 x * planarD 0 (V i) x + W 1 x * planarD 1 (V i) x)
        - planarD i (fun y => planarPressureLift p t y - planarPressureLift q t y) x) t := by
  obtain ⟨hs,hp⟩ := planar_periodic_smooth_slices hu ⟨ht.1.le,ht.2⟩
  obtain ⟨hr,hq⟩ := planar_periodic_smooth_slices hv ⟨ht.1.le,ht.2⟩
  have subD {f g : Euclidean.Space 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (j : Fin 2) := planarD_sub (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  apply ((planar_periodic_momentum_derivative hu ht i x).sub
    (planar_periodic_momentum_derivative hv ht i x)).congr_deriv
  dsimp only
  simp only [planarLap, subD (hs i) (hr i), subD hp hq,
    subD (planarD_smooth (hs i) 0) (planarD_smooth (hr i) 0),
    subD (planarD_smooth (hs i) 1) (planarD_smooth (hr i) 1)]
  ring

#print axioms planar_periodic_difference_momentum


private theorem planar_periodic_divergence_lift {ν T t : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (ht : t ∈ Set.Ico 0 T) (x : Euclidean.Space 2) :
    planarD 0 (planarVelocityLift u t 0) x + planarD 1 (planarVelocityLift u t 1) x = 0 := by
  obtain ⟨hs,_⟩ := planar_periodic_smooth_slices hu ht
  have H := hu.solenoidal t ht (Periodic.quotientPoint x)
  unfold Periodic.divergence at H
  rw [Fin.sum_univ_two, planar_torus_D _ x 0 ((hs 0).differentiable (by simp) x),
    planar_torus_D _ x 1 ((hs 1).differentiable (by simp) x)] at H
  exact H

/-- Pressure work and both scalar transport contributions vanish on the
native periodic difference, including the initial slice. -/
theorem planar_periodic_difference_cancellations {ν T t : ℝ} {a b : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν b v q T)
    (ht : t ∈ Set.Ico 0 T) :
    let U := planarVelocityLift u t
    let W (i : Fin 2) (x : Euclidean.Space 2) := U i x - planarVelocityLift v t i x
    let P (x : Euclidean.Space 2) := planarPressureLift p t x - planarPressureLift q t x
    planarCellIntegral (fun x => W 0 x * planarD 0 P x + W 1 x * planarD 1 P x) = 0 ∧
      ∀ i, planarCellIntegral (fun x => W i x *
        (U 0 x * planarD 0 (W i) x + U 1 x * planarD 1 (W i) x)) = 0 := by
  obtain ⟨hs,hp⟩ := planar_periodic_smooth_slices hu ht
  obtain ⟨hr,hq⟩ := planar_periodic_smooth_slices hv ht
  let W (i : Fin 2) (x : Euclidean.Space 2) := planarVelocityLift u t i x - planarVelocityLift v t i x
  have hw (i : Fin 2) : ContDiff ℝ ∞ (W i) := (hs i).sub (hr i)
  have pw (i : Fin 2) : PlanarPeriodic (W i) :=
    planar_torus_pullback_periodic (fun y => u t y i - v t y i)
  have dw (i j : Fin 2) : planarD j (W i) = _ :=
    planarD_sub ((hs i).differentiable (by simp)) ((hr i).differentiable (by simp)) j
  constructor
  · apply planar_periodic_integral_gradient_zero _ _ _ (hw 0) (hw 1) (hp.sub hq)
      (pw 0) (pw 1) (planar_torus_pullback_periodic (fun y => p t y - q t y))
    intro x
    change planarD 0 (W 0) x + planarD 1 (W 1) x = 0
    rw [dw, dw]
    linarith only [planar_periodic_divergence_lift hu ht x, planar_periodic_divergence_lift hv ht x]
  · intro i
    exact planar_periodic_integral_transport_zero _ _ _ (hs 0) (hs 1) (hw i)
      (planar_torus_pullback_periodic (fun y => u t y 0))
      (planar_torus_pullback_periodic (fun y => u t y 1)) (pw i)
      (planar_periodic_divergence_lift hu ht)

#print axioms planar_periodic_difference_cancellations


private theorem planarCellIntegral_integrable {f : Euclidean.Space 2 → ℝ} (hf : Continuous f) :
    Integrable (fun z : ℝ × ℝ => f (planarPoint z.1 z.2)) planarSquareMeasure :=
  memLp_one_iff_integrable.mp (memLp_unit_square _ (hf.comp planarPoint_continuous) 1)

private theorem planarCellIntegral_sub {f g : Euclidean.Space 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    planarCellIntegral (fun x => f x - g x) = planarCellIntegral f - planarCellIntegral g :=
  integral_sub (planarCellIntegral_integrable hf) (planarCellIntegral_integrable hg)

private theorem planarCellIntegral_const_mul (c : ℝ) (f : Euclidean.Space 2 → ℝ) :
    planarCellIntegral (fun x => c * f x) = c * planarCellIntegral f :=
  integral_const_mul _ _

private theorem planar_periodic_lap_work_nonpos (w : Euclidean.Space 2 → ℝ)
    (hw : ContDiff ℝ ∞ w) (pw : PlanarPeriodic w) :
    planarCellIntegral (fun x => w x * planarLap w x) ≤ 0 := by
  let d (i : Fin 2) (x : Euclidean.Space 2) := w x * planarD i (planarD i w) x
  have hc (i : Fin 2) : Continuous (d i) :=
    hw.continuous.mul (planarD_smooth (planarD_smooth hw i) i).continuous
  have hd (i : Fin 2) : planarCellIntegral (d i) ≤ 0 := by
    change (∫ z, w (planarPoint z.1 z.2) * planarD i (planarD i w) (planarPoint z.1 z.2)
      ∂planarSquareMeasure) ≤ 0
    rw [planar_periodic_integral_mul_DD w hw pw i]
    exact neg_nonpos.mpr (integral_nonneg (fun _ => sq_nonneg _))
  simp only [planarLap, mul_add]
  exact (planarCellIntegral_add (hc 0) (hc 1)).le.trans (add_nonpos (hd 0) (hd 1))

private theorem planarCellIntegral_mono_on_cell {f g : Euclidean.Space 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      f (planarPoint z.1 z.2) ≤ g (planarPoint z.1 z.2)) :
    planarCellIntegral f ≤ planarCellIntegral g := by
  apply integral_mono_ae (planarCellIntegral_integrable hf) (planarCellIntegral_integrable hg)
  change ∀ᵐ z ∂planarSquareMeasure, f (planarPoint z.1 z.2) ≤ g (planarPoint z.1 z.2)
  rw [planarSquareMeasure, Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
  filter_upwards with z hz
  exact h z ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.le,hz.2.2⟩⟩

set_option maxHeartbeats 1500000 in
/-- The spatial integral of the velocity difference dotted with its
actual time derivative is bounded by the squared difference energy times
twice a bound for the four reference gradient entries on the unit cell. -/
theorem planar_periodic_difference_work_bound {ν T t M : ℝ} {a b : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν b v q T)
    (hν : 0 ≤ ν) (ht : t ∈ Set.Ioo 0 T)
    (hM : ∀ i j (z : ℝ × ℝ), z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      |planarD j (planarVelocityLift v t i) (planarPoint z.1 z.2)| ≤ M) :
    let W (s : ℝ) (i : Fin 2) (x : Euclidean.Space 2) :=
      planarVelocityLift u s i x - planarVelocityLift v s i x
    planarCellIntegral (fun x => W t 0 x * deriv (fun s => W s 0 x) t +
      W t 1 x * deriv (fun s => W s 1 x) t) ≤
      2 * M * planarCellIntegral (fun x => W t 0 x ^ 2 + W t 1 x ^ 2) := by
  let U := planarVelocityLift u t
  let V := planarVelocityLift v t
  let W (i : Fin 2) (x : Euclidean.Space 2) := U i x - V i x
  let P (x : Euclidean.Space 2) := planarPressureLift p t x - planarPressureLift q t x
  let L (i : Fin 2) (x : Euclidean.Space 2) := W i x * planarLap (W i) x
  let A (i : Fin 2) (x : Euclidean.Space 2) :=
    W i x * (U 0 x * planarD 0 (W i) x + U 1 x * planarD 1 (W i) x)
  let B (i : Fin 2) (x : Euclidean.Space 2) :=
    W i x * (W 0 x * planarD 0 (V i) x + W 1 x * planarD 1 (V i) x)
  let G (x : Euclidean.Space 2) := W 0 x * planarD 0 P x + W 1 x * planarD 1 P x
  let E (x : Euclidean.Space 2) := W 0 x ^ 2 + W 1 x ^ 2
  obtain ⟨us,ps⟩ := planar_periodic_smooth_slices hu ⟨ht.1.le,ht.2⟩
  obtain ⟨vs,qs⟩ := planar_periodic_smooth_slices hv ⟨ht.1.le,ht.2⟩
  have ws (i : Fin 2) : ContDiff ℝ ∞ (W i) := (us i).sub (vs i)
  have wp (i : Fin 2) : PlanarPeriodic (W i) := planar_torus_pullback_periodic (fun y => u t y i - v t y i)
  have cL (i : Fin 2) : Continuous (L i) := (ws i).continuous.mul
    (((planarD_smooth (planarD_smooth (ws i) 0) 0).continuous).add
      (planarD_smooth (planarD_smooth (ws i) 1) 1).continuous)
  have cA (i : Fin 2) : Continuous (A i) := (ws i).continuous.mul
    (((us 0).continuous.mul (planarD_smooth (ws i) 0).continuous).add
      ((us 1).continuous.mul (planarD_smooth (ws i) 1).continuous))
  have cB (i : Fin 2) : Continuous (B i) := (ws i).continuous.mul
    (((ws 0).continuous.mul (planarD_smooth (vs i) 0).continuous).add
      ((ws 1).continuous.mul (planarD_smooth (vs i) 1).continuous))
  have cG : Continuous G := ((ws 0).continuous.mul (planarD_smooth (ps.sub qs) 0).continuous).add
    ((ws 1).continuous.mul (planarD_smooth (ps.sub qs) 1).continuous)
  have cE : Continuous E := ((ws 0).continuous.pow 2).add ((ws 1).continuous.pow 2)
  let F (x : Euclidean.Space 2) := -(B 0 x + B 1 x)
  have cF : Continuous F := ((cB 0).add (cB 1)).neg
  have bound : planarCellIntegral F ≤ 2 * M * planarCellIntegral E := by
    rw [← planarCellIntegral_const_mul]
    apply planarCellIntegral_mono_on_cell cF (continuous_const.mul cE)
    intro z hz'
    exact planar_difference_convection_bound _ _ _ _ _ _ M
      (hM 0 0 z hz') (hM 0 1 z hz') (hM 1 0 z hz') (hM 1 1 z hz')
  let D (i : Fin 2) (x : Euclidean.Space 2) :=
    deriv (fun s => planarVelocityLift u s i x - planarVelocityLift v s i x) t
  have eq : (fun x => W 0 x * D 0 x + W 1 x * D 1 x) =
      fun x => F x + ν * (L 0 x + L 1 x) - (A 0 x + A 1 x) - G x := by
    funext x
    dsimp only [D]
    rw [(planar_periodic_difference_momentum hu hv ht 0 x).deriv,
      (planar_periodic_difference_momentum hu hv ht 1 x).deriv]
    dsimp only [F, B, L, A, G, W, U, V, P]
    ring
  change planarCellIntegral (fun x => W 0 x * D 0 x + W 1 x * D 1 x) ≤ 2 * M * planarCellIntegral E
  let visc (x : Euclidean.Space 2) := ν * (L 0 x + L 1 x)
  let adv (x : Euclidean.Space 2) := A 0 x + A 1 x
  have cv : Continuous visc := continuous_const.mul ((cL 0).add (cL 1))
  have ca : Continuous adv := (cA 0).add (cA 1)
  have visc_le : planarCellIntegral visc ≤ 0 := by
    change planarCellIntegral (fun x => ν * (L 0 x + L 1 x)) ≤ 0
    rw [planarCellIntegral_const_mul, planarCellIntegral_add (cL 0) (cL 1)]
    exact mul_nonpos_of_nonneg_of_nonpos hν (add_nonpos
      (planar_periodic_lap_work_nonpos _ (ws 0) (wp 0)) (planar_periodic_lap_work_nonpos _ (ws 1) (wp 1)))
  obtain ⟨hg,ha⟩ := planar_periodic_difference_cancellations hu hv ⟨ht.1.le,ht.2⟩
  have ag : planarCellIntegral adv = 0 := by
    change planarCellIntegral (fun x => A 0 x + A 1 x) = 0
    rw [planarCellIntegral_add (cA 0) (cA 1)]
    have h0 : planarCellIntegral (A 0) = 0 := ha 0
    have h1 : planarCellIntegral (A 1) = 0 := ha 1
    rw [h0, h1, add_zero]
  change planarCellIntegral G = 0 at hg
  rw [eq]
  calc
    _ = planarCellIntegral F + planarCellIntegral visc - planarCellIntegral adv - planarCellIntegral G := by
      change planarCellIntegral (fun x => F x + visc x - adv x - G x) = _
      rw [planarCellIntegral_sub (f := fun x => F x + visc x - adv x) (g := G) (((cF.add cv).sub ca)) cG,
        planarCellIntegral_sub (f := fun x => F x + visc x) (g := adv) (cF.add cv) ca,
        planarCellIntegral_add cF cv]
    _ ≤ _ := by linarith only [bound, visc_le, ag, hg]

#print axioms planar_periodic_difference_work_bound


/-- A single gradient bound for the reference solution works for every
time and every component on a compact preterminal space-time cell. -/
theorem planar_periodic_gradient_window_bound {ν T H : ℝ} {a : Physical.Field 2}
    {v : Physical.Velocity 2} {q : Periodic.Pressure 2}
    (hv : Periodic.ClassicalOn ν a v q T) (hH : 0 < H) (hHT : H < T) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc 0 H, ∀ i j (z : ℝ × ℝ),
      z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      |planarD j (planarVelocityLift v t i) (planarPoint z.1 z.2)| ≤ M := by
  let J := Set.Icc (0 : ℝ) H
  let K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let S := J ×ˢ (Set.univ : Set (Euclidean.Space 2))
  have hs (i : Fin 2) : ContDiffOn ℝ ∞
      (fun z : ℝ × Euclidean.Space 2 => planarVelocityLift v z.1 i z.2) S := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    exact proj.contDiff.comp_contDiffOn
      (hv.smooth_velocity.mono (fun _ h => ⟨⟨h.1.1, h.1.2.trans_lt hHT⟩, h.2⟩))
  let D (i j : Fin 2) (z : ℝ × (ℝ × ℝ)) :=
    planarD j (planarVelocityLift v z.1 i) (planarPoint z.2.1 z.2.2)
  have hc (i j : Fin 2) : ContinuousOn (D i j) (J ×ˢ K) :=
    (planar_spatial_derivative_on_slab (uniqueDiffOn_Icc hH) (hs i) j).continuousOn.comp
      (continuous_fst.prodMk (planarPoint_continuous.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1, Set.mem_univ _⟩)
  have bounds (i j : Fin 2) := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn (hc i j)
  choose C hC using bounds
  refine ⟨max (max (C 0 0) (C 0 1)) (max (C 1 0) (C 1 1)), ?_⟩
  intro t ht i j z hz
  have hb := hC i j (t,z) ⟨ht,hz⟩
  rw [Real.norm_eq_abs] at hb
  apply hb.trans
  fin_cases i <;> fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

#print axioms planar_periodic_gradient_window_bound


private theorem planar_periodic_weighted_difference {ν T H M : ℝ} {a b : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν b v q T)
    (hν : 0 ≤ ν) (hH : 0 < H) (hHT : H < T)
    (hM : ∀ t ∈ Set.Icc 0 H, ∀ i j (z : ℝ × ℝ), z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      |planarD j (planarVelocityLift v t i) (planarPoint z.1 z.2)| ≤ M) :
    let E (t : ℝ) := planarCellIntegral (fun x =>
      (planarVelocityLift u t 0 x - planarVelocityLift v t 0 x)^2 +
      (planarVelocityLift u t 1 x - planarVelocityLift v t 1 x)^2)
    ∀ t ∈ Set.Icc 0 H, Real.exp (-(4*M)*t) * E t ≤ E 0 := by
  let J := Set.Icc (0 : ℝ) H
  let I := Set.Ioo (0 : ℝ) H
  let Ω := I ×ˢ (Set.univ : Set (Euclidean.Space 2))
  let W (i : Fin 2) (z : ℝ × Euclidean.Space 2) :=
    planarVelocityLift u z.1 i z.2 - planarVelocityLift v z.1 i z.2
  let X (z : ℝ × ℝ) := planarPoint z.1 z.2
  let F (s : ℝ) (z : ℝ × ℝ) := W 0 (s,X z)^2 + W 1 (s,X z)^2
  let G (s : ℝ) (z : ℝ × ℝ) := 2 * (W 0 (s,X z) * planarTimeD (W 0) (s,X z) +
    W 1 (s,X z) * planarTimeD (W 1) (s,X z))
  have ws (i : Fin 2) : ContDiffOn ℝ ∞ (W i) (J ×ˢ Set.univ) := by
    let proj : Euclidean.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    have hc {datum : Physical.Field 2} {w : Physical.Velocity 2} {r : Periodic.Pressure 2} (hw : Periodic.ClassicalOn ν datum w r T) :
        ContDiffOn ℝ ∞ (fun z : ℝ × Euclidean.Space 2 => planarVelocityLift w z.1 i z.2) (J ×ˢ Set.univ) :=
      proj.contDiff.comp_contDiffOn
        (hw.smooth_velocity.mono (fun _ h => ⟨⟨h.1.1, h.1.2.trans_lt hHT⟩, h.2⟩))
    exact (hc hu).sub (hc hv)
  have wsI (i : Fin 2) : ContDiffOn ℝ ∞ (W i) Ω := (ws i).mono
    (fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩,hz.2⟩)
  have point (i : Fin 2) {z : ℝ × Euclidean.Space 2} (hz : z ∈ Ω) :
      ContDiffAt ℝ ∞ (W i) z := (wsI i).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
  have ts (i : Fin 2) : ContDiffOn ℝ ∞ (planarTimeD (W i)) Ω := by
    intro z hz
    exact (((point i hz).fderiv_right (by simp)).clm_apply contDiffAt_const :
      ContDiffAt ℝ ∞ (planarTimeD (W i)) z).contDiffWithinAt
  have hd {s : ℝ} (hs : s ∈ I) (i : Fin 2) (x : Euclidean.Space 2) :
      HasDerivAt (fun r => W i (r,x)) (planarTimeD (W i) (s,x)) s :=
    planar_time_slice_hasDerivAt ((point i (show (s,x) ∈ Ω from ⟨hs,trivial⟩)).differentiableAt (by simp))
  have pull {K : Set ℝ} {f : ℝ × Euclidean.Space 2 → ℝ}
      (hf : ContDiffOn ℝ ∞ f (K ×ˢ Set.univ)) :
      ContinuousOn (fun z : ℝ × (ℝ × ℝ) => f (z.1,X z.2)) (K ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.prodMk (planarPoint_continuous.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1,Set.mem_univ _⟩)
  have cf {K : Set ℝ} (hw : ∀ i, ContDiffOn ℝ ∞ (W i) (K ×ˢ Set.univ)) :
      ContinuousOn (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (K ×ˢ Set.univ) :=
    ((pull (hw 0)).pow 2).add ((pull (hw 1)).pow 2)
  have cg : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => G z.1 z.2) (I ×ˢ Set.univ) :=
    continuousOn_const.mul (((pull (wsI 0)).mul (pull (ts 0))).add ((pull (wsI 1)).mul (pull (ts 1))))
  apply planar_weighted_energy_le_initial (C := 4 * M) hH.le
    (fun s => ∫ z, F s z ∂planarSquareMeasure) (fun s => ∫ z, G s z ∂planarSquareMeasure)
    (planar_square_integral_continuousOn _ (cf ws))
  · intro s hs
    apply planar_square_hasDerivAt_integral isOpen_Ioo hs F G (cf wsI) cg
    intro r hr z
    apply (((hd hr 0 (X z)).pow 2).add ((hd hr 1 (X z)).pow 2)).congr_deriv
    dsimp only [G]
    ring
  · intro s hs
    have h := planar_periodic_difference_work_bound hu hv hν
      (show s ∈ Set.Ioo 0 T from ⟨hs.1, hs.2.trans hHT⟩) (hM s ⟨hs.1.le,hs.2.le⟩)
    let L (z : ℝ × ℝ) := W 0 (s,X z) * planarTimeD (W 0) (s,X z) +
      W 1 (s,X z) * planarTimeD (W 1) (s,X z)
    have he (i : Fin 2) (z : ℝ × ℝ) :
        deriv (fun r => W i (r,X z)) s = planarTimeD (W i) (s,X z) := (hd hs i (X z)).deriv
    change (∫ z, W 0 (s,X z) * deriv (fun r => W 0 (r,X z)) s +
      W 1 (s,X z) * deriv (fun r => W 1 (r,X z)) s ∂planarSquareMeasure) ≤
      2 * M * (∫ z, F s z ∂planarSquareMeasure) at h
    simp_rw [he] at h
    change (∫ z, L z ∂planarSquareMeasure) ≤ _ at h
    change (∫ z, 2 * L z ∂planarSquareMeasure) ≤ _
    rw [integral_const_mul]
    linarith only [h]

/-- Two native periodic solutions with common initial data have zero
squared velocity-difference energy throughout every compact subwindow. -/
theorem planar_periodic_difference_energy_zero {ν T H : ℝ} {a : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν a v q T)
    (hν : 0 ≤ ν) (hH : 0 < H) (hHT : H < T) :
    ∀ t ∈ Set.Icc 0 H, planarCellIntegral (fun x =>
      (planarVelocityLift u t 0 x - planarVelocityLift v t 0 x)^2 +
      (planarVelocityLift u t 1 x - planarVelocityLift v t 1 x)^2) = 0 := by
  obtain ⟨M,hM⟩ := planar_periodic_gradient_window_bound hv hH hHT
  intro t ht
  have h := planar_periodic_weighted_difference hu hv hν hH hHT hM t ht
  simp only [planarVelocityLift, hu.initial, hv.initial, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero, planarCellIntegral, integral_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _))
    (integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The native planar periodic kinetic energy is bounded by the initial kinetic
energy on every smooth time window. -/
theorem planar_periodic_kinetic_le_initial {ν T t : ℝ} {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hν : 0 ≤ ν) (ht : t ∈ Set.Ico 0 T) :
    planarCellIntegral (fun x => ‖u t (Periodic.quotientPoint x)‖^2) ≤
      planarCellIntegral (fun x => ‖a (Periodic.quotientPoint x)‖^2) := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, hu.initial]
  have zeroSol : Periodic.ClassicalOn ν (0 : Physical.Field 2) 0 0 T := by
    refine ⟨rfl,contDiffOn_const,contDiffOn_const,?_,?_,?_,?_⟩
    · intro s hs y i
      simp [Periodic.coordinateDerivative, derivWithin_const]
    · intro s hs y
      simp [Periodic.divergence,Periodic.coordinateDerivative]
    · simp
    · simp
  have h := planar_periodic_weighted_difference (M := 0) hu zeroSol hν hpos ht.2
    (by intro s hs i j z hz; change |fderiv ℝ (fun _ : Euclidean.Space 2 => (0:ℝ)) _ _| ≤ 0; simp) t ⟨hpos.le,le_rfl⟩
  have norm2 (z : Euclidean.Space 2) : ‖z‖^2 = z 0^2+z 1^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
  simp only [norm2,← hu.initial]
  simpa [planarVelocityLift] using h

#print axioms planar_periodic_kinetic_le_initial
#print axioms planar_periodic_difference_energy_zero


private theorem planar_periodic_eq_zero_of_cell_integral_zero
    (f : Periodic.Torus 2 → ℝ)
    (hc : Continuous (fun x : Euclidean.Space 2 => f (Periodic.quotientPoint x)))
    (hn : ∀ x, 0 ≤ f x)
    (hz : planarCellIntegral (fun x => f (Periodic.quotientPoint x)) = 0) :
    ∀ x, f x = 0 := by
  let c : ℝ → UnitAddCircle := fun y => y
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hp : MeasurePreserving c μ volume := by simpa [μ,c] using UnitAddCircle.measurePreserving_mk 0
  let V (z : UnitAddCircle × UnitAddCircle) : Periodic.Torus 2 := ![z.1,z.2]
  have cv : Continuous V := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have cf : Continuous (fun z => f (V z)) :=
    ((periodic_quotientPoint_isQuotientMap 2).continuous_iff.mpr hc).comp cv
  have hm : Measure.map (Prod.map c c) planarSquareMeasure =
      (volume : Measure (UnitAddCircle × UnitAddCircle)) := by
    change Measure.map (Prod.map c c) (μ.prod μ) = volume.prod volume
    rw [← Measure.map_prod_map μ μ hp.measurable hp.measurable, hp.map_eq]
  have e (z : ℝ × ℝ) : V (Prod.map c c z) = Periodic.quotientPoint (planarPoint z.1 z.2) := by
    funext j
    fin_cases j <;> rfl
  have hcell := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall
    (fun z : ℝ × ℝ => hn (Periodic.quotientPoint (planarPoint z.1 z.2))))
    (planarCellIntegral_integrable hc)).mp hz
  have he : (fun z => f (V z)) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    rw [← hm]
    apply (ae_map_iff (hp.measurable.prodMap hp.measurable).aemeasurable
      (isClosed_eq cf continuous_const).measurableSet).mpr
    filter_upwards [hcell] with z h
    change f (V (Prod.map c c z)) = 0
    rw [e]
    exact h
  have hall := Measure.eq_of_ae_eq he cf continuous_const
  intro x
  have hx : V (x 0,x 1) = x := by
    funext j
    fin_cases j <;> rfl
  simpa only [hx] using congrFun hall (x 0,x 1)

/-- Both velocity and normalized pressure of a native planar periodic
classical solution are unique on the entire common time window. -/
theorem planar_periodic_classical_unique {ν T : ℝ} {a : Physical.Field 2}
    {u v : Physical.Velocity 2} {p q : Periodic.Pressure 2}
    (hu : Periodic.ClassicalOn ν a u p T) (hv : Periodic.ClassicalOn ν a v q T)
    (hν : 0 ≤ ν) : Set.EqOn u v (Set.Ico 0 T) ∧ Set.EqOn p q (Set.Ico 0 T) := by
  have he : Set.EqOn u v (Set.Ico 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      exact hu.initial.trans hv.initial.symm
    have hz := planar_periodic_difference_energy_zero hu hv hν h ht.2 t ⟨h.le,le_rfl⟩
    let f (z : Periodic.Torus 2) := (u t z 0 - v t z 0)^2 + (u t z 1 - v t z 1)^2
    have hs (i : Fin 2) := ((planar_periodic_smooth_slices hu ht).1 i).sub
      ((planar_periodic_smooth_slices hv ht).1 i)
    have hzero := planar_periodic_eq_zero_of_cell_integral_zero f
      (((hs 0).continuous.pow 2).add ((hs 1).continuous.pow 2))
      (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)) hz
    funext x
    ext i
    have hx := hzero x
    dsimp only [f] at hx
    fin_cases i
    · change u t x 0 = v t x 0
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [hx, sq_nonneg (u t x 1 - v t x 1), sq_nonneg (u t x 0 - v t x 0)]
    · change u t x 1 = v t x 1
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [hx, sq_nonneg (u t x 1 - v t x 1), sq_nonneg (u t x 0 - v t x 0)]
  exact ⟨he, planar_periodic_pressure_eq_of_velocity_eq hu hv he⟩

#print axioms planar_periodic_classical_unique

end D1Transfer
