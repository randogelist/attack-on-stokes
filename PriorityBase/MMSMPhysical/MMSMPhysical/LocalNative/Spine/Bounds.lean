import MMSMPhysical.LocalNative.Spine.PeriodicBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
LA-BX01 and LA-BX03. On the torus the native solution already fixes
the gauge. In whole space use the scalar order-zero Fourier multiplier
on the actual velocity products. The analytic input is isolated in
WholeCalculus. Compact tests suffice for comparison with the old gradient.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal ContDiff Topology FourierTransform SchwartzMap TemperedDistribution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace MMSMPhysical.LocalNative
open MMSMPhysical.CXCore

variable {d : ℕ}

abbrev PhysicalL2 (d : ℕ) := Lp (Euclidean.Space d) 2 (volume : Measure (Euclidean.Space d))
private abbrev ScalarL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean.Space d))

/-- In cycles per unit length the two factors of 2π cancel in the
pressure multiplier. Division in ℂ gives value zero at frequency zero. -/
def pressureModes (v : Euclidean.Field d) (k : Euclidean.Space d) : ℂ :=
  -∑ i : Fin d, ∑ j : Fin d,
    ((k i : ℂ) * (k j : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)) *
      (𝓕 (fun x : Euclidean.Space d => ((v x i * v x j : ℝ) : ℂ))) k

def recoveredPressure (u : Euclidean.Velocity d) : Euclidean.Pressure d :=
  fun t x => (𝓕⁻ (pressureModes (u t)) x).re

/-- Pair the inverse integral and the L² inverse against a Schwartz
test. Adapted from Spine.Bridges.EuclideanSobolev.inverse_pairing and
inverse_distribution_pairing, for one scalar mode without a Sobolev tower. -/
private theorem inverse_test (v : ScalarL2 d) (hv : Integrable (v : Euclidean.Space d → ℂ))
    (φ : 𝓢(Euclidean.Space d,ℂ)) :
    (∫ x, φ x • (𝓕⁻ v : ScalarL2 d) x) =
      ∫ x, φ x • (𝓕⁻ (v : Euclidean.Space d → ℂ)) x := by
  have ht : (-(innerₗ (Euclidean.Space d))).flip = -(innerₗ (Euclidean.Space d)) := by
    ext x y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm]
  have hL : Continuous (fun p : Euclidean.Space d × Euclidean.Space d =>
      (-(innerₗ (Euclidean.Space d))) p.1 p.2) := continuous_inner.neg
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ (Euclidean.Space d))) (μ := (volume : Measure (Euclidean.Space d)))
    (ν := (volume : Measure (Euclidean.Space d))) Real.continuous_fourierChar hL
    φ.integrable hv
  rw [ht] at hh
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ v : ScalarL2 d) φ :=
      (Lp.toTemperedDistribution_apply (𝓕⁻ v : ScalarL2 d) φ).symm
    _ = (𝓕⁻ (Lp.toTemperedDistribution v)) φ :=
      congrArg (fun z : 𝓢'(Euclidean.Space d,ℂ) => z φ)
        (Lp.fourierInv_toTemperedDistribution_eq v).symm
    _ = ∫ x, (𝓕⁻ φ) x • v x := Lp.toTemperedDistribution_apply v (𝓕⁻ φ)
    _ = _ := by simpa only [SchwartzMap.fourierInv_coe] using! hh

/-- The pointwise inverse is an L² representative. The finite-energy
gauge follows from frequency-side integrability alone. -/
theorem inverse_mem_two (f : Euclidean.Space d → ℂ) (hi : Integrable f)
    (hm : MemLp f 2 volume) : MemLp (𝓕⁻ f) 2 volume := by
  let v : ScalarL2 d := hm.toLp f
  have hv : Integrable (v : Euclidean.Space d → ℂ) := hi.congr hm.coeFn_toLp.symm
  have hL : Continuous (fun p : Euclidean.Space d × Euclidean.Space d =>
      (-(innerₗ (Euclidean.Space d))) p.1 p.2) := continuous_inner.neg
  have hc : Continuous (𝓕⁻ (v : Euclidean.Space d → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hv
  have he : (𝓕⁻ v : ScalarL2 d) =ᵐ[volume] 𝓕⁻ (v : Euclidean.Space d → ℂ) := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (𝓕⁻ v : ScalarL2 d)).locallyIntegrable (by norm_num))
      hc.locallyIntegrable ?_
    intro g hg hs
    have hsc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    have hgd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
    have hp := inverse_test v hv (hsc.toSchwartzMap hgd)
    change (∫ x, (g x : ℂ) * _) = ∫ x, (g x : ℂ) * _ at hp
    simpa only [Complex.real_smul, smul_eq_mul] using hp
  have he' : 𝓕⁻ (v : Euclidean.Space d → ℂ) = 𝓕⁻ f :=
    funext (Real.fourierInv_congr_ae hm.coeFn_toLp)
  rw [he'] at he
  exact (Lp.memLp (𝓕⁻ v : ScalarL2 d)).ae_eq he

private theorem gradient_continuous {q : Euclidean.Space d → ℝ} (h : ContDiff ℝ ∞ q) :
    Continuous (Euclidean.gradient q) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A compact scalar test against the vector gradient has no decay
requirement on the unnormalized pressure itself. -/
def SamePressureTests (p q : Euclidean.Space d → ℝ) : Prop :=
  ∀ φ : Euclidean.Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • Euclidean.gradient p x) = ∫ x, φ x • Euclidean.gradient q x

theorem gradient_eq_of_tests {p q : Euclidean.Space d → ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (h : SamePressureTests p q) :
    Euclidean.gradient p = Euclidean.gradient q := by
  have cp := gradient_continuous hp
  have cq := gradient_continuous hq
  exact Measure.eq_of_ae_eq (ae_eq_of_integral_contDiff_smul_eq
    (μ := volume) cp.locallyIntegrable cq.locallyIntegrable h) cp cq

/-- Spatial integration by parts and the identification of the physical
time derivative with the L² derivative. No equation or energy estimate
is a field of this structure. -/
structure KineticCalculus (u : Euclidean.Velocity d) (p : Euclidean.Pressure d) (H : ℝ) where
  U : ℝ → PhysicalL2 d
  D : ℝ → PhysicalL2 d
  L : ℝ → PhysicalL2 d
  B : ℝ → PhysicalL2 d
  G : ℝ → PhysicalL2 d
  velocity : ∀ t ∈ Ico (0 : ℝ) H, U t =ᵐ[volume] u t
  continuous : ContinuousOn U (Ico 0 H)
  derivative : ∀ t ∈ Ioo (0 : ℝ) H, HasDerivAt U (D t) t
  time : ∀ t ∈ Ioo (0 : ℝ) H, D t =ᵐ[volume]
    fun x => derivWithin (fun s : ℝ => u s x) (Ici 0) t
  laplacian : ∀ t ∈ Ioo (0 : ℝ) H, L t =ᵐ[volume] Euclidean.laplacian (u t)
  transport : ∀ t ∈ Ioo (0 : ℝ) H, B t =ᵐ[volume]
    fun x => fderiv ℝ (u t) x (u t x)
  pressure : ∀ t ∈ Ioo (0 : ℝ) H, G t =ᵐ[volume] Euclidean.gradient (p t)
  diffusion_work : ∀ t ∈ Ioo (0 : ℝ) H, inner ℝ (U t) (L t) ≤ 0
  transport_work : ∀ t ∈ Ioo (0 : ℝ) H, inner ℝ (U t) (B t) = 0
  pressure_work : ∀ t ∈ Ioo (0 : ℝ) H, inner ℝ (U t) (G t) = 0

variable {ν H : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d}
  {p : Euclidean.Pressure d}

private theorem KineticCalculus.momentum (K : KineticCalculus u p H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) H) :
    K.D t + K.B t + K.G t = ν • K.L t := by
  have ha : Euclidean.Active (ENNReal.ofReal H) t :=
    ⟨ht.1.le, (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)).mpr ht.2⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (K.D t + K.B t) (K.G t), Lp.coeFn_add (K.D t) (K.B t),
    Lp.coeFn_smul ν (K.L t), K.time t ht, K.transport t ht, K.pressure t ht,
    K.laplacian t ht] with x h₁ h₂ h₃ hd hb hg hl
  simpa only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, hd, hb, hg, hl] using
    sol.equation t ha x

theorem KineticCalculus.energy_antitone (K : KineticCalculus u p H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H)) (hν : 0 < ν) :
    AntitoneOn (fun t => ‖K.U t‖ ^ 2) (Ico 0 H) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) (K.continuous.norm.pow 2)
  · rw [interior_Ico]
    exact fun t ht => (K.derivative t ht).norm_sq.differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro t ht
    have he := congrArg (fun z : PhysicalL2 d => inner ℝ (K.U t) z)
      (K.momentum sol ht)
    change inner ℝ (K.U t) (K.D t + K.B t + K.G t) =
      inner ℝ (K.U t) (ν • K.L t) at he
    rw [inner_add_right, inner_add_right, K.transport_work t ht, K.pressure_work t ht,
      add_zero, add_zero, real_inner_smul_right] at he
    change deriv (fun s : ℝ => ‖K.U s‖ ^ 2) t ≤ 0
    rw [(K.derivative t ht).norm_sq.deriv]
    first | rw [he] | rw [real_inner_comm, he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hν.le (K.diffusion_work t ht))

theorem KineticCalculus.energy (K : KineticCalculus u p H)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    (∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2)) = ENNReal.ofReal (‖K.U t‖ ^ 2) := by
  have hi : Integrable (fun x => ‖K.U t x‖ ^ 2) volume :=
    (Lp.memLp (K.U t)).integrable_norm_pow (p := 2) (by decide)
  have hn : ‖K.U t‖ ^ 2 = ∫ x, ‖K.U t x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x => real_inner_self_eq_norm_sq _)
  rw [hn, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
  exact lintegral_congr_ae ((K.velocity t ht).symm.mono fun _ hx =>
    congrArg (fun z : Euclidean.Space d => ENNReal.ofReal (‖z‖ ^ 2)) hx)

/-- Inputs on the individual Euclidean competitors. The pressure spectrum
is fixed before any assumptions are stated, including the zero mode. -/
structure WholeCalculus : Prop where
  reconstruction : ∀ {d : ℕ}, 2 ≤ d → ∀ {ν H : ℝ}, 0 < ν → 0 < H →
    ∀ {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν a u p (ENNReal.ofReal H) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Euclidean.Space d => recoveredPressure u z.1 z.2)
      {z | Euclidean.Active (ENNReal.ofReal H) z.1} ∧
    ∀ t ∈ Ico (0 : ℝ) H, Integrable (pressureModes (u t)) ∧
      MemLp (pressureModes (u t)) 2 volume ∧
      SamePressureTests (p t) (recoveredPressure u t)
  kinetic : ∀ {d : ℕ}, 2 ≤ d → ∀ {ν H : ℝ}, 0 < ν → 0 < H →
    ∀ {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν a u p (ENNReal.ofReal H) →
    (∀ t ∈ Ico (0 : ℝ) H, MemLp (p t) 2 volume) →
    Nonempty (KineticCalculus u p H)

/-- Keep the pressure abstract during restriction to a time slice, so the
smoothness argument does not unfold the inverse Fourier integral. -/
private theorem replace_pressure {q : Euclidean.Pressure d} (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Euclidean.Space d => q z.1 z.2)
      {z | Euclidean.Active (ENNReal.ofReal H) z.1} →
    (∀ t ∈ Ico (0 : ℝ) H, SamePressureTests (p t) (q t)) →
    Euclidean.Evolution ν a u q (ENNReal.ofReal H) := by
  intro hs hq
  refine ⟨sol.positive, sol.velocity_smooth, hs, sol.initial, sol.solenoidal,
    ?_, sol.finite_slices, sol.sobolev_windows, sol.energy_bound⟩
  intro t ht x
  have hm : t ∈ Ico (0 : ℝ) H := ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hH).mp ht.2⟩
  have hc : ContDiff ℝ ∞ (fun x : Euclidean.Space d => (t,x)) :=
    contDiff_const.prodMk contDiff_id
  have hp : ContDiff ℝ ∞ (p t) := sol.pressure_smooth.comp_contDiff hc (fun _ => ht)
  have hg : ContDiff ℝ ∞ (q t) := hs.comp_contDiff hc (fun _ => ht)
  rw [← gradient_eq_of_tests hp hg (hq t hm)]
  exact sol.equation t ht x

private theorem real_part_mem_two {f : Euclidean.Space d → ℂ}
    (hf : MemLp f 2 volume) : MemLp (fun x => (f x).re) 2 volume :=
  Complex.reCLM.comp_memLp' hf

theorem whole_normalize (W : WholeCalculus) (hd : 2 ≤ d) (hν : 0 < ν) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H)) :
    Euclidean.Evolution ν a u (recoveredPressure u) (ENNReal.ofReal H) ∧
      ∀ t ∈ Ico (0 : ℝ) H, MemLp (recoveredPressure u t) 2 volume := by
  have h := W.reconstruction hd hν hH sol
  refine ⟨replace_pressure (q := recoveredPressure u) hH sol h.1
    (fun t ht => (h.2 t ht).2.2), ?_⟩
  intro t ht
  have hs := h.2 t ht
  unfold recoveredPressure
  exact real_part_mem_two (f := 𝓕⁻ (pressureModes (u t)))
    (inverse_mem_two (pressureModes (u t)) hs.1 hs.2.1)

theorem normalize (W : WholeCalculus) :
    ∀ i ν a (H : ℝ), 0 < H → ∀ u p, Solves i ν a u p H →
      ∃ q, Solves i ν a u q H ∧ Gauge i q H := by
  rintro ⟨d,o⟩ ν a H hH u p sol
  cases o with
  | torus => exact ⟨p, sol, True.intro⟩
  | wholeSpace =>
    exact ⟨recoveredPressure (d := d.val) u,
      whole_normalize W d.property ν.property hH (a := wholeInput (d := d.val) a)
        (u := u) (p := p) sol⟩

theorem bound (W : WholeCalculus) :
    ∀ i ν a (H : ℝ), 0 < H → ∀ u p, Solves i ν a u p H → Gauge i p H →
      LocalBound i u H := by
  rintro ⟨d,o⟩ ν a H hH u p sol gauge
  cases o with
  | torus =>
    exact periodic_compact (a := periodicInput (d := d.val) a)
      (ν := ν.val) (u := u) (p := p) sol hH
  | wholeSpace =>
    have hu : Euclidean.Evolution ν.val (wholeInput (d := d.val) a) u p
        (ENNReal.ofReal H) := sol
    obtain ⟨K⟩ := W.kinetic d.property ν.property hH hu gauge
    intro t ht
    have hzero : (0 : ℝ) ∈ Ico 0 H := ⟨le_rfl, hH⟩
    exact (K.energy ht).le.trans ((ENNReal.ofReal_le_ofReal
      (K.energy_antitone hu ν.property hzero ht ht.1)).trans (K.energy hzero).ge)

end MMSMPhysical.LocalNative
end
