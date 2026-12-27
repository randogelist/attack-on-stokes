import MMSMPhysical.LocalNative.Deterministic.Spine.Orders

/-!
D04. The first derivative of a translation orbit has multiplier i kⱼ.
The comparison of the two difference quotients uses a countable
subsequence at one fixed time. No common pointwise representative
over all translations or over all times is required.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {ν : MMSM.RealViscosity} {M : Chart d Ω}
variable {P : ProductFacts M} {δ : ℝ}

namespace Phase

variable (p : PhaseFacts P ν δ)

theorem translate_add (a b : Fin d → ℝ) (y : Paths M) :
    p.translate a (p.translate b y) = p.translate (a+b) y := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [p.ae a (p.translate b y) t,p.ae b y t,p.ae (a+b) y t] with k ha hb hc
  rw [ha,hb,hc,smul_smul,← Complex.exp_add]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add]

def direction (i : Fin d) : Fin d → ℝ := Pi.single i 1

def generator (y : Paths M) (i : Fin d) : Paths M :=
  fderiv ℝ (fun a => p.translate a y) 0 (direction i)

variable {y : Paths M}

private theorem along (hy : Orbit p y) (i : Fin d) (a : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => p.translate (a + s • direction i) y)
      (fderiv ℝ (fun b => p.translate b y) a (direction i)) 0 := by
  have hc : ContDiff ℝ ∞ (fun b => p.translate b y) := hy
  have h : HasDerivAt (fun s : ℝ => a + s • direction i) (direction i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (direction i)).const_add a
  exact ((hc.differentiable (by simp) a).hasFDerivAt).comp_hasDerivAt_of_eq 0 h (by simp)

theorem generator_deriv (hy : Orbit p y) (i : Fin d) :
    HasDerivAt (fun s : ℝ => p.translate (s • direction i) y) (generator p y i) 0 := by
  simpa only [zero_add,generator] using along p hy i 0

/-- Translation of a generator equals differentiation of the translated
orbit. The generator is therefore another smooth vector. -/
theorem generator_orbit (hy : Orbit p y) (i : Fin d) :
    Orbit p (generator p y i) := by
  have he : (fun a => p.translate a (generator p y i)) =
      (fun a => fderiv ℝ (fun b => p.translate b y) a (direction i)) := by
    funext a
    have h := (p.translate a).hasFDerivAt.comp_hasDerivAt 0 (generator_deriv p hy i)
    change HasDerivAt (fun s : ℝ => p.translate a (p.translate (s • direction i) y))
      (p.translate a (generator p y i)) 0 at h
    simp only [translate_add] at h
    exact h.unique (along p hy i a)
  unfold Orbit at hy ⊢
  rw [he]
  exact (hy.fderiv_right (by simp)).clm_apply contDiff_const

/-- Identification by comparing slopes in L² and in a single fiber. -/
private theorem derivative_ae {U : ℝ → M.Full} {A : M.Full}
    (hd : HasDerivAt U A 0) (f : ℝ → Ω → Fiber d) (g : Ω → Fiber d)
    (hu : ∀ s, (U s : Ω → Fiber d) =ᵐ[M.μ] f s)
    (hf : ∀ k, HasDerivAt (fun s => f s k) (g k) 0) :
    (A : Ω → Fiber d) =ᵐ[M.μ] g := by
  obtain ⟨r, hr⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  have hc := (hasDerivAt_iff_tendsto_slope.mp hd).comp hr
  obtain ⟨φ,hφ,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  have he : ∀ᵐ k ∂M.μ, ∀ n : ℕ,
      (slope U 0 (r n)) k = slope (fun s => f s k) 0 (r n) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_smul ((r n - 0)⁻¹) (U (r n) - U 0),
      Lp.coeFn_sub (U (r n)) (U 0),hu (r n),hu 0] with k hs hb hk h₀
    simp only [slope_def_module, hs, Pi.smul_apply, hb, Pi.sub_apply, hk, h₀]
  filter_upwards [he,hl] with k hk hlim
  have hpt := ((hasDerivAt_iff_tendsto_slope.mp (hf k)).comp hr).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hlim (hpt.congr (fun n => (hk (φ n)).symm))

private def axis (M : Chart d Ω) (i : Fin d) (k : Ω) : ℝ →L[ℝ] ℂ :=
  (Complex.I * (M.k k i : ℂ)) • Complex.ofRealCLM

private theorem axis_eq (M : Chart d Ω) (i : Fin d) (k : Ω) (s : ℝ) :
    Complex.I * ((∑ j, M.k k j * (s • direction i) j : ℝ) : ℂ) = axis M i k s := by
  have he : (∑ j, M.k k j * (s • direction i) j) = M.k k i * s := by
    rw [Finset.sum_eq_single i]
    · simp [direction]
    · intro j _ hj
      simp [direction,Pi.single_eq_of_ne hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [he,Complex.ofReal_mul,← mul_assoc] <;> rfl

private theorem axis_deriv (M : Chart d Ω) (i : Fin d) (k : Ω) (x : Fiber d) :
    HasDerivAt (fun s => Complex.exp (axis M i k s) • x)
      ((Complex.I * (M.k k i : ℂ)) • x) 0 := by
  let g := axis M i k
  have hc : HasFDerivAt (fun r => Complex.exp (g r)) (Complex.exp (g 0) • g) 0 :=
    g.hasFDerivAt.cexp
  have hd : HasDerivAt (fun r => Complex.exp (g r)) (Complex.I * (M.k k i : ℂ)) 0 := by
    apply hc.hasDerivAt.congr_deriv
    rw [map_zero,Complex.exp_zero,one_smul]
    change (Complex.I * (M.k k i : ℂ)) * ((1 : ℝ) : ℂ) = _
    rw [Complex.ofReal_one,mul_one]
  let L : ℂ →L[ℝ] Fiber d :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight x).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt 0 hd

theorem generator_ae (hy : Orbit p y) (i : Fin d) (t : UnitTime) :
    ∀ᵐ k ∂M.μ, (generator p y i t).val k =
      (Complex.I * (M.k k i : ℂ)) • (y t).val k := by
  let read : Paths M →L[ℝ] M.Full :=
    M.carrier.subtypeL.comp (ContinuousMap.evalCLM ℝ t)
  have hd : HasDerivAt (fun s : ℝ => (p.translate (s • direction i) y t).val)
      (generator p y i t).val 0 := read.hasFDerivAt.comp_hasDerivAt 0 (generator_deriv p hy i)
  apply derivative_ae (M := M) hd
    (fun s k => Complex.exp (axis M i k s) • (y t).val k)
    (fun k => (Complex.I * (M.k k i : ℂ)) • (y t).val k)
  · intro s
    filter_upwards [p.ae (s • direction i) y t] with k hk
    rw [hk,axis_eq]
  · exact fun k => axis_deriv M i k _

theorem square_ae (hy : Orbit p y) (i : Fin d) (t : UnitTime) :
    ∀ᵐ k ∂M.μ, (generator p (generator p y i) i t).val k =
      (-(M.k k i ^ 2)) • (y t).val k := by
  filter_upwards [generator_ae p (generator_orbit p hy i) i t,generator_ae p hy i t]
    with k h₂ h₁
  rw [h₂,h₁,smul_smul]
  have h : (Complex.I * (M.k k i : ℂ)) * (Complex.I * (M.k k i : ℂ)) =
      ((-(M.k k i ^ 2) : ℝ) : ℂ) := by
    rw [← pow_two,mul_pow,Complex.I_sq,Complex.ofReal_neg,Complex.ofReal_pow,neg_one_mul]
  rw [h]
  ext j
  simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul]

/-- Finite sums are formed in the path space. The induction simultaneously
records smoothness and the representative at each fixed time. -/
theorem partial_laplace (hy : Orbit p y) (s : Finset (Fin d)) :
    ∃ w : Paths M, Orbit p w ∧ ∀ t, ∀ᵐ k ∂M.μ,
      (w t).val k = (1 + ∑ j ∈ s, M.k k j ^ 2) • (y t).val k := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨y,hy,fun t => .of_forall fun k => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨w,hw,he⟩ := ih
    let u := generator p (generator p y i) i
    have hu : Orbit p u := generator_orbit p (generator_orbit p hy i) i
    refine ⟨w-u,?_,?_⟩
    · unfold Orbit at hw hu ⊢
      simp only [map_sub]
      exact hw.sub hu
    intro t
    have hsq : ∀ᵐ k ∂M.μ, (u t).val k = (-(M.k k i ^ 2)) • (y t).val k :=
      square_ae p hy i t
    filter_upwards [Lp.coeFn_sub (w t).val (u t).val,he t,hsq] with k hsub hwk huk
    change ((w t).val - (u t).val) k = _
    rw [hsub,Pi.sub_apply,hwk,huk,← sub_smul,Finset.sum_insert hi]
    have eq : (1 + ∑ j ∈ s, M.k k j ^ 2) - -(M.k k i ^ 2) =
        1 + (M.k k i ^ 2 + ∑ j ∈ s, M.k k j ^ 2) := by ring
    rw [eq]

end Phase

/-- Smoothness under the specified Fourier phases supplies the next
two spatial orders and another smooth orbit. -/
theorem laplace_rule (p : PhaseFacts P ν δ) : LaplaceRule p := by
  intro y hy
  obtain ⟨w,hw,he⟩ := Phase.partial_laplace p hy Finset.univ
  refine ⟨w,hw,?_⟩
  intro t
  filter_upwards [he t] with k hk
  have hr : M.ρ k ^ 2 = ∑ j, M.k k j ^ 2 := by
    rw [← P.radius,EuclideanSpace.norm_sq_eq]
    simp only [wave,PiLp.toLp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hk,Chart.higherRaw,Chart.bessel,
    Real.sq_sqrt (show 0 ≤ 1 + M.ρ k ^ 2 by positivity),hr]

end MMSMPhysical.LocalNative.Deterministic
end
