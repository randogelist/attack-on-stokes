import MeasuremanEuclideanEvolution
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Measureman

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [TopologicalSpace X]

private theorem continuous_test_integral (u : X → V → ℝ) (hu : Continuous u.uncurry)
    (φ : V → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (fun z => ∫ x, φ x * u z x) := by
  let v (z : X) (x : V) := φ x * u z x
  have hv : Continuous v.uncurry := (hφ.comp continuous_snd).mul hu
  have hg : IntegrableOn (fun _ : V => (1 : ℝ)) (tsupport φ) volume :=
    integrableOn_const hc.measure_lt_top.ne
  have H := continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (ContinuousLinearMap.mul ℝ ℝ) (s := (univ : Set X)) hc hv.continuousOn
    (fun z x _ hx => by dsimp [v]; rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport hx,zero_mul]) hg
  simpa [v,continuousOn_univ] using H

private theorem test_inner (U : Lp ℝ 2 (volume : Measure V)) (φ : V → ℝ)
    (hφ : MemLp φ 2 volume) :
    inner ℝ U (hφ.toLp φ) = ∫ x, φ x * U x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [hx,real_inner_comm,Real.inner_apply]

/-- On continuous physical fields, simultaneous bounds on their L² norm
and the norm of any bounded Hilbert-space observation form a closed set.
Compactly supported tests identify the weak limit in the physical space. -/
theorem isClosed_bounded_L2_observation {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G]
    (u : X → V → ℝ) (hu : Continuous u.uncurry)
    (T : Lp ℝ 2 (volume : Measure V) →L[ℝ] G) (R M : ℝ) (hM : 0 ≤ M) :
    IsClosed {z | ∃ h : MemLp (u z) 2 volume, ‖h.toLp (u z)‖ ≤ R ∧ ‖T (h.toLp (u z))‖ ≤ M} := by
  let H := Lp ℝ 2 (volume : Measure V)
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R)
  let C : Set (X × K) := {w |
    (∀ (φ : V → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ),
      w.2.val ((hφ.memLp_of_hasCompactSupport hc : MemLp φ 2 volume).toLp φ) =
        ∫ x, φ x * u w.1 x) ∧
    ∀ y : G, ‖w.2.val (T.adjoint y)‖ ≤ M * ‖y‖}
  have hw (a : H) : Continuous (fun w : X × K => w.2.val a) :=
    (WeakDual.eval_continuous a).comp (continuous_subtype_val.comp continuous_snd)
  have hc : IsClosed C := by
    dsimp only [C]
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hk =>
        isClosed_eq (hw _) ((continuous_test_integral u hu φ hφ hk).comp continuous_fst)
    · exact isClosed_iInter fun y => isClosed_le (hw _).norm continuous_const
  convert (isClosedMap_fst_of_compactSpace C hc) using 1
  ext z
  constructor
  · rintro ⟨h,hR,hT⟩
    let U := h.toLp (u z)
    let D := (InnerProductSpace.toDual ℝ H U).toWeakDual
    have hK : D ∈ K := by
      change dist (InnerProductSpace.toDual ℝ H U) 0 ≤ R
      simpa only [dist_zero_right,LinearIsometryEquiv.norm_map] using hR
    refine ⟨(z,⟨D,hK⟩),⟨?_,?_⟩,rfl⟩
    · intro φ hφ hk
      change inner ℝ U _ = _
      rw [test_inner]
      exact integral_congr_ae (h.coeFn_toLp.mono fun x hx => congrArg (fun y : ℝ => φ x * y) hx)
    · intro y
      change ‖inner ℝ U (T.adjoint y)‖ ≤ _
      rw [T.adjoint_inner_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg y))
  · rintro ⟨⟨z',D⟩,⟨hφ,hT⟩,rfl⟩
    let U : H := (InnerProductSpace.toDual ℝ H).symm D.val.toStrongDual
    have hu' : Continuous (u z') := hu.comp (continuous_const.prodMk continuous_id)
    have rep : (U : V → ℝ) =ᵐ[volume] u z' := by
      apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp U).locallyIntegrable (by norm_num)) hu'.locallyIntegrable
      intro φ hφ' hφc
      let hm : MemLp φ 2 volume := hφ'.continuous.memLp_of_hasCompactSupport hφc
      change (∫ x, φ x * U x) = _
      rw [← test_inner U φ hm]
      exact InnerProductSpace.toDual_symm_apply.trans (hφ φ hφ'.continuous hφc)
    have h := (Lp.memLp U).ae_eq rep
    have hU : h.toLp (u z') = U := Lp.ext (h.coeFn_toLp.trans rep.symm)
    refine ⟨h,?_,?_⟩
    · rw [hU]
      have hR := D.property
      change dist D.val.toStrongDual 0 ≤ R at hR
      simpa only [U,LinearIsometryEquiv.norm_map,dist_zero_right] using hR
    · rw [hU]
      have hb := hT (T U)
      change ‖D.val.toStrongDual (T.adjoint (T U))‖ ≤ M * ‖T U‖ at hb
      rw [← InnerProductSpace.toDual_symm_apply, T.adjoint_inner_right] at hb
      change ‖inner ℝ (T U) (T U)‖ ≤ M * ‖T U‖ at hb
      rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at hb
      nlinarith [norm_nonneg (T U)]

/-- The Fourier transform of the complexification of a real L² slice. -/
noncomputable def realSliceFourier :
    Lp ℝ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (volume : Measure V) :=
  (((Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLpL 2 volume)

private theorem clipped_fourier_observation (m N : ℕ) :
    ∃ T : Lp ℝ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (volume : Measure V),
      ∀ U, ENNReal.ofReal (‖T U‖^2) = ∫⁻ x,
        ENNReal.ofReal (min (‖x‖^m) (N:ℝ)) * ENNReal.ofReal (‖realSliceFourier U x‖^2) := by
  let b (x : V) := Real.sqrt (min (‖x‖^m) (N:ℝ))
  have hb : MemLp b ⊤ volume := by
    apply memLp_top_of_bound (by dsimp [b]; fun_prop) (Real.sqrt N)
    exact Eventually.of_forall fun x => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
      (Real.sqrt_le_sqrt (min_le_right _ _))
  let B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let T := (B.holderL volume ⊤ 2 2 (hb.toLp b)).comp (realSliceFourier (V := V))
  refine ⟨T,fun U => ?_⟩
  let F := realSliceFourier U
  have rep : (T U : V → ℂ) =ᵐ[volume] fun x => b x • F x := by
    filter_upwards [B.coeFn_holder (r := 2) (hb.toLp b) F, hb.coeFn_toLp] with x hx hbx
    change (B.holder 2 (hb.toLp b) F : V → ℂ) x = _
    rw [hx,hbx]
    rfl
  have H := weighted_energy_eq_state_norm (T U) (w := fun _ => 1) (by intro x; norm_num)
    (f := fun x => b x • F x) (by simpa only [inv_one,one_smul] using rep)
  rw [← H]
  apply lintegral_congr
  intro x
  have hnn : 0 ≤ min (‖x‖^m) (N:ℝ) := le_min (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  simp only [ENNReal.ofReal_one,one_mul,← ofReal_norm,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),mul_pow,b,Real.sq_sqrt hnn,
    ENNReal.ofReal_mul hnn,F]

/-- Fixed physical L² and spectral moment bounds on a real continuous
field are jointly closed for compact-open convergence. -/
theorem isClosed_L2_spectral_moment (u : X → V → ℝ) (hu : Continuous u.uncurry)
    (m : ℕ) (R M : ℝ) (hM : 0 ≤ M) :
    IsClosed {z | ∃ h : MemLp (u z) 2 volume, ‖h.toLp (u z)‖ ≤ R ∧
      (∫⁻ x, ENNReal.ofReal (‖x‖^m) * ENNReal.ofReal (‖realSliceFourier (h.toLp (u z)) x‖^2)) ≤
        ENNReal.ofReal (M^2)} := by
  choose T hT using fun N => clipped_fourier_observation (V := V) m N
  let C (N : ℕ) := {z | ∃ h : MemLp (u z) 2 volume, ‖h.toLp (u z)‖ ≤ R ∧ ‖T N (h.toLp (u z))‖ ≤ M}
  have he : {z | ∃ h : MemLp (u z) 2 volume, ‖h.toLp (u z)‖ ≤ R ∧
      (∫⁻ x, ENNReal.ofReal (‖x‖^m) * ENNReal.ofReal (‖realSliceFourier (h.toLp (u z)) x‖^2))
        ≤ ENNReal.ofReal (M^2)} = ⋂ N, C N := by
    ext z
    constructor
    · rintro ⟨h,hR,hs⟩
      apply mem_iInter.mpr
      intro N
      refine ⟨h,hR,?_⟩
      have hh : ENNReal.ofReal (‖T N (h.toLp (u z))‖^2) ≤ ENNReal.ofReal (M^2) := by
        rw [hT]
        exact (lintegral_mono fun x => mul_le_mul (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl zero_le zero_le).trans hs
      have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh
      nlinarith [norm_nonneg (T N (h.toLp (u z)))]
    · intro hz
      have H := mem_iInter.mp hz
      obtain ⟨h,hR,_⟩ := H 0
      refine ⟨h,hR,?_⟩
      let F := realSliceFourier (h.toLp (u z))
      let f (N : ℕ) (x : V) := ENNReal.ofReal (min (‖x‖^m) (N:ℝ)) * ENNReal.ofReal (‖F x‖^2)
      have hm (N : ℕ) : Measurable (f N) := by dsimp [f]; fun_prop
      have hlim (x : V) : Tendsto (fun N => f N x) atTop (𝓝 (ENNReal.ofReal (‖x‖^m) * ENNReal.ofReal (‖F x‖^2))) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (‖x‖^m)] with N hN
        simp only [f,min_eq_left hN]
      calc
        _ = ∫⁻ x, liminf (fun N => f N x) atTop := lintegral_congr fun x => (hlim x).liminf_eq.symm
        _ ≤ liminf (fun N => ∫⁻ x, f N x) atTop := lintegral_liminf_le hm
        _ ≤ ENNReal.ofReal (M^2) := by
          apply (liminf_le_liminf (v := fun _ : ℕ => ENNReal.ofReal (M^2)) _).trans_eq (liminf_const _)
          apply Eventually.of_forall
          intro N
          obtain ⟨h',_,hN⟩ := H N
          change (∫⁻ x, ENNReal.ofReal (min (‖x‖^m) (N:ℝ)) * ENNReal.ofReal (‖realSliceFourier (h.toLp (u z)) x‖^2)) ≤ _
          rw [← hT]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hN 2)
  rw [he]
  exact isClosed_iInter fun N => isClosed_bounded_L2_observation u hu (T N) R M hM

end Measureman
#print axioms Measureman.isClosed_bounded_L2_observation

#print axioms Measureman.isClosed_L2_spectral_moment
