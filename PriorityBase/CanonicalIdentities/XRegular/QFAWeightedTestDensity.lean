import XRegular.QFASolenoidalTestDensity
import MethbokeAddon.QuasiFeffermanA.H1Spectral

/-! Simultaneous approximation of Fourier derivatives by annular transverse
Schwartz fields in weighted whole-space energy norms. -/
namespace MethbokeAddon.QuasiFeffermanA.CompactTestDensity

open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform ContDiff Topology ComplexConjugate BigOperators
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open QFA.Endpoints.Representation
open AttackOnStokes.Bridges.FourierTrace AttackOnStokes.Bridges.EuclideanDensity

/-- One annular transverse Schwartz sequence converges after every Fourier
multiplier dominated by the indicated weight. -/
def HasWeightedAnnularApproximation (a : ComplexL2) (w : Space → ℝ) : Prop :=
  ∃ g : ℕ → SchwartzMap Space ComplexVector,
    (∀ n, annular (g n)) ∧ (∀ n ξ, ∑ i : Fin 3, (ξ i : ℂ) * (g n ξ i) = 0) ∧
    ∀ m : Space → ℂ, (∀ ξ, ‖m ξ‖ ≤ w ξ) →
      Tendsto (fun n => eLpNorm (fun ξ => m ξ • (g n ξ - a ξ)) 2 volume) atTop (𝓝 0)

set_option maxHeartbeats 800000 in
/-- Even smooth positive weights transfer native solenoidal L² density to
weighted approximation. The original L² representative fixes every limit. -/
theorem weighted_annular_approximation (a : solenoidal (euclidean 3)) (w : Space → ℝ)
    (hs : ContDiff ℝ ∞ w) (hpos : ∀ ξ, 0 < w ξ) (heven : ∀ ξ, w (-ξ) = w ξ)
    (hm : MemLp (fun ξ => w ξ • a.val ξ) 2 volume) :
    HasWeightedAnnularApproximation a.val w := by
  let A : ComplexL2 := hm.toLp (fun ξ => w ξ • a.val ξ)
  have he : (A : Space → ComplexVector) =ᵐ[volume] fun ξ => w ξ • a.val ξ := hm.coeFn_toLp
  have ha : admissible (euclidean 3) A := by
    have hr := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae he
    filter_upwards [a.property, he, hr] with ξ h hξ hneg
    change (∀ i, A (-ξ) i = conj (A ξ i)) ∧ ∑ i : Fin 3, (ξ i : ℂ) * A ξ i = 0
    rw [hξ, show A (-ξ) = _ from hneg, heven]
    constructor
    · intro i
      simp only [PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
      exact congrArg (fun c : ℂ => (w ξ : ℂ) * c) (h.1 i)
    · simp only [PiLp.smul_apply, Complex.real_smul]
      simp_rw [mul_left_comm (↑(ξ _) : ℂ) (↑(w ξ) : ℂ), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ h.2
  let target : solenoidal (euclidean 3) := ⟨A, ha⟩
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp (solenoidal_dense (d := 3) (by decide) target)
  choose q hq hAnn using (show ∀ n, ∃ q : Space → ComplexVector,
    (fun ξ => (b n).val ξ) =ᵐ[volume] q ∧ annular q from hb)
  let f (n : ℕ) (ξ : Space) := (w ξ)⁻¹ • q n ξ
  have hf (n) : annular (f n) := by
    obtain ⟨smooth,cpt,ε,hε,hzero⟩ := hAnn n
    exact ⟨(hs.inv fun ξ => (hpos ξ).ne').smul smooth, (show HasCompactSupport (f n) from cpt.smul_left (f := fun ξ => (w ξ)⁻¹)), ε, hε,
      fun ξ hξ => by simp [f, hzero ξ hξ]⟩
  let g (n : ℕ) := (hf n).2.1.toSchwartzMap (hf n).1
  have hg (n : ℕ) (ξ : Space) : g n ξ = (w ξ)⁻¹ • q n ξ := rfl
  refine ⟨g, hf, ?_, ?_⟩
  · intro n
    have htr : (fun ξ : Space => ∑ i : Fin 3, (ξ i : ℂ) * (g n ξ i)) = fun _ => 0 := by
      apply Measure.eq_of_ae_eq (μ := volume) _ _ continuous_const
      · filter_upwards [(b n).property, hq n] with ξ ht hξ
        change (∑ i : Fin 3, (ξ i : ℂ) * (g n ξ i)) = 0
        rw [hg, ← hξ]
        simp only [PiLp.smul_apply, Complex.real_smul]
        simp_rw [mul_left_comm (↑(ξ _) : ℂ) (↑((w ξ)⁻¹) : ℂ), ← Finset.mul_sum]
        exact mul_eq_zero_of_right _ ht.2
      · apply continuous_finsetSum
        intro i _
        exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul
          ((PiLp.continuous_apply 2 _ i).comp (g n).continuous)
    exact congrFun htr
  · intro m hmw
    have hLp : Tendsto (fun n => (b n).val) atTop (𝓝 A) := continuous_subtype_val.continuousAt.tendsto.comp hlim
    have upper := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae
    filter_upwards [he, hq n] with ξ hξ hqξ
    change ‖m ξ • (g n ξ - a.val ξ)‖ ≤ ‖(b n).val ξ - A ξ‖
    have hweight : (b n).val ξ - A ξ = w ξ • (g n ξ - a.val ξ) := by
      rw [hξ, hqξ, hg, smul_sub, smul_smul, mul_inv_cancel₀ (hpos ξ).ne', one_smul]
    rw [hweight, norm_smul, norm_smul, Real.norm_of_nonneg (hpos ξ).le]
    exact mul_le_mul_of_nonneg_right (hmw ξ) (norm_nonneg _)


open H1Spectral

/-- The physical H¹ velocity and all its directional Fourier derivatives have
joint annular transverse approximation. -/
theorem h1_weighted_annular_approximation {u : SpatialL2} (hsol : Solenoidal u)
    {G : Fin 3 → SpatialL2} (hu : SpatialWeakGradient u G) :
    HasWeightedAnnularApproximation (𝓕 (complexifyL2 u) : ComplexL2)
      (fun ξ => Real.sqrt (1 + ‖ξ‖ ^ 2)) := by
  let w (ξ : Space) := Real.sqrt (1 + ‖ξ‖ ^ 2)
  let a : ComplexL2 := 𝓕 (complexifyL2 u)
  have hc : ContDiff ℝ ∞ w := (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun ξ => by positivity)
  have hm : MemLp (fun ξ => w ξ • a ξ) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (hc.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable a))).2 ?_
    apply ((integrable_fourier_energy u).add (integrable_fourier_weighted hu)).congr
    filter_upwards with ξ
    change ‖a ξ‖^2 + ‖ξ‖^2 * ‖a ξ‖^2 = ‖w ξ • a ξ‖^2
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    ring
  exact weighted_annular_approximation ⟨a, fourier_admissible u hsol⟩ w hc
    (fun ξ => Real.sqrt_pos.2 (by positivity)) (fun ξ => by simp [w]) hm

set_option maxHeartbeats 850000 in
/-- The fourth Fourier moment places the full quadratic Sobolev weight in L². -/
theorem fourth_moment_weight_memLp {u : SpatialL2}
    (hu : Integrable (fun ξ : Space => ‖ξ‖^4 * ‖(𝓕 (complexifyL2 u) : ComplexL2) ξ‖^2)) :
    MemLp (fun ξ : Space => (1 + ‖ξ‖ ^ 2) • (𝓕 (complexifyL2 u) : ComplexL2) ξ) 2 volume := by
  let a : ComplexL2 := 𝓕 (complexifyL2 u)
  have hp : MemLp (fun ξ : Space => ‖ξ‖ ^ 2 • a ξ) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm ((show Continuous (fun ξ : Space => ‖ξ‖ ^ 2) from continuous_norm.pow 2).aestronglyMeasurable.smul (Lp.aestronglyMeasurable a))).2 ?_
    apply hu.congr
    filter_upwards with ξ
    change ‖ξ‖^4 * ‖a ξ‖^2 = ‖‖ξ‖^2 • a ξ‖^2
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  apply ((Lp.memLp a).add hp).ae_eq
  exact Filter.Eventually.of_forall fun ξ => by
    change a ξ + ‖ξ‖^2 • a ξ = (1 + ‖ξ‖^2) • a ξ
    rw [add_smul, one_smul]
/-- A finite fourth Fourier moment gives joint annular transverse approximation
through second order for the physical velocity. -/
theorem h2_weighted_annular_approximation {u : SpatialL2} (hsol : Solenoidal u)
    (hu : Integrable (fun ξ : Space => ‖ξ‖^4 * ‖(𝓕 (complexifyL2 u) : ComplexL2) ξ‖^2)) :
    HasWeightedAnnularApproximation (𝓕 (complexifyL2 u) : ComplexL2)
      (fun ξ => 1 + ‖ξ‖ ^ 2) := by
  exact weighted_annular_approximation ⟨_, fourier_admissible u hsol⟩ _ (contDiff_const.add (contDiff_norm_sq ℝ))
    (fun ξ => by positivity) (fun ξ => by simp) (fourth_moment_weight_memLp hu)

theorem coordinate_norm_le_h1_weight (ξ : Space) (i : Fin 3) :
    ‖(ξ i : ℂ)‖ ≤ Real.sqrt (1 + ‖ξ‖^2) := by
  rw [Complex.norm_real]
  apply (PiLp.norm_apply_le ξ i).trans
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  linarith

theorem coordinate_product_norm_le_h2_weight (ξ : Space) (i j : Fin 3) :
    ‖(ξ i : ℂ) * (ξ j : ℂ)‖ ≤ 1 + ‖ξ‖^2 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  exact (mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j) (norm_nonneg _) (norm_nonneg _)).trans (by nlinarith)

end MethbokeAddon.QuasiFeffermanA.CompactTestDensity
