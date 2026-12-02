import Spine.Bridges.StokesSpectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace AttackOnStokes.Bridges.StokesHeat
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace Nat
noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
abbrev H : Type _ := ↥(solenoidal M)

def opExp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] V) : V →L[ℝ] V :=
  NormedSpace.exp L

private theorem series {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (L : V →L[ℝ] V) (x : V) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • (L^k) x) atTop (𝓝 (opExp L x)) := by
  let read := ContinuousLinearMap.apply ℝ V x
  have hh := read.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) L)
  simpa [opExp,read] using hh.tendsto_sum_nat

private theorem power_ae (L : H M →L[ℝ] H M) (g : α → ℝ)
    (hl : ∀ x : H M, ∀ᵐ ξ ∂M.μ, (L x).1 ξ = g ξ • x.1 ξ) (x : H M) (n : ℕ) :
    ∀ᵐ ξ ∂M.μ, ((L^n) x).1 ξ = (g ξ)^n • x.1 ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [ih,hl ((L^n) x)] with ξ hh he
    change (L ((L^n) x)).1 ξ = _
    rw [he,hh,smul_smul,pow_succ']

/-- The operator exponential of a bounded Fourier multiplier has the
scalar exponential symbol almost everywhere. -/
theorem exp_ae (L : H M →L[ℝ] H M) (g : α → ℝ)
    (hl : ∀ x : H M, ∀ᵐ ξ ∂M.μ, (L x).1 ξ = g ξ • x.1 ξ) (x : H M) :
    ∀ᵐ ξ ∂M.μ, (opExp L x).1 ξ = Real.exp (g ξ) • x.1 ξ := by
  let c (k : ℕ) := (k.factorial : ℝ)⁻¹
  let p (n : ℕ) : H M := ∑ k ∈ Finset.range n, c k • (L^k) x
  let q (n : ℕ) (ξ : α) := ∑ k ∈ Finset.range n, c k * (g ξ)^k
  have hp (n : ℕ) : ∀ᵐ ξ ∂M.μ, (p n).1 ξ = q n ξ • x.1 ξ := by
    induction n with
    | zero =>
      have hz : (p 0).1 = 0 := by simp [p]
      filter_upwards [Lp.coeFn_zero (Velocity d) 2 M.μ] with ξ he
      simp only [q,Finset.range_zero,Finset.sum_empty,zero_smul,hz]; exact he
    | succ n ih =>
      have he : (p (n+1)).1 = (p n).1 + c n • ((L^n) x).1 := by simp [p,Finset.sum_range_succ]
      filter_upwards [ih,power_ae M L g hl x n,Lp.coeFn_smul (c n) ((L^n) x).1,
        Lp.coeFn_add (p n).1 (c n • ((L^n) x).1)] with ξ ih hd hs ha
      rw [he,ha]; change (p n).1 ξ + (c n • ((L^n) x).1) ξ = _
      rw [hs]; change (p n).1 ξ + c n • ((L^n) x).1 ξ = _
      rw [ih,hd,smul_smul,← add_smul]; congr 1; simp [q,Finset.sum_range_succ]
  have hc : Tendsto p atTop (𝓝 (opExp L x)) := series L x
  obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_subtype_val.continuousAt.tendsto.comp hc)).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hp] with ξ hval hpoly
  have hh : Tendsto (fun n => q n ξ) atTop (𝓝 (Real.exp (g ξ))) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (g ξ)).tendsto_sum_nat
  apply tendsto_nhds_unique hval
  exact ((hh.comp hns.tendsto_atTop).smul_const (x.1 ξ)).congr (fun n => (hpoly (ns n)).symm)

/-- Contraction semigroup of the physical symbol. Clamping time only
extends it harmlessly outside the retarded integration interval. -/
def heatSymbol (b : Bool) (t : ℝ) : Symbol M where
  g ξ := Real.exp (-max 0 t * StokesSpectrum.wave M b ξ)
  mem := memLp_top_of_bound ((Real.continuous_exp.measurable.comp (measurable_const.mul (M.meas.sub measurable_const))).aestronglyMeasurable) 1
    (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) (StokesSpectrum.wave_nonneg _ _ _))
  even ξ := by simp [StokesSpectrum.wave,M.even]

abbrev heat (b : Bool) (t : ℝ) := multiplier M (heatSymbol M b t)

theorem physical {b : Bool} {t : ℝ} (ht : 0 ≤ t) (x : H M) :
    ∀ᵐ ξ ∂M.μ, (heat M b t x).1 ξ = Real.exp (-t*StokesSpectrum.wave M b ξ) • x.1 ξ := by
  filter_upwards [multiplier_ae M (heatSymbol M b t) x] with ξ he
  exact he.trans (by simp only [heatSymbol,max_eq_right ht])


private theorem sq_norm (x : H M) : ‖x‖^2 = ∫ ξ, ‖x.1 ξ‖^2 ∂M.μ := by
  change ‖x.1‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem contract (b : Bool) (t : ℝ) (x : H M) : ‖heat M b t x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq_norm,sq_norm]
  apply integral_mono_ae ((Lp.memLp (heat M b t x).1).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp x.1).integrable_norm_pow (p:=2) (by decide))
  filter_upwards [multiplier_ae M (heatSymbol M b t) x] with ξ he
  rw [he,norm_smul]; apply pow_le_pow_left₀ (by positivity)
  apply mul_le_of_le_one_left (norm_nonneg _)
  change ‖Real.exp _‖ ≤ 1; rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) (StokesSpectrum.wave_nonneg _ _ _)

theorem on_band {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (b : Bool) (n : ℕ) (x : H M) :
    StokesBand.propagator ((-ν) • StokesSpectrum.A M b n) t (StokesSpectrum.P M n x) =
      heat M b (ν*t) (StokesSpectrum.P M n x) := by
  let L : H M →L[ℝ] H M := t • ((-ν) • StokesSpectrum.A M b n)
  let g (ξ : α) := (t*(-ν))*(StokesSpectrum.generator M b n).g ξ
  have act (y : H M) : ∀ᵐ ξ ∂M.μ, (L y).1 ξ = g ξ • y.1 ξ := by
    change ∀ᵐ ξ ∂M.μ, (t • ((-ν) • (StokesSpectrum.A M b n y).1)) ξ = _
    filter_upwards [Lp.coeFn_smul t ((-ν) • (StokesSpectrum.A M b n y).1),Lp.coeFn_smul (-ν) (StokesSpectrum.A M b n y).1,
      multiplier_ae M (StokesSpectrum.generator M b n) y] with ξ h1 h2 h3
    rw [h1]; change t • ((-ν) • (StokesSpectrum.A M b n y).1) ξ = _
    rw [h2]; change t • ((-ν) • (StokesSpectrum.A M b n y).1 ξ) = _
    rw [h3,smul_smul,smul_smul]
  apply Subtype.ext; apply Lp.ext
  change ∀ᵐ ξ ∂M.μ, (opExp L (StokesSpectrum.P M n x)).1 ξ = _
  filter_upwards [exp_ae M L g act (StokesSpectrum.P M n x),physical M (mul_nonneg hν ht) (StokesSpectrum.P M n x),
    multiplier_ae M (cut M n) x] with ξ he hh hp
  rw [he,hh,hp]
  by_cases hn : M.m ξ ≤ n
  · simp only [g,StokesSpectrum.generator,cut,if_pos hn,one_smul]; congr 2; ring
  · simp [cut,hn]

#print axioms on_band
#print axioms exp_ae
#print axioms physical
end
end AttackOnStokes.Bridges.StokesHeat
