import Spine.Bridges.GraphPhaseRegularity
import Spine.Bridges.GraphData

namespace AttackOnStokes.Bridges.CriticalPhaseAction
open MeasureTheory Set Filter FourierTrace StokesSpectrum GraphPhaseRegularity
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (q : Ω → ℝ)
  (hq : Measurable q) (odd : ∀ ξ, q (M.reflect ξ) = -q ξ)

private theorem norm_of_ae {α E V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {u : Lp E 2 μ} {v : Lp V 2 μ}
    (h : ∀ᵐ a ∂μ, ‖u a‖ = ‖v a‖) : ‖u‖ = ‖v‖ := by
  simpa only [Lp.norm_def] using congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (p:=2) h)

private theorem phase_norm (h y : ℝ) : ‖Complex.exp ((h:ℂ)*((y:ℂ)*Complex.I))‖ = 1 := by
  simp [Complex.norm_exp,Complex.mul_re]

/-- The actual spatial phase action as a linear isometry on the real solenoidal chart. -/
def space (h : ℝ) : H M →ₗᵢ[ℝ] H M where
  toFun u := translate M q hq odd u h
  map_add' u v := by
    apply Subtype.ext; apply Lp.ext
    have H := Lp.coeFn_add (translate M q hq odd u h).val (translate M q hq odd v h).val
    filter_upwards [translate_ae M q hq odd (u+v) h, translate_ae M q hq odd u h,
      translate_ae M q hq odd v h,H,Lp.coeFn_add u.val v.val] with ξ h₁ hu hv ha hvv
    change (translate M q hq odd (u+v) h).val ξ = ((translate M q hq odd u h).val + _ ) ξ
    rw [h₁,ha]; change _ = (translate M q hq odd u h).val ξ + (translate M q hq odd v h).val ξ
    change _ • (u.val + v.val) ξ = _
    rw [hu,hv,hvv]; exact smul_add _ _ _
  map_smul' c u := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [translate_ae M q hq odd (c • u) h,translate_ae M q hq odd u h,
      Lp.coeFn_smul c (translate M q hq odd u h).val,Lp.coeFn_smul c u.val] with ξ h₁ hu hs hc
    change (translate M q hq odd (c • u) h).val ξ = (c • (translate M q hq odd u h).val) ξ
    rw [h₁,hs]; change _ • (c • u.val) ξ = c • (translate M q hq odd u h).val ξ
    rw [hu,hc]; exact smul_comm (Complex.exp ((h:ℂ)*((q ξ:ℂ)*Complex.I))) c (u.val ξ)
  norm_map' u := by
    change ‖(translate M q hq odd u h).val‖ = ‖u.val‖
    apply norm_of_ae
    filter_upwards [translate_ae M q hq odd u h] with ξ hξ
    rw [hξ,norm_smul,phase_norm,one_mul]

theorem space_zero (u : H M) : space M q hq odd 0 u = u := by
  apply Subtype.ext; apply Lp.ext
  change ⇑(translate M q hq odd u 0).val =ᵐ[M.μ] u.val
  simpa using translate_ae M q hq odd u 0

theorem space_continuous (u : H M) : Continuous (fun h => space M q hq odd h u) :=
  (translate_contDiff M q hq odd u 0 (by simpa using Lp.memLp u.val)).continuous

/-- All real Stokes symbols commute with the physical spatial phase. -/
theorem space_multiplier (h : ℝ) (S : Symbol M) (u : H M) :
    space M q hq odd h (multiplier M S u) = multiplier M S (space M q hq odd h u) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [translate_ae M q hq odd (multiplier M S u) h,
    multiplier_ae M S (space M q hq odd h u),multiplier_ae M S u,translate_ae M q hq odd u h]
    with ξ ht hS hr h
  change (translate M q hq odd (multiplier M S u) _).val ξ = _
  rw [ht,hS,hr]; change _ = S.g ξ • (translate M q hq odd u _).val ξ
  rw [h]; exact smul_comm _ _ _

/-- The same isometry on Bochner time channels. -/
def time (h T : ℝ) : F M T →ₗᵢ[ℝ] F M T where
  __ := ((space M q hq odd h).toContinuousLinearMap.compLpL 2 (volume.restrict (Icc 0 T))).toLinearMap
  norm_map' u := by
    apply norm_of_ae
    filter_upwards [(space M q hq odd h).toContinuousLinearMap.coeFn_compLp u] with t ht
    change ‖(space M q hq odd h).toContinuousLinearMap.compLp u t‖ = _
    rw [ht]; exact (space M q hq odd h).norm_map _

theorem time_ae (h T : ℝ) (u : F M T) :
    ⇑(time M q hq odd h T u) =ᵐ[volume.restrict (Icc 0 T)] fun t => space M q hq odd h (u t) :=
  (space M q hq odd h).toContinuousLinearMap.coeFn_compLp u

theorem time_zero (T : ℝ) (u : F M T) : time M q hq odd 0 T u = u := by
  apply Lp.ext
  filter_upwards [time_ae M q hq odd 0 T u] with t ht
  exact ht.trans (space_zero M q hq odd _)

theorem time_continuous (T : ℝ) (u : F M T) : Continuous (fun h => time M q hq odd h T u) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  let U := fun y => time M q hq odd y T u
  let err := fun y t => space M q hq odd y (u t) - space M q hq odd h (u t)
  apply strongLimit (𝓝 h) U (U h) err _ (fun t => 4*‖u t‖^2)
  · exact ((Lp.memLp u).integrable_norm_pow (p:=2) (by decide)).const_mul 4
  · exact .of_forall fun y => .of_forall fun t => by
      have le := norm_sub_le (space M q hq odd y (u t)) (space M q hq odd h (u t))
      simp only [LinearIsometry.norm_map] at le
      exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (by ring)
  · intro t
    have hc := (space_continuous M q hq odd (u t)).continuousAt (x:=h)
    simpa [err] using hc.tendsto.sub (tendsto_const_nhds (x:=space M q hq odd h (u t)))
  · intro y
    exact (Lp.coeFn_sub _ _).trans ((time_ae M q hq odd y T u).sub (time_ae M q hq odd h T u))

/-- The phase on the weighted native Stokes initial-plus-forcing coordinates. -/
def data (h T : ℝ) : GraphData.Data M T →ₗᵢ[ℝ] GraphData.Data M T :=
  (space M q hq odd h).withLpProdMap 2 (time M q hq odd h T)

theorem data_zero (T : ℝ) (u : GraphData.Data M T) : data M q hq odd 0 T u = u := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (H M) (F M T)).injective
  exact Prod.ext (space_zero M q hq odd _) (time_zero M q hq odd T _)

theorem data_continuous (T : ℝ) (u : GraphData.Data M T) : Continuous (fun h => data M q hq odd h T u) := by
  let W := WithLp.prodContinuousLinearEquiv 2 ℝ (H M) (F M T)
  exact W.symm.continuous.comp ((space_continuous M q hq odd u.fst).prodMk (time_continuous M q hq odd T u.snd))

#print axioms data_continuous
end
end AttackOnStokes.Bridges.CriticalPhaseAction
