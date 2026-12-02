import Spine.Bridges.StokesInverse
import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.Analysis.Normed.Operator.Banach

namespace AttackOnStokes.Bridges.StokesSpectrum

open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace

noncomputable section


variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

abbrev H := solenoidal M
abbrev F (T : ℝ) := StokesGraph.TimeField (H M) T
abbrev J := multiplier M (lower M)
abbrev P (n : ℕ) := multiplier M (cut M n)

private def shift (inhomogeneous : Bool) : ℝ := if inhomogeneous then 1 else 0
private theorem shift_nonneg (h : Bool) : 0 ≤ shift h := by cases h <;> norm_num [shift]
private theorem shift_le_one (h : Bool) : shift h ≤ 1 := by cases h <;> norm_num [shift]

def wave (b : Bool) (ξ : α) := M.m ξ - shift b

theorem wave_nonneg (b : Bool) (ξ : α) : 0 ≤ wave M b ξ := sub_nonneg.mpr ((shift_le_one b).trans (M.one_le ξ))

def viscous (b : Bool) : Symbol M where
  g ξ := wave M b ξ / M.m ξ
  mem := memLp_top_of_bound ((M.meas.sub measurable_const).div M.meas).aestronglyMeasurable 1 (.of_forall fun ξ => by
    have hp := zero_lt_one.trans_le (M.one_le ξ)
    rw [Real.norm_of_nonneg (div_nonneg (wave_nonneg M b _) hp.le),div_le_one hp]
    exact sub_le_self _ (shift_nonneg b))
  even ξ := by simp [wave,M.even]

def generator (b : Bool) (n : ℕ) : Symbol M where
  g ξ := if M.m ξ ≤ n then wave M b ξ else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le M.meas measurable_const) (M.meas.sub measurable_const) measurable_const).aestronglyMeasurable) n (.of_forall fun ξ => by
    split
    · rename_i h; rw [Real.norm_of_nonneg (wave_nonneg M b _)]; exact (sub_le_self _ (shift_nonneg b)).trans h
    · simp)
  even ξ := by simp [wave,M.even]

def orderLift (n : ℕ) : Symbol M where
  g ξ := if M.m ξ ≤ n then M.m ξ else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le M.meas measurable_const) M.meas measurable_const).aestronglyMeasurable) n (.of_forall fun ξ => by
    split
    · rw [Real.norm_of_nonneg (zero_le_one.trans (M.one_le ξ))]; assumption
    · simp)
  even ξ := by simp [M.even]

abbrev D (b : Bool) := multiplier M (viscous M b)
abbrev A (b : Bool) (n : ℕ) := multiplier M (generator M b n)
abbrev W (n : ℕ) := multiplier M (orderLift M n)

private theorem symm (b : Bool) (n : ℕ) (x y : H M) :
    ⟪A M b n x,y⟫_ℝ = ⟪x,A M b n y⟫_ℝ := by
  change ⟪(A M b n x).1,y.1⟫_ℝ = ⟪x.1,(A M b n y).1⟫_ℝ
  rw [L2.inner_def,L2.inner_def]; apply integral_congr_ae
  filter_upwards [multiplier_ae M (generator M b n) x,multiplier_ae M (generator M b n) y] with ξ hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]

private theorem nonneg (b : Bool) (n : ℕ) (x : H M) : 0 ≤ ⟪x,A M b n x⟫_ℝ := by
  change 0 ≤ ⟪x.1,(A M b n x).1⟫_ℝ
  rw [L2.inner_def]; apply integral_nonneg_of_ae
  filter_upwards [multiplier_ae M (generator M b n) x] with ξ h
  rw [h,real_inner_smul_right]
  exact mul_nonneg (by dsimp only [generator]; split <;> first | exact wave_nonneg _ _ _ | exact le_rfl) real_inner_self_nonneg

private theorem eq_mul2 (f g h : Symbol M) (he : ∀ ξ, f.g ξ*g.g ξ = h.g ξ) (u : H M) :
    multiplier M f (multiplier M g u) = multiplier M h u := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M f (multiplier M g u),multiplier_ae M g u,multiplier_ae M h u] with ξ hf hg hh
  rw [hf,hg,hh,smul_smul,he]

private theorem commute (f g : Symbol M) (u : H M) : multiplier M f (multiplier M g u) = multiplier M g (multiplier M f u) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M f (multiplier M g u),multiplier_ae M g u,multiplier_ae M g (multiplier M f u),multiplier_ae M f u] with ξ hf hg hh hj
  rw [hf,hg,hh,hj,smul_smul,smul_smul,mul_comm]

theorem proj_idem (n : ℕ) (x : H M) : P M n (P M n x) = P M n x :=
  eq_mul2 M _ _ _ (fun ξ => by by_cases h : M.m ξ ≤ n <;> simp [cut,h]) x

theorem proj_gen (b : Bool) (n : ℕ) (x : H M) : P M n (A M b n x) = A M b n x :=
  eq_mul2 M _ _ _ (fun ξ => by by_cases h : M.m ξ ≤ n <;> simp [cut,generator,h]) x

theorem lowerLift (n : ℕ) (u : H M) : J M (J M (W M n u)) = P M n u := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (lower M) (J M (W M n u)),multiplier_ae M (lower M) (W M n u),
    multiplier_ae M (orderLift M n) u,multiplier_ae M (cut M n) u] with ξ h1 h2 h3 hc
  change (J M (J M (W M n u))).1 ξ = _
  rw [h1,h2,h3,hc,smul_smul,smul_smul]
  have hpos := zero_lt_one.trans_le (M.one_le ξ)
  by_cases hn : M.m ξ ≤ n
  · simp only [lower,cut,orderLift,if_pos hn]; rw [← mul_inv,Real.mul_self_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  · simp [lower,cut,orderLift,hn]

theorem genLift (b : Bool) (n : ℕ) (u : H M) : D M b (W M n u) = A M b n u :=
  eq_mul2 M _ _ _ (fun ξ => by
    have hp := zero_lt_one.trans_le (M.one_le ξ)
    by_cases hn : M.m ξ ≤ n <;> simp [viscous,orderLift,generator,hn,hp.ne']) u

theorem genProjected (b : Bool) (n : ℕ) (u : H M) : A M b n (P M n (J M (J M u))) = P M n (D M b u) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (generator M b n) (P M n (J M (J M u))),multiplier_ae M (cut M n) (J M (J M u)),
    multiplier_ae M (lower M) (J M u),multiplier_ae M (lower M) u,multiplier_ae M (cut M n) (D M b u),multiplier_ae M (viscous M b) u] with ξ hg hc h1 h2 hp hv
  rw [hg,hc,h1,h2,hp,hv]; simp only [smul_smul]
  have hpos := zero_lt_one.trans_le (M.one_le ξ)
  by_cases hn : M.m ξ ≤ n
  · simp only [generator,cut,viscous,lower,if_pos hn,one_mul]; congr 1; rw [← mul_inv,Real.mul_self_sqrt hpos.le,div_eq_mul_inv]
  · simp [generator,cut,hn]

private theorem norm_sq (x : Field M) : ‖x‖^2 = ∫ ξ, ‖x ξ‖^2 ∂M.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem highBound (b : Bool) (n : ℕ) (x : H M) :
    ‖P M n x‖^2 ≤ ‖P M n (J M (J M x)) + A M b n (P M n (J M (J M x)))‖^2 := by
  let z := P M n (J M (J M x))
  rw [genProjected]
  change ‖(P M n x).1‖^2 ≤ ‖z.1 + (P M n (D M b x)).1‖^2
  rw [norm_sq,norm_sq]
  apply integral_mono_ae ((Lp.memLp (P M n x).1).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp (z.1 + (P M n (D M b x)).1)).integrable_norm_pow (p:=2) (by decide))
  filter_upwards [multiplier_ae M (cut M n) x,Lp.coeFn_add z.1 (P M n (D M b x)).1,multiplier_ae M (cut M n) (J M (J M x)),
    multiplier_ae M (lower M) (J M x),multiplier_ae M (lower M) x,multiplier_ae M (cut M n) (D M b x),multiplier_ae M (viscous M b) x] with ξ h ha hz h1 h2 hc hd
  rw [h,ha]; simp only [Pi.add_apply,z]; rw [hz,h1,h2,hc,hd]
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  by_cases hn : M.m ξ ≤ n
  · simp only [cut,lower,viscous,if_pos hn,one_smul,smul_smul,one_mul,← mul_inv,Real.mul_self_sqrt hp.le,← add_smul,norm_smul,mul_pow]
    have hcoef : 1 ≤ (M.m ξ)⁻¹ + wave M b ξ / M.m ξ := by
      unfold wave; field_simp; linarith [shift_le_one b]
    have hab : 1 ≤ ‖(M.m ξ)⁻¹ + wave M b ξ / M.m ξ‖ := by rw [Real.norm_of_nonneg (zero_le_one.trans hcoef)]; exact hcoef
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hab)
  · simp [cut,hn]

theorem dataEnergy (b : Bool) (n : ℕ) (a : H M) : StokesBand.energy (A M b n) (P M n (J M a)) ≤ 2*‖a‖^2 := by
  let z := P M n (J M a)
  change ‖z.1‖^2 + ⟪z.1,(A M b n z).1⟫_ℝ ≤ 2*‖a.1‖^2
  rw [norm_sq,L2.inner_def,norm_sq,← integral_add ((Lp.memLp z.1).integrable_norm_pow (p:=2) (by decide))
    (L2.integrable_inner (𝕜 := ℝ) z.1 (A M b n z).1),← integral_const_mul]
  apply integral_mono_ae (((Lp.memLp z.1).integrable_norm_pow (p:=2) (by decide)).add (L2.integrable_inner (𝕜 := ℝ) z.1 (A M b n z).1))
    (((Lp.memLp a.1).integrable_norm_pow (p:=2) (by decide)).const_mul 2)
  filter_upwards [multiplier_ae M (generator M b n) z,multiplier_ae M (cut M n) (J M a),multiplier_ae M (lower M) a] with ξ hv hc hl
  change ‖z.1 ξ‖^2 + ⟪z.1 ξ,(A M b n z).1 ξ⟫_ℝ ≤ _
  rw [hv,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change ‖(P M n (J M a)).1 ξ‖^2 + _ * ‖(P M n (J M a)).1 ξ‖^2 ≤ _
  rw [hc,hl]
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  by_cases hn : M.m ξ ≤ n
  · simp only [cut,generator,lower,if_pos hn,one_smul,norm_smul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow,Real.sq_sqrt hp.le]
    have hh : (1+wave M b ξ) * (M.m ξ)⁻¹ ≤ 2 := by
      unfold wave; field_simp; linarith [M.one_le ξ,shift_nonneg b]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖a.1 ξ‖)]
  · simp [cut,generator,hn]


/-- All operator hypotheses of the unbounded graph are verified by the actual
Hermitian, solenoidal Fourier multipliers. -/
def spectrum (b : Bool) : StokesInverse.Spectrum (H M) where
  J := J M
  D := D M b
  cut := P M
  band := A M b
  lift := W M
  symm := symm M b
  nonneg := nonneg M b
  idem := proj_idem M
  supported := proj_gen M b
  commute n x := commute M (cut M n) (lower M) x
  lowerLift := lowerLift M
  genLift := genLift M b
  genProjected := genProjected M b
  contraction := (scale M).contraction
  strong := (scale M).strong
  highBound := highBound M b
  dataEnergy := dataEnergy M b

/-- All data and forcing yield a unique native trajectory. The forward
map reads its actual trace and unshifted differential equation. -/
def graphEquiv (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :
    StokesGraph.trajectories (J M) T ≃L[ℝ] (H M × F M T) := StokesInverse.equiv (spectrum M b) hT hν

theorem graphEquiv_apply (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : StokesGraph.trajectories (J M) T) :
    graphEquiv M b hT hν x = (x.1.1,x.1.2.2 + ν • (D M b).compLp x.1.2.1) := rfl

theorem graph_band_tendsto (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H M) (f : F M T) :
    Tendsto (fun n => (graphEquiv M b hT hν).symm (P M n a,(P M n).compLp f)) atTop (𝓝 ((graphEquiv M b hT hν).symm (a,f))) :=
  StokesInverse.band_tendsto (spectrum M b) hT hν a f

#print axioms graphEquiv
#print axioms graph_band_tendsto

end
end AttackOnStokes.Bridges.StokesSpectrum
