import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Basic
namespace AttackOnStokes.Bridges.FourierProjection
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
noncomputable section

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

/-- The real physical frequency, embedded in the complex velocity Hilbert space. -/
def direction (ξ : α) : Velocity d := WithLp.toLp 2 (fun i => (M.coord ξ i : ℂ))

/-- The orthogonal Leray projection, at every frequency including zero. -/
def point (ξ : α) : Velocity d →L[ℝ] Velocity d :=
  (((ℂ ∙ direction M ξ)ᗮ).starProjection).restrictScalars ℝ

theorem point_formula (ξ : α) (v : Velocity d) :
    point M ξ v = v - (⟪direction M ξ,v⟫_ℂ / ((‖direction M ξ‖^2 : ℝ) : ℂ)) • direction M ξ := by
  change ((ℂ ∙ direction M ξ)ᗮ).starProjection v = _
  rw [Submodule.starProjection_orthogonal]
  change v - (ℂ ∙ direction M ξ).starProjection v = _
  rw [Submodule.starProjection_singleton]
  rfl

theorem point_norm (ξ : α) (v : Velocity d) : ‖point M ξ v‖ ≤ ‖v‖ :=
  ((ℂ ∙ direction M ξ)ᗮ).norm_starProjection_apply_le v

theorem point_zero (ξ : α) (h : ∀ i, M.coord ξ i = 0) (v : Velocity d) : point M ξ v = v := by
  have hv : direction M ξ = 0 := by ext i; simp [direction,h]
  simp [point_formula,hv]

theorem inner_direction (ξ : α) (v : Velocity d) :
    ⟪direction M ξ,v⟫_ℂ = ∑ i, (M.coord ξ i : ℂ) * v i := by
  simp [PiLp.inner_apply,direction,RCLike.inner_apply,mul_comm]

theorem fixed_iff (ξ : α) (v : Velocity d) : point M ξ v = v ↔ ∑ i, (M.coord ξ i : ℂ)*v i = 0 := by
  change ((ℂ ∙ direction M ξ)ᗮ).starProjection v = v ↔ _
  rw [Submodule.starProjection_eq_self_iff,Submodule.mem_orthogonal_singleton_iff_inner_right,inner_direction]

theorem point_idem (ξ : α) (v : Velocity d) : point M ξ (point M ξ v) = point M ξ v := by
  change ((ℂ ∙ direction M ξ)ᗮ).starProjection (((ℂ ∙ direction M ξ)ᗮ).starProjection v) = _
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ((ℂ ∙ direction M ξ)ᗮ).orthogonalProjectionOnto v |>.2

variable (hm : ∀ i, Measurable (fun ξ => M.coord ξ i))

include hm in
private theorem dir_meas : Measurable (direction M) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).measurable.comp
    (measurable_pi_lambda _ (fun i => Complex.continuous_ofReal.measurable.comp (hm i)))

include hm in
private theorem proj_mem (x : Field M) : MemLp (fun ξ => point M ξ (x ξ)) 2 M.μ := by
  apply (Lp.memLp x).norm.mono' _ (.of_forall fun ξ => point_norm M ξ (x ξ))
  have hd := (dir_meas M hm).aestronglyMeasurable (μ:=M.μ)
  simp_rw [point_formula]
  have hn := (Complex.continuous_ofReal.comp_aestronglyMeasurable (hd.norm.pow 2)).aemeasurable
  have hh := (hd.inner (Lp.memLp x).1 (𝕜:=ℂ)).aemeasurable
  exact (Lp.memLp x).1.sub ((hh.div hn).aestronglyMeasurable.smul hd)

def projected (x : Field M) : Field M := (proj_mem M hm x).toLp _

theorem projected_ae (x : Field M) : ∀ᵐ ξ ∂M.μ, projected M hm x ξ = point M ξ (x ξ) := (proj_mem M hm x).coeFn_toLp

private theorem sq_norm (x : Field M) : ‖x‖^2 = ∫ ξ, ‖x ξ‖^2 ∂M.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem projected_norm (x : Field M) : ‖projected M hm x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq_norm,sq_norm]
  apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp x).integrable_norm_pow (p:=2) (by decide))
  filter_upwards [projected_ae M hm x] with ξ he
  rw [he]; exact pow_le_pow_left₀ (norm_nonneg _) (point_norm M ξ _) 2

def leray : Field M →L[ℝ] Field M :=
  let L : Field M →ₗ[ℝ] Field M := {
    toFun := projected M hm
    map_add' x y := by
      apply Lp.ext
      filter_upwards [projected_ae M hm (x+y),projected_ae M hm x,projected_ae M hm y,
        Lp.coeFn_add x y,Lp.coeFn_add (projected M hm x) (projected M hm y)] with ξ h hx hy hxy hr
      rw [h,hxy,hr]; change point M ξ (x ξ + y ξ) = projected M hm x ξ + projected M hm y ξ
      rw [map_add,hx,hy]
    map_smul' c x := by
      apply Lp.ext
      filter_upwards [projected_ae M hm (c • x),projected_ae M hm x,Lp.coeFn_smul c x,
        Lp.coeFn_smul c (projected M hm x)] with ξ h hx hc hr
      change projected M hm (c • x) ξ = (c • projected M hm x) ξ
      rw [h,hc,hr]; change point M ξ (c • x ξ) = c • projected M hm x ξ
      rw [map_smul,hx] }
  L.mkContinuous 1 (fun x => by change ‖projected M hm x‖ ≤ _; rw [one_mul]; exact projected_norm M hm x)

theorem leray_fixed_iff (x : Field M) : leray M hm x = x ↔ ∀ᵐ ξ ∂M.μ, ∑ i, (M.coord ξ i : ℂ) * x ξ i = 0 := by
  constructor
  · intro h
    have hh : projected M hm x = x := h
    filter_upwards [projected_ae M hm x] with ξ he
    exact (fixed_iff M ξ _).mp ((hh ▸ he).symm)
  · intro h
    apply Lp.ext
    filter_upwards [h,projected_ae M hm x] with ξ hg he
    exact he.trans ((fixed_iff M ξ _).mpr hg)

theorem leray_idem (x : Field M) : leray M hm (leray M hm x) = leray M hm x := by
  rw [leray_fixed_iff]
  filter_upwards [projected_ae M hm x] with ξ hx
  simpa only [show leray M hm x = projected M hm x from rfl,hx] using (fixed_iff M ξ _).mp (point_idem M ξ (x ξ))


/-- Componentwise complex conjugation is a real linear isometry. -/
def conjugate (d : ℕ) : Velocity d ≃ₗᵢ[ℝ] Velocity d := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin d => Complex.conjLIE)

@[simp] theorem conjugate_apply (v : Velocity d) (i : Fin d) : conjugate d v i = conj (v i) := rfl

theorem point_conjugate (ξ : α) (v : Velocity d) : point M ξ (conjugate d v) = conjugate d (point M ξ v) := by
  have he : ⟪direction M ξ,conjugate d v⟫_ℂ = conj ⟪direction M ξ,v⟫_ℂ := by
    simp [inner_direction,conjugate_apply,map_sum]
  rw [point_formula,point_formula,he]
  ext i; simp [direction,conjugate_apply]

theorem point_reflect (hodd : ∀ ξ i, M.coord (M.reflect ξ) i = -M.coord ξ i) (ξ : α) (v : Velocity d) :
    point M (M.reflect ξ) v = point M ξ v := by
  have hd : direction M (M.reflect ξ) = -(direction M ξ) := by ext i; simp [direction,hodd]
  simp [point_formula,hd,neg_div,sub_eq_add_neg]

variable (hρ : MeasurePreserving M.reflect M.μ M.μ)

/-- Conjugate reflection acts on all L² fields before we restrict to
its fixed real subspace. -/
def reflection : Field M →L[ℝ] Field M :=
  ((conjugate d).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 M.μ).comp
    ((Lp.compMeasurePreservingₗᵢ (E:=Velocity d) (p:=2) ℝ M.reflect hρ).toContinuousLinearMap)

theorem reflection_ae (x : Field M) : ∀ᵐ ξ ∂M.μ, reflection M hρ x ξ = conjugate d (x (M.reflect ξ)) := by
  let y := Lp.compMeasurePreserving M.reflect hρ x
  filter_upwards [(conjugate d).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp y,Lp.coeFn_compMeasurePreserving x hρ] with ξ h hr
  exact h.trans (congrArg (conjugate d) hr)

theorem reflection_norm (x : Field M) : ‖reflection M hρ x‖ = ‖x‖ := by
  have h : ‖reflection M hρ x‖^2 = ‖Lp.compMeasurePreserving M.reflect hρ x‖^2 := by
    rw [sq_norm,sq_norm]; apply integral_congr_ae
    filter_upwards [reflection_ae M hρ x,Lp.coeFn_compMeasurePreserving x hρ] with ξ hh hr
    rw [hh,hr,(conjugate d).norm_map]; rfl
  rw [Lp.norm_compMeasurePreserving] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem reflection_involution (hρρ : Function.Involutive M.reflect) (x : Field M) : reflection M hρ (reflection M hρ x) = x := by
  apply Lp.ext
  filter_upwards [reflection_ae M hρ (reflection M hρ x), M.reflect_ae (reflection_ae M hρ x)] with ξ hh hr
  rw [hh,hr,hρρ]; ext i; simp

theorem reflection_fixed_iff (x : Field M) : reflection M hρ x = x ↔ ∀ᵐ ξ ∂M.μ, ∀ i, x (M.reflect ξ) i = conj (x ξ i) := by
  constructor
  · intro hx; filter_upwards [reflection_ae M hρ x] with ξ h i
    rw [hx] at h
    simpa using (congrArg (fun v : Velocity d => conj (v i)) h).symm
  · intro hx; apply Lp.ext
    filter_upwards [reflection_ae M hρ x,hx] with ξ he hh
    rw [he]; ext i; simp [hh]

theorem commute (hodd : ∀ ξ i, M.coord (M.reflect ξ) i = -M.coord ξ i) (x : Field M) :
    reflection M hρ (leray M hm x) = leray M hm (reflection M hρ x) := by
  apply Lp.ext
  filter_upwards [reflection_ae M hρ (leray M hm x),M.reflect_ae (projected_ae M hm x),projected_ae M hm (reflection M hρ x),
    reflection_ae M hρ x] with ξ hj hpr hp hjx
  rw [hj,show leray M hm x (M.reflect ξ) = _ from hpr,show leray M hm (reflection M hρ x) ξ = _ from hp,hjx,point_reflect M hodd,point_conjugate]

include hm hρ in
/-- The projections determine the original a.e. Hermitian and transverse
conditions exactly; both individual fixed spaces are topologically closed. -/
theorem closed_constraints :
    IsClosed {x : Field M | ∀ᵐ ξ ∂M.μ, ∀ i, x (M.reflect ξ) i = conj (x ξ i)} ∧
    IsClosed {x : Field M | ∀ᵐ ξ ∂M.μ, ∑ i, (M.coord ξ i : ℂ)*x ξ i=0} := by
  simp_rw [← reflection_fixed_iff M hρ,← leray_fixed_iff M hm]
  exact ⟨isClosed_eq (reflection M hρ).continuous continuous_id,isClosed_eq (leray M hm).continuous continuous_id⟩


def symmetrize : Field M →L[ℝ] Field M := (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + reflection M hρ)

theorem symmetrize_fixed (x : Field M) : symmetrize M hρ x = x ↔ reflection M hρ x=x := by
  change (2:ℝ)⁻¹ • (x+reflection M hρ x) = x ↔ _
  constructor
  · intro hx; have he := congrArg (fun y : Field M => (2:ℝ) • y) hx
    change (2:ℝ) • ((2:ℝ)⁻¹ • (x+reflection M hρ x)) = _ at he
    rw [smul_smul,show (2:ℝ)*2⁻¹=1 by norm_num,one_smul,two_smul] at he
    exact add_left_cancel he
  · intro hx; rw [hx,← two_smul ℝ x,smul_smul]; norm_num

def both : Field M →L[ℝ] Field M := (leray M hm).comp (symmetrize M hρ)

theorem symmetrize_norm (x : Field M) : ‖symmetrize M hρ x‖ ≤ ‖x‖ := by
  change ‖(2:ℝ)⁻¹ • (x+reflection M hρ x)‖ ≤ ‖x‖
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹)]
  have he := norm_add_le x (reflection M hρ x)
  rw [reflection_norm] at he
  linarith

theorem both_norm (x : Field M) : ‖both M hm hρ x‖ ≤ ‖x‖ :=
  (projected_norm M hm (symmetrize M hρ x)).trans (symmetrize_norm M hρ x)

theorem both_mem (hρρ : Function.Involutive M.reflect) (hodd : ∀ ξ i, M.coord (M.reflect ξ) i = -M.coord ξ i) (x : Field M) :
    admissible M (both M hm hρ x) := by
  have hs : reflection M hρ (symmetrize M hρ x) = symmetrize M hρ x := by
    change reflection M hρ ((2:ℝ)⁻¹ • (x+reflection M hρ x)) = (2:ℝ)⁻¹ • (x+reflection M hρ x)
    rw [map_smul,map_add,reflection_involution M hρ hρρ,add_comm]
  have hr : reflection M hρ (both M hm hρ x) = both M hm hρ x := by
    change reflection M hρ (leray M hm (symmetrize M hρ x)) = _
    rw [commute M hm hρ hodd,hs]; rfl
  have hp : leray M hm (both M hm hρ x) = both M hm hρ x := leray_idem M hm _
  exact ((reflection_fixed_iff M hρ _).mp hr).and ((leray_fixed_iff M hm _).mp hp)

theorem both_of_mem (x : Field M) (hx : admissible M x) : both M hm hρ x = x := by
  have hr := (reflection_fixed_iff M hρ x).mpr (hx.mono fun _ h => h.1)
  have hp := (leray_fixed_iff M hm x).mpr (hx.mono fun _ h => h.2)
  change leray M hm (symmetrize M hρ x) = x
  rw [(symmetrize_fixed M hρ x).mpr hr,hp]

theorem both_idem (hρρ : Function.Involutive M.reflect) (hodd : ∀ ξ i, M.coord (M.reflect ξ) i = -M.coord ξ i) (x : Field M) :
    both M hm hρ (both M hm hρ x) = both M hm hρ x := both_of_mem M hm hρ _ (both_mem M hm hρ hρρ hodd x)

theorem euclidean_projection (x : Field (euclidean d)) :
    let m := euclidean d
    let P := both m (fun i => (PiLp.continuous_apply 2 _ i).measurable) (Measure.measurePreserving_neg volume)
    admissible m (P x) ∧ (admissible m x → P x=x) := by
  refine ⟨both_mem _ _ _ (fun ξ => neg_neg ξ) (fun _ _ => rfl) x,both_of_mem _ _ _ x⟩

private theorem counting_invariant {β : Type*} [MeasurableSpace β] {f : β → β} (hm : Measurable f) (hi : Function.Involutive f) :
    MeasurePreserving f Measure.count Measure.count := by
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.count_apply (hs.preimage hm),Measure.count_apply hs,← hi.injective.encard_image]
  rw [image_preimage_eq _ hi.surjective]

theorem periodic_projection (homogeneous : Bool) (x : Field (periodic d homogeneous)) :
    let m := periodic d homogeneous
    let P := both m (fun _ => measurable_of_countable _) (counting_invariant (measurable_of_countable _) (fun ξ => Subtype.ext (neg_neg ξ.1)))
    admissible m (P x) ∧ (admissible m x → P x=x) := by
  refine ⟨both_mem _ _ _ (fun ξ => Subtype.ext (neg_neg ξ.1)) ?_ x,both_of_mem _ _ _ x⟩
  intro k i; change ((-(k.1 i) : ℤ) : ℝ) = -((k.1 i : ℤ) : ℝ); simp


/-- The ambient multiplier before restricting it to the real solenoidal
space. Even symbols include both spectral truncations and adjacent-order
embeddings. -/
def scalar (g : Symbol M) : Field M →L[ℝ] Field M :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E:=Velocity d)).holderL M.μ ∞ 2 2 (g.mem.toLp g.g)

private theorem scalar_ae (g : Symbol M) (x : Field M) :
    ∀ᵐ ξ ∂M.μ, scalar M g x ξ = g.g ξ • x ξ := by
  have he := (ContinuousLinearMap.lsmul ℝ ℝ (E:=Velocity d)).coeFn_holder (r:=2) (g.mem.toLp g.g) x
  filter_upwards [he,g.mem.coeFn_toLp] with ξ h hr; exact h.trans (by rw [hr]; rfl)

theorem leray_scalar (g : Symbol M) (x : Field M) :
    leray M hm (scalar M g x) = scalar M g (leray M hm x) := by
  apply Lp.ext
  filter_upwards [projected_ae M hm (scalar M g x),scalar_ae M g x,scalar_ae M g (leray M hm x),projected_ae M hm x] with ξ hl he hr hx
  rw [show leray M hm (scalar M g x) ξ = _ from hl,he,hr,show leray M hm x ξ = _ from hx,map_smul]

theorem reflection_scalar (g : Symbol M) (x : Field M) :
    reflection M hρ (scalar M g x) = scalar M g (reflection M hρ x) := by
  apply Lp.ext
  filter_upwards [reflection_ae M hρ (scalar M g x),M.reflect_ae (scalar_ae M g x),scalar_ae M g (reflection M hρ x),reflection_ae M hρ x] with ξ hl he hr hx
  rw [hl,he,hr,hx,g.even,map_smul]

theorem both_scalar (g : Symbol M) (x : Field M) :
    both M hm hρ (scalar M g x) = scalar M g (both M hm hρ x) := by
  change leray M hm ((2:ℝ)⁻¹ • (scalar M g x + reflection M hρ (scalar M g x))) = scalar M g (leray M hm ((2:ℝ)⁻¹ • (x+reflection M hρ x)))
  rw [reflection_scalar,← map_add,← map_smul,leray_scalar]

#print axioms both_scalar
#print axioms periodic_projection
#print axioms euclidean_projection
#print axioms closed_constraints
#print axioms commute
#print axioms leray_fixed_iff
end
end AttackOnStokes.Bridges.FourierProjection
