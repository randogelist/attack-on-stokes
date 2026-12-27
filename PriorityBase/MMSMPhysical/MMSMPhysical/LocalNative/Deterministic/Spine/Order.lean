import MMSMPhysical.LocalNative.main

/-! P3. A bounded injection between the upper and homogeneous coordinates. -/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable (M : Chart d Ω)

theorem rho_le_bessel (z : Ω) : M.ρ z ≤ M.bessel z := by
  have h := Real.sqrt_le_sqrt (show M.ρ z ^ 2 ≤ 1 + M.ρ z ^ 2 from
    le_add_of_nonneg_left zero_le_one)
  simpa only [Real.sqrt_sq (M.nonneg z), Chart.bessel] using h

def ratio (z : Ω) : ℝ :=
  Real.sqrt (M.ρ z ^ (d - 1)) / Real.sqrt (M.bessel z ^ d)

theorem ratio_nonneg (z : Ω) : 0 ≤ ratio M z :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem ratio_le (hd : 1 ≤ d) (z : Ω) :
    ratio M z ≤ Real.sqrt ((M.bessel z)⁻¹) := by
  have hb := M.bessel_pos z
  have hp := Real.sqrt_pos.mpr (pow_pos hb d)
  have he : (M.bessel z)⁻¹ * M.bessel z ^ d = M.bessel z ^ (d-1) := by
    have hs : M.bessel z ^ d = M.bessel z ^ ((d-1)+1) :=
      congrArg (fun n : ℕ => M.bessel z ^ n) (Nat.sub_add_cancel hd).symm
    rw [hs, pow_succ, mul_comm (M.bessel z ^ (d-1)) (M.bessel z),
      ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  apply (div_le_iff₀ hp).mpr
  rw [← Real.sqrt_mul (inv_nonneg.mpr hb.le), he]
  exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (M.nonneg z) (rho_le_bessel M z) _)

theorem ratio_le_one (z : Ω) : ratio M z ≤ 1 := by
  by_cases hd : 1 ≤ d
  · apply (ratio_le M hd z).trans
    exact (Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ (M.one_le_bessel z))).trans_eq
      Real.sqrt_one
  have h : d = 0 := by omega
  simp [ratio, h]

def bridgeSymbol : M.Symbol where
  g := ratio M
  mem := by
    have hm := M.meas
    have he : Measurable (ratio M) := by unfold ratio Chart.bessel; fun_prop
    apply memLp_top_of_bound he.aestronglyMeasurable 1
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (ratio_nonneg M z)]
      exact ratio_le_one M z
  even z := by simp only [ratio, Chart.bessel, M.even]

def bridge : M.X →L[ℝ] M.X := M.act (bridgeSymbol M)

theorem bridge_ae (x : M.X) : ∀ᵐ z ∂M.μ,
    (bridge M x).val z =
      (Real.sqrt (M.ρ z ^ (d - 1)) / Real.sqrt (M.bessel z ^ d)) • x.val z :=
  M.act_ae (bridgeSymbol M) x

theorem bridge_half (hd : 1 ≤ d) (x : M.X) : ‖bridge M x‖ ≤ ‖M.half x‖ := by
  rw [← one_mul ‖M.half x‖]
  apply M.scale_bound _ _ zero_le_one
  filter_upwards [bridge_ae M x, M.half_ae x] with z hx hy
  rw [hx, hy, one_mul, norm_smul, norm_smul]
  change ‖ratio M z‖ * _ ≤ _
  rw [Real.norm_of_nonneg (ratio_nonneg M z), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (ratio_le M hd z) (norm_nonneg _)

def twice : M.X →L[ℝ] M.X := M.lower.comp M.lower

theorem twice_injective : Function.Injective (twice M) := M.lower_inj.comp M.lower_inj

private theorem zero_fiber (x : M.X) :
    ∀ᵐ z ∂M.μ, M.ρ z = 0 → x.val z = 0 := by
  have hg : M.good x.val := x.property
  exact hg.mono fun _ h => h.2.2

theorem bridge_witness (x : M.X) : x.val =ᵐ[M.μ] M.raiseRaw (bridge M x) := by
  filter_upwards [bridge_ae M x, zero_fiber M x] with z hx hz
  change x.val z = Real.sqrt (M.bessel z ^ d) •
    ((Real.sqrt (M.ρ z ^ (d - 1)))⁻¹ • (bridge M x).val z)
  rw [hx]
  by_cases h : M.ρ z = 0
  · simp only [hz h, smul_zero]
  have hr := Real.sqrt_pos.mpr (pow_pos (lt_of_le_of_ne (M.nonneg z) (Ne.symm h)) (d-1))
  have hb := Real.sqrt_pos.mpr (pow_pos (M.bessel_pos z) d)
  rw [smul_smul, smul_smul, show Real.sqrt (M.bessel z ^ d) *
      (Real.sqrt (M.ρ z ^ (d-1)))⁻¹ *
      (Real.sqrt (M.ρ z ^ (d-1)) / Real.sqrt (M.bessel z ^ d)) = 1 by field_simp, one_smul]

theorem can_bridge (x : M.X) : M.canRaise (bridge M x) := ⟨x, bridge_witness M x⟩

theorem raise_bridge (x : M.X) : M.raise (bridge M x) = x :=
  M.encode_eq _ _ (bridge_witness M x)

theorem bridge_inj : Function.Injective (bridge M) :=
  Function.LeftInverse.injective (show Function.LeftInverse M.raise (bridge M) from raise_bridge M)

theorem bridge_raise {y : M.X} (h : M.canRaise y) : bridge M (M.raise y) = y := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [bridge_ae M (M.raise y), M.raise_ae y h, zero_fiber M y] with z hu hr hz
  rw [hu,hr]
  unfold Chart.raiseRaw unpack
  by_cases he : M.ρ z = 0
  · simp only [hz he, smul_zero]
  have hρ := Real.sqrt_pos.mpr (pow_pos (lt_of_le_of_ne (M.nonneg z) (Ne.symm he)) (d-1))
  have hb := Real.sqrt_pos.mpr (pow_pos (M.bessel_pos z) d)
  rw [smul_smul, smul_smul, show Real.sqrt (M.ρ z ^ (d-1)) / Real.sqrt (M.bessel z ^ d) *
      Real.sqrt (M.bessel z ^ d) * (Real.sqrt (M.ρ z ^ (d-1)))⁻¹ = 1 by field_simp, one_smul]

theorem core_zero : (0 : M.X) ∈ M.smoothCore := by
  intro m
  refine ⟨0, ?_⟩
  filter_upwards [Lp.coeFn_zero (E := Fiber d) (p := 2) (μ := M.μ)] with z hz
  change (0 : M.Full) z = M.bessel z ^ m • (0 : M.Full) z
  change (0 : M.Full) z = (0 : Fiber d) at hz
  rw [hz, smul_zero]

theorem higher_spec {x : M.X} (hx : x ∈ M.smoothCore) (m : ℕ) :
    (M.higher m x).val =ᵐ[M.μ] M.higherRaw m x := by
  obtain ⟨y,hy⟩ := hx m
  rw [Chart.higher, M.encode_eq _ y hy]
  exact hy

theorem commute (f g : M.Symbol) (x : M.X) : M.act f (M.act g x) = M.act g (M.act f x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.act_ae f (M.act g x), M.act_ae g (M.act f x),
    M.act_ae g x, M.act_ae f x] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_smul,smul_smul,mul_comm]

theorem lower_comm (f : M.Symbol) (x : M.X) : M.lower (M.act f x) = M.act f (M.lower x) := by
  change M.act M.halfSym (M.act M.halfSym (M.act f x)) = _
  rw [commute M M.halfSym f x, commute M M.halfSym f (M.act M.halfSym x)]
  rfl

theorem twice_comm (f : M.Symbol) (x : M.X) : twice M (M.act f x) = M.act f (twice M x) := by
  change M.lower (M.lower (M.act f x)) = _
  rw [lower_comm, lower_comm]
  rfl

def fromTrace (x : M.X) : M.X := by
  classical
  exact if h : ∃ z ∈ M.smoothCore, M.lower z = x then h.choose else 0

theorem fromTrace_lower {x : M.X} (hx : x ∈ M.smoothCore) :
    fromTrace M (M.lower x) = x := by
  classical
  have e : ∃ z ∈ M.smoothCore, M.lower z = M.lower x := ⟨x,hx,rfl⟩
  rw [fromTrace,dif_pos e]
  exact M.lower_inj e.choose_spec.2

theorem fromTrace_good (x : M.X) : fromTrace M x ∈ M.smoothCore := by
  classical
  unfold fromTrace
  split
  · rename_i h
    exact h.choose_spec.1
  · exact core_zero M

theorem fromTrace_norm (hd : 1 ≤ d) (x : M.X) :
    ‖bridge M (fromTrace M (M.lower x))‖ ≤ ‖M.half x‖ := by
  classical
  by_cases hx : x ∈ M.smoothCore
  · rw [fromTrace_lower M hx]
    exact bridge_half M hd x
  have he : ¬∃ z ∈ M.smoothCore, M.lower z = M.lower x := by
    rintro ⟨z,hz,h⟩
    apply hx
    rwa [M.lower_inj h] at hz
  rw [fromTrace,dif_neg he,map_zero,norm_zero]
  exact norm_nonneg _

end MMSMPhysical.LocalNative.Deterministic
end
