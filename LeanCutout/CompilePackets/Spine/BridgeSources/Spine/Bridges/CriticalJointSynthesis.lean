import Spine.Bridges.CriticalDampedPhase
import PriorityIdentities.FouriermanSynthesisCalculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

namespace AttackOnStokes.Bridges.CriticalJointSynthesis

open MeasureTheory Set Filter FourierTransform Mejor.Fourierman
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform BoundedContinuousFunction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {d : ℕ} {G E : Type*}
local notation "X" => EuclideanSpace ℝ (Fin d)

private def multiplier [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) : (G →ᵇ ℂ) →L[ℝ] Lp ℂ ∞ μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (f.memLp_top (μ := μ)).toLp f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
        intro f
        rw [one_mul]
        change ‖(f.memLp_top (μ := μ)).toLp f‖ ≤ ‖f‖
        rw [Lp.norm_toLp, eLpNorm_exponent_top]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun ξ => f.norm_coe_le_norm ξ))).trans_eq
            (ENNReal.toReal_ofReal (norm_nonneg _)))

private def w (freq : G → X) (ξ : G) := 1 + ‖freq ξ‖
private theorem cw [TopologicalSpace G] (freq : G → X) (hf : Continuous freq) : Continuous (w freq) :=
  continuous_const.add hf.norm
private theorem hw (freq : G → X) (ξ : G) : 1 ≤ w freq ξ := le_add_of_nonneg_right (norm_nonneg _)
private theorem hq (freq : G → X) (i : Fin d) (ξ : G) : |freq ξ i| ≤ w freq ξ :=
  (PiLp.norm_apply_le (freq ξ) i).trans (by unfold w; linarith)

variable [TopologicalSpace G]

private def kernel (freq : G → X) (hf : Continuous freq) (N : ℕ) (x : X) : G →ᵇ ℂ :=
  ∏ i : Fin d, CriticalDampedPhase.jet (w freq) (fun ξ => freq ξ i)
    (cw freq hf) ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous.comp hf)
    (hw freq) (hq freq i) N 0 (Nat.zero_le _) (2*Real.pi*x i)

private theorem kernel_smooth (freq : G → X) (hf : Continuous freq) (m : ℕ) :
    ContDiff ℝ m (kernel freq hf (m+1)) := by
  unfold kernel
  apply contDiff_prod
  intro i _
  apply (CriticalDampedPhase.regularity _ _ _ _ _ _ (j:=0) (m:=m) (N:=m+1) (by omega)).comp
  exact contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff

private theorem kernel_apply (freq : G → X) (hf : Continuous freq) (N : ℕ) (x : X) (ξ : G) :
    kernel freq hf N x ξ = ((w freq ξ ^ (N*d) : ℝ)⁻¹ : ℝ) * (𝐞 (inner ℝ (freq ξ) x) : ℂ) := by
  simp only [kernel,BoundedContinuousFunction.prod_apply,CriticalDampedPhase.jet_zero,Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
  congr 1
  · simp [pow_mul]
  · rw [Real.fourierChar_apply]
    congr 1
    simp only [PiLp.inner_apply,Real.inner_apply]
    push_cast
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Smooth polynomially weighted L¹ coefficient curves synthesize a jointly smooth
physical field. The time set may include an endpoint. -/
theorem smooth [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) (freq : G → X) (hf : Continuous freq) (J : Set ℝ)
    (F : ℝ → G → E) (hF : ∀ j : ℕ, ∃ U : ℝ → Lp E 1 μ, ContDiffOn ℝ ∞ U J ∧
      ∀ t ∈ J, ⇑(U t) =ᵐ[μ] fun ξ => (1+‖freq ξ‖)^j • F t ξ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => fouriermanSynthesis μ freq (F z.1) z.2) (J ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro m
  let N := m+1
  obtain ⟨U,hu,hU⟩ := hF (N*d)
  let L := ContinuousLinearMap.lsmul ℝ ℂ (E := E)
  let B := L.holderL μ ∞ 1 1
  let k := fun x : X => multiplier μ (kernel freq hf N x)
  have hk : ContDiff ℝ m k := (multiplier μ).contDiff.comp (kernel_smooth freq hf m)
  have hu' : ContDiffOn ℝ m (fun z : ℝ × X => U z.1) (J ×ˢ univ) := (contDiffOn_infty.mp hu m).comp contDiffOn_fst (prod_subset_preimage_fst J univ)
  have hk' : ContDiffOn ℝ m (fun z : ℝ × X => k z.2) (J ×ˢ univ) := (hk.comp contDiff_snd).contDiffOn
  have hb := ((B.contDiff.comp_contDiffOn hk').clm_apply hu')
  apply ((L1.integralCLM : Lp E 1 μ →L[ℝ] E).contDiff.comp_contDiffOn hb).congr
  intro z hz
  change _ = L1.integralCLM (B (k z.2) (U z.1))
  rw [← L1.integral_eq,L1.integral_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_holder (r:=1) (k z.2) (U z.1),
    ((kernel freq hf N z.2).memLp_top (μ:=μ)).coeFn_toLp, hU z.1 hz.1] with ξ h hkξ huξ
  apply Eq.trans _ h.symm
  change _ = k z.2 ξ • U z.1 ξ
  rw [show k z.2 ξ = kernel freq hf N z.2 ξ from hkξ,huξ,kernel_apply]
  simp only [Circle.smul_def,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
  congr 1
  have hne : (w freq ξ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (hw freq ξ)).ne'
  change _ = (((w freq ξ ^ (N*d))⁻¹ : ℝ) : ℂ) * _ * ((w freq ξ ^ (N*d) : ℝ) : ℂ)
  push_cast
  field_simp

/-- Local estimates on every compact positive time slab give joint smoothness on
the full positive time half-space. -/
theorem positive [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) (freq : G → X) (hf : Continuous freq) (F : ℝ → G → E)
    (hF : ∀ {a b : ℝ}, 0 < a → a < b → ∀ j : ℕ, ∃ U : ℝ → Lp E 1 μ, ContDiffOn ℝ ∞ U (Ioo a b) ∧
      ∀ t ∈ Ioo a b, ⇑(U t) =ᵐ[μ] fun ξ => (1+‖freq ξ‖)^j • F t ξ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => fouriermanSynthesis μ freq (F z.1) z.2) (Ioi 0 ×ˢ univ) := by
  intro z hz
  have ht : 0 < z.1 := hz.1
  have hs := smooth μ freq hf (Ioo (z.1/2) (z.1+1)) F (hF (by positivity) (by linarith))
  exact (hs.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith, by linarith⟩, mem_univ z.2⟩)).contDiffWithinAt

#print axioms positive
end
end AttackOnStokes.Bridges.CriticalJointSynthesis
