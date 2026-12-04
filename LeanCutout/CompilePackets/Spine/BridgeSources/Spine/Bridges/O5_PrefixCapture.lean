import Spine.Bridges.O5_IntegratedMomentumGraph
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # O5 native capture reductions

The physical witness has strong trace at zero, weak time continuity,
and an energy inequality at almost every later starting time.
The finite-action continuation theorem need only give an a.e. continuous
energy-prefix representative: weak continuity upgrades its agreement
with the original path to all observation times.

Once the prefix is continuous, the later-energy inequality extends
from a.e. start to every start by the continuity of the dissipation
primitive. The graph's energy, divergence and mean constraints then
follow from the original Witness. The exact weak-gradient/physical
Fourier identity and integrated momentum localization remain explicit.
This is source preparation, not a compilation receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Interval BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

private theorem capture_horizon_pos (n : ℕ) : 0 < horizon n := by
  unfold horizon
  positivity

private theorem continuous_prefix_time (n : ℕ) (u : PrefixPath M n) :
    Continuous (extendPath M u) :=
  (continuous_extendPath M n).comp (continuous_const.prodMk continuous_id)

/-- Weak continuity of the original path is sufficient to upgrade
a.e. L² agreement with a continuous prefix to pointwise agreement.
This is useful for both O5-Capture and O5-Comparison. -/
theorem prefix_agreement_of_ae {ν : ℝ} {a : Field M} {n : ℕ}
    (p : LHPath M ν a) (u : PrefixPath M n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))] extendPath M u) :
    ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t := by
  intro t ht
  have H (b : Field M) :
      EqOn (fun r => ⟪p.1 r,b⟫_ℝ)
        (fun r => ⟪extendPath M u r,b⟫_ℝ) (Icc 0 (horizon n)) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ:=volume) (capture_horizon_pos n).ne
    · exact hae.mono fun r hr => congrArg (fun x : Field M => ⟪x,b⟫_ℝ) hr
    · exact (p.2.weakContinuous b).mono Icc_subset_Ici_self
    · exact ((continuous_prefix_time M n u).inner continuous_const).continuousOn
  let b := p.1 t - extendPath M u t
  have he : ⟪p.1 t,b⟫_ℝ = ⟪extendPath M u t,b⟫_ℝ := H b ht
  have hz : ⟪b,b⟫_ℝ = 0 := by
    change ⟪p.1 t - extendPath M u t,b⟫_ℝ = 0
    rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

private theorem dissip_nonnegative (g : Gradient (d:=d) (Ω:=Ω)) (t : ℝ) :
    0 ≤ dissip M g t :=
  integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The energy inequality extends to all restart times on a
strongly continuous finite prefix. In particular no countable choice
of good starting times or extra energy-equality hypothesis is needed. -/
theorem allStartEnergy_of_continuous {ν : ℝ} {a : Field M} {n : ℕ}
    (p : LHPath M ν a) (u : PrefixPath M n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))] extendPath M u) :
    ∀ s ∈ Icc 0 (horizon n), ∀ t ∈ Icc 0 (horizon n), s ≤ t →
      ‖extendPath M u t‖^2 +
        2*ν*(∫ r in Icc s t, dissip M p.2.grad r) ≤ ‖extendPath M u s‖^2 := by
  have agree := prefix_agreement_of_ae M p u hae
  intro s hs t ht hst
  by_cases hsame : s = t
  · subst s
    simp [integral_Icc_eq_integral_Ioc]
  have htpos : 0 < t := hs.1.trans_lt (lt_of_le_of_ne hst hsame)
  let f := dissip M p.2.grad
  let F (r : ℝ) := ∫ x in (0:ℝ)..r, f x
  have hi : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (p.2.finiteDissipation t ht.1)
  have hc : ContinuousOn F (Icc 0 t) := by
    simpa only [F, uIcc_of_le ht.1] using
      (intervalIntegral.continuousOn_primitive_interval' hi
        (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 t))
  have hsplit (r : ℝ) (hr : r ∈ Icc 0 t) :
      (∫ x in Icc r t, f x) = F t - F r := by
    have hir : IntervalIntegrable f volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).2
        ((p.2.finiteDissipation t ht.1).mono_set (Icc_subset_Icc le_rfl hr.2))
    have hirt : IntervalIntegrable f volume r t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).2
        ((p.2.finiteDissipation t ht.1).mono_set (Icc_subset_Icc hr.1 le_rfl))
    have H := intervalIntegral.integral_add_adjacent_intervals hir hirt
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2]
    dsimp [F]
    linarith
  let R (r : ℝ) := ‖extendPath M u t‖^2 + 2*ν*(F t - F r) -
    ‖extendPath M u r‖^2
  have hR : ContinuousOn R (Icc 0 t) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hc))).sub
      (((continuous_prefix_time M n u).norm.pow 2).continuousOn)
  have hgood : ∀ᵐ r ∂volume.restrict (Icc 0 t),
      ∀ q, r ≤ q → ‖p.1 q‖^2 +
        2*ν*(∫ x in Icc r q,dissip M p.2.grad x) ≤ ‖p.1 r‖^2 :=
    p.2.laterEnergy.filter_mono
      (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
  have hz : (fun r => max (R r) 0) =ᵐ[volume.restrict (Icc 0 t)] (fun _ => 0) := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with r hgoodr hr
    have hrH : r ∈ Icc 0 (horizon n) := ⟨hr.1, hr.2.trans ht.2⟩
    have h := hgoodr t hr.2
    rw [agree t ht, agree r hrH] at h
    change ‖extendPath M u t‖^2 + 2*ν*(∫ x in Icc r t,f x) ≤
      ‖extendPath M u r‖^2 at h
    rw [hsplit r hr] at h
    exact max_eq_right (sub_nonpos.mpr h)
  have H := Measure.eqOn_Icc_of_ae_eq (μ:=volume) htpos.ne
    hz (hR.max continuousOn_const) continuousOn_const
  have hRs : R s ≤ 0 := (le_max_left _ _).trans_eq (H ⟨hs.1,hst⟩)
  rw [hsplit s ⟨hs.1,hst⟩]
  exact sub_nonpos.mp hRs

variable {S : Type*} (datum : S → Field M)

/-- Capture the exact native divergence tests using the L² representative,
not by assuming that a chosen representative agrees pointwise in space. -/
theorem divergenceGraph_of_witness {ν : ℝ} {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))] extendPath M u) :
    (a,u) ∈ divergenceGraph (S:=S) M n := by
  have agree := prefix_agreement_of_ae M p u hae
  unfold divergenceGraph
  simp only [mem_iInter, mem_setOf_eq]
  intro t P
  change ⟪extendPath M u t.1,P.gradL2.toLp (testGradient M P.φ)⟫_ℝ = 0
  rw [← agree t.1 t.2,L2.inner_def]
  calc
    _ = ∫ x, ∑ i, p.2.raw t.1 x i * dx M P.φ i x ∂M.μ := by
      apply integral_congr_ae
      filter_upwards [p.2.represents t.1 t.2.1, MemLp.coeFn_toLp P.gradL2]
        with x hx hy
      rw [hx,hy]
      simp only [testGradient, inner_sum, real_inner_smul_right,
        EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, mul_comm]
    _ = 0 := p.2.divFree t.1 t.2.1 P.φ P.smoothCompact

/-- On a mean-zero domain of finite mass, the native vector mean implies
all constant-vector L² test identities. No integrability of an arbitrary
whole-space mean is required. -/
theorem meanGraph_of_witness {ν : ℝ} {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))] extendPath M u)
    (hfinite : M.zeroMean = true → IsFiniteMeasure M.μ) :
    (a,u) ∈ meanGraph (S:=S) M n := by
  have agree := prefix_agreement_of_ae M p u hae
  unfold meanGraph
  simp only [mem_iInter, mem_setOf_eq]
  intro hz t b hb
  letI : IsFiniteMeasure M.μ := hfinite hz
  change ⟪extendPath M u t.1,hb.toLp (fun _ => b)⟫_ℝ = 0
  rw [← agree t.1 t.2,L2.inner_def]
  have hir : Integrable (p.2.raw t.1) M.μ :=
    (memLp_one_iff_integrable.mp ((p.1 t.1).memLp.mono_exponent
      (by norm_num))).congr (p.2.represents t.1 t.2.1)
  calc
    _ = ∫ x, ⟪b,p.2.raw t.1 x⟫_ℝ ∂M.μ := by
      apply integral_congr_ae
      filter_upwards [p.2.represents t.1 t.2.1, MemLp.coeFn_toLp hb]
        with x hx hy
      rw [hx,hy,real_inner_comm]
    _ = ⟪b,∫ x, p.2.raw t.1 x ∂M.μ⟫_ℝ := integral_inner hir b
    _ = 0 := by rw [p.2.mean hz t.1 t.2.1,inner_zero_right]

/-- Supply the graph energy inequalities once the gradient charge is
bounded above almost everywhere by the original physical dissipation.
The calibration hypothesis is stated explicitly, without weakening
the original energy-path predicate. -/
theorem energyGraph_of_witness {ν : ℝ} {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))] extendPath M u)
    (hν : 0 < ν) (G : Field M → ℝ≥0∞)
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      G (p.1 r) ≤ ENNReal.ofReal (dissip M p.2.grad r)) :
    (a,u) ∈ energyGraph (S:=S) M ν n G := by
  have agree := prefix_agreement_of_ae M p u hae
  unfold energyGraph
  simp only [mem_iInter, mem_preimage]
  intro s t hst
  have h := allStartEnergy_of_continuous M p u hae s.1 s.2 t.1 t.2 hst
  let f := dissip M p.2.grad
  have hn : 0 ≤ ∫ r in Icc s.1 t.1,f r := integral_nonneg (dissip_nonnegative M _)
  have hi : IntegrableOn f (Icc s.1 t.1) :=
    (p.2.finiteDissipation t.1 t.2.1).mono_set (Icc_subset_Icc s.2.1 le_rfl)
  have hsub : Icc s.1 t.1 ⊆ Icc (0:ℝ) (horizon n) :=
    Icc_subset_Icc s.2.1 t.2.2
  have he : windowDissipation M n G s.1 t.1 u ≤
      ENNReal.ofReal (∫ r in Icc s.1 t.1,f r) := by
    unfold windowDissipation
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (dissip_nonnegative M _))]
    apply lintegral_mono_ae
    filter_upwards [hG.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem measurableSet_Icc] with r hr hrt
    rw [← agree r (hsub hrt)]
    exact hr
  refine ⟨?_,?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hn)).trans h
  · change windowDissipation M n G s.1 t.1 u ≤
      ENNReal.ofReal ((‖extendPath M u s.1‖^2 - ‖extendPath M u t.1‖^2)/(2*ν))
    apply he.trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (show 0 < 2*ν by positivity)).2
    linarith only [h]

/-- The remaining capture obligations are only an a.e. continuous
prefix representative, the physical gradient upper bound, and time-local
integrated weak momentum. Divergence, mean, initial trace and all
energy inequalities are supplied by the actual weak witness. -/
theorem physicalPrefixGraph_of_witness {ν : ℝ} {a : S} {n : ℕ}
    (p : LHPath M ν (datum a)) (u : PrefixPath M n)
    (hae : p.1 =ᵐ[volume.restrict (Icc 0 (horizon n))] extendPath M u)
    (hν : 0 < ν)
    (hfinite : M.zeroMean = true → IsFiniteMeasure M.μ)
    (G : Field M → ℝ≥0∞)
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 (horizon n)),
      G (p.1 r) ≤ ENNReal.ofReal (dissip M p.2.grad r))
    (hmomentum : (a,u) ∈ momentumGraph M datum ν n) :
    (a,u) ∈ physicalPrefixGraph M datum ν n G := by
  have agree := prefix_agreement_of_ae M p u hae
  have h0 : extendPath M u 0 = datum a :=
    (agree 0 ⟨le_rfl,(capture_horizon_pos n).le⟩).symm.trans p.2.initial
  exact ⟨⟨h0,hmomentum⟩,divergenceGraph_of_witness M datum p u hae,
    meanGraph_of_witness M datum p u hae hfinite,
    energyGraph_of_witness M datum p u hae hν G hG⟩

/-- Only the periodic native domain asks for a vector mean, and
its measure is the product of probability Haar measures. -/
theorem native_mean_finite (d : ℕ) (Ω : Domain) :
    (model d Ω).zeroMean = true → IsFiniteMeasure (model d Ω).μ := by
  cases Ω
  · intro _
    change IsFiniteMeasure (Measure.pi (fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
    infer_instance
  · intro h
    change false = true at h
    cases h

#check @native_mean_finite
#check @prefix_agreement_of_ae
#check @allStartEnergy_of_continuous
#check @physicalPrefixGraph_of_witness

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
