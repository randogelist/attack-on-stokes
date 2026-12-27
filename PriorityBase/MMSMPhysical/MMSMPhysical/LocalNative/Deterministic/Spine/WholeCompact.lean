import MMSMPhysical.LocalNative.Deterministic.Spine.WholeTrace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
D05. Differentiation against a fixed compact test uses joint smoothness
only on the compact cylinder. The old pressure has no global bound here.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {ν H : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
local notation "X" => Euclidean.Space d

def tested (u : Euclidean.Velocity d) (g : Euclidean.Field d) (t : ℝ) : ℝ :=
  ∫ x, ⟪u t x, g x⟫_ℝ

private theorem compact_bound {R : ℝ} {w : ℝ × X → X}
    (hw : ContinuousOn w (Icc 0 R ×ˢ (univ : Set X)))
    {g : Euclidean.Field d} (cg : Continuous g) (kg : HasCompactSupport g) :
    ∃ b : X → ℝ, Integrable b ∧
      ∀ t ∈ Icc (0 : ℝ) R, ∀ x : X, ‖⟪w (t,x), g x⟫_ℝ‖ ≤ b x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod kg).exists_bound_of_continuousOn
    (hw.mono (fun _ hz => ⟨hz.1, mem_univ _⟩))
  refine ⟨fun x => C * ‖g x‖, (cg.integrable_of_hasCompactSupport kg).norm.const_mul C, ?_⟩
  intro t ht x
  by_cases hx : x ∈ tsupport g
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC (t,x) ⟨ht, hx⟩) (norm_nonneg _))
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem compact_slice {R : ℝ} {w : ℝ × X → X}
    (hw : ContinuousOn w (Icc 0 R ×ˢ (univ : Set X)))
    {g : Euclidean.Field d} (cg : Continuous g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) :
    AEStronglyMeasurable (fun x => ⟪w (t,x), g x⟫_ℝ) volume := by
  have hc : Continuous (fun x => w (t,x)) := continuousOn_univ.mp
    (hw.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
  exact (hc.inner cg).aestronglyMeasurable

theorem tested_continuous (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {g : Euclidean.Field d} (cg : Continuous g) (kg : HasCompactSupport g) :
    ContinuousOn (tested u g) (Ico 0 H) := by
  intro t ht
  obtain ⟨R, htR, hRH⟩ := exists_between ht.2
  have hw : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Icc 0 R ×ˢ (univ : Set X)) :=
    sol.velocity_smooth.continuousOn.mono
      (fun _ hz => active_of_time hH ⟨hz.1.1, hz.1.2.trans_lt hRH⟩)
  have he : ∀ᶠ s in 𝓝[Ico 0 H] t, s ∈ Icc (0 : ℝ) R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
      with s hs hlt
    exact ⟨hs.1, le_of_lt hlt⟩
  obtain ⟨b, hb, hB⟩ := compact_bound hw cg kg
  unfold ContinuousWithinAt tested
  apply tendsto_integral_filter_of_dominated_convergence b
  · exact he.mono (fun _ hs => compact_slice hw cg hs)
  · exact he.mono (fun s hs => .of_forall (hB s hs))
  · exact hb
  · apply ae_of_all
    intro x
    have hc : ContinuousOn (fun r => u r x) (Ico 0 H) :=
      sol.velocity_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => active_of_time hH hr)
    exact (hc.inner continuousOn_const) t ht

theorem tested_derivative (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {g : Euclidean.Field d} (cg : Continuous g) (kg : HasCompactSupport g)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) H) :
    HasDerivAt (tested u g)
      (∫ x, ⟪derivWithin (fun s => u s x) (Ici 0) t, g x⟫_ℝ) t := by
  obtain ⟨R, htR, hRH⟩ := exists_between ht.2
  let S := Icc (0 : ℝ) R ×ˢ (univ : Set X)
  let U (z : ℝ × X) := u z.1 z.2
  let V (z : ℝ × X) := fderivWithin ℝ U S z (1,0)
  have hu : ContDiffOn ℝ ∞ U S := sol.velocity_smooth.mono
    (fun _ hz => active_of_time hH ⟨hz.1.1, hz.1.2.trans_lt hRH⟩)
  have ud : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (ht.1.trans htR)).prod uniqueDiffOn_univ
  have hv : ContDiffOn ℝ ∞ V S := (hu.fderivWithin ud (by simp)).clm_apply contDiffOn_const
  have der (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) R) (x : X) :
      HasDerivAt (fun r => u r x) (V (s,x)) s := by
    have hn : S ∈ 𝓝 (s,x) := prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
    have hd := (hu.contDiffAt hn).differentiableAt (by simp)
    dsimp only [V]
    rw [fderivWithin_of_mem_nhds hn]
    exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have te (x : X) : derivWithin (fun s => u s x) (Ici 0) t = V (t,x) :=
    (der t ⟨ht.1, htR⟩ x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht.1.le)
  obtain ⟨b, hb, hB⟩ := compact_bound hv.continuousOn cg kg
  obtain ⟨c, hc, hC⟩ := compact_bound hu.continuousOn cg kg
  have ht' : t ∈ Icc (0 : ℝ) R := ⟨ht.1.le, htR.le⟩
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => ⟪u s x, g x⟫_ℝ) volume := by
    filter_upwards [Icc_mem_nhds ht.1 htR] with s hs
    exact compact_slice hu.continuousOn cg hs
  have hD : ∀ᵐ x ∂(volume : Measure X), ∀ s ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun r => ⟪u r x, g x⟫_ℝ) ⟪V (s,x), g x⟫_ℝ s := by
    exact .of_forall fun x s hs => by
      simpa only [inner_zero_right, zero_add] using
        (der s hs x).inner ℝ (hasDerivAt_const s (g x))
  simp_rw [te]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => ⟪u s x, g x⟫_ℝ) (F' := fun s x => ⟪V (s,x), g x⟫_ℝ)
    (Ioo_mem_nhds ht.1 htR) hm
    (hc.mono' (compact_slice hu.continuousOn cg ht') (.of_forall (hC t ht')))
    (compact_slice hv.continuousOn cg ht')
    (.of_forall fun x s hs => hB s ⟨hs.1.le, hs.2.le⟩ x) hb hD).2

end MMSMPhysical.LocalNative.Deterministic
end
