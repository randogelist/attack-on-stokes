import MMSMPhysical.LocalNative.Deterministic.Spine.WholeTests

/-!
D05. A strong derivative in physical L² identifies the a.e. derivative of
the original smooth representative. A countable sequence of forward
quotients suffices, even at zero. This avoids point evaluation on L².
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

theorem active_of_time (hH : 0 < H) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    Euclidean.Active (ENNReal.ofReal H) t :=
  ⟨ht.1, (ENNReal.ofReal_lt_ofReal_iff hH).mpr ht.2⟩

private theorem pointwise_diff (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) (x : Euclidean.Space d) :
    DifferentiableWithinAt ℝ (fun r => u r x) (Ici 0) t := by
  have hc : ContDiff ℝ ∞ (fun r : ℝ => (r, x)) := contDiff_id.prodMk contDiff_const
  have h : ContDiffOn ℝ ∞ (fun r => u r x) (Ico 0 H) :=
    sol.velocity_smooth.comp hc.contDiffOn (fun _ hr => active_of_time hH hr)
  apply (h.differentiableOn (by simp) t ht).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with r hr hlt
  exact ⟨hr, hlt⟩

theorem derivative_ae (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {U : ℝ → PhysicalL2 d} {A : PhysicalL2 d}
    (hu : ∀ r ∈ Ico (0 : ℝ) H, U r =ᵐ[volume] u r)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) (hd : HasDerivWithinAt U A (Ici 0) t) :
    A =ᵐ[volume] fun x => derivWithin (fun s : ℝ => u s x) (Ici 0) t := by
  have hm : 𝓝[>] t ≤ 𝓝[Ici (0 : ℝ) \ {t}] t :=
    nhdsWithin_mono _ (fun r hr => ⟨ht.1.trans (le_of_lt hr), ne_of_gt hr⟩)
  obtain ⟨r, hr⟩ := Filter.exists_seq_tendsto (𝓝[>] t)
  have hc := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp (hr.mono_right hm)
  obtain ⟨φ, hφ, hl⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  have hrt : ∀ᶠ n in atTop, r n ∈ Ico (0 : ℝ) H := by
    filter_upwards [hr.eventually self_mem_nhdsWithin,
      hr.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2))] with n hn hn'
    exact ⟨ht.1.trans (le_of_lt hn), hn'⟩
  have he : ∀ᵐ x ∂(volume : Measure (Euclidean.Space d)), ∀ n : ℕ,
      r n ∈ Ico (0 : ℝ) H → (slope U t (r n)) x = slope (fun s => u s x) t (r n) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : r n ∈ Ico (0 : ℝ) H
    · filter_upwards [Lp.coeFn_smul ((r n - t)⁻¹) (U (r n) - U t),
        Lp.coeFn_sub (U (r n)) (U t), hu (r n) hn, hu t ht] with x hs hb hx hy _
      simp only [slope_def_module, hs, Pi.smul_apply, hb, Pi.sub_apply, hx, hy]
    · exact .of_forall fun _ h => (hn h).elim
  filter_upwards [he, hl] with x hx hlim
  have hx' := ((hasDerivWithinAt_iff_tendsto_slope.mp
    (pointwise_diff hH sol ht x).hasDerivWithinAt).comp (hr.mono_right hm)).comp
      hφ.tendsto_atTop
  apply tendsto_nhds_unique hlim
  apply hx'.congr'
  filter_upwards [hφ.tendsto_atTop.eventually hrt] with n hn
  exact (hx (φ n) hn).symm

end MMSMPhysical.LocalNative.Deterministic
end
