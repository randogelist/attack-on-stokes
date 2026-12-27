import MMSMPhysical.LocalNative.Deterministic.Spine.Spatial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-!
D04. The finite-band time equation only needs to be tested at order
zero on the open interval. Pass first to the primitive, then raise its
spatial order one step at a time using bounded cutoffs. The resulting
strong derivatives hold on the entire closed interval.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore Band
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω} {ν : MMSM.RealViscosity} {P : ProductFacts M}
variable {s T : ℝ} {z : ℝ → M.X}

def timeRHS (P : ProductFacts M) (ν : MMSM.RealViscosity) (x : M.X) : M.X :=
  (-ν.val) • (x - twice M x) - graphFlux P (M.half x) (M.half x)

/-- A spatial lift of the force and the finite-band equation. The
bootstrap is a mapping property of the force on smooth spatial paths.
There is no time derivative of an unbounded weight among these inputs. -/
structure TimeFacts (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (s T : ℝ) (z : ℝ → M.X) : Prop where
  rate : ∃ w : ℝ → M.X,
    (∀ t ∈ Icc s T, w t ∈ M.smoothCore) ∧
    (∀ t ∈ Icc s T, ∀ n : ℕ, B M n (twice M (w t)) = B M n (timeRHS P ν (z t))) ∧
    ∀ j : ℕ, (∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (z t)) (Icc s T)) →
      ∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (w t)) (Icc s T)
  projected : ∀ n : ℕ, ∀ t ∈ Ioo s T,
    HasDerivAt (fun r => B M n (twice M (z r))) (B M n (timeRHS P ν (z t))) t

namespace TimeFacts

private theorem higher_zero (M : Chart d Ω) (x : M.X) : M.higher 0 x = x := by
  unfold Chart.higher
  apply M.encode_eq
  exact .of_forall fun ξ => by simp [Chart.higherRaw]

private theorem cut_raise {x : M.X} (hx : x ∈ M.smoothCore) (n m : ℕ) :
    E M n (M.higher (m+1) x) = B M n (M.higher m x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [e_ae M n (M.higher (m+1) x), b_ae M n (M.higher m x),
    higher_spec M hx (m+1), higher_spec M hx m] with ξ he hb hs hm
  rw [he, hb, hs, hm]
  by_cases h : M.bessel ξ ≤ n
  · simp only [cut, weight, if_pos h, Chart.higherRaw, smul_smul, pow_succ', one_mul]
  · simp only [cut, weight, if_neg h, zero_smul]

private theorem cut_ext {x y : M.X} (h : ∀ n, E M n x = E M n y) : x = y := by
  have he : (fun n => E M n x) = fun n => E M n y := funext h
  exact tendsto_nhds_unique (strong M x) (he.symm ▸ strong M y)

private theorem prefix_cont {Y : Type*} [TopologicalSpace Y] {v : ℝ → Y}
    (hc : ContinuousOn v (Icc s T)) {t : ℝ} (ht : t ∈ Icc s T) :
    ContinuousOn v (Icc s t) :=
  hc.mono (fun _ hr => ⟨hr.1, hr.2.trans ht.2⟩)

/-- The cutoff identity for the differentiated equation gives a primitive
for the original path, by the injectivity of the two lowerings. -/
private theorem base_primitive (h : TimeFacts P ν s T z)
    (hc : ContinuousOn z (Icc s T)) {w : ℝ → M.X} (cw : ContinuousOn w (Icc s T))
    (hr : ∀ t ∈ Icc s T, ∀ n : ℕ, B M n (twice M (w t)) = B M n (timeRHS P ν (z t)))
    {t : ℝ} (ht : t ∈ Icc s T) :
    z t = z s + ∫ r in s..t, w r := by
  apply twice_injective M
  apply band_ext
  intro n
  let L := (B M n).comp (twice M)
  have hc' : ContinuousOn (fun r => L (z r)) (Icc s t) :=
    L.continuous.comp_continuousOn (prefix_cont hc ht)
  have cw' : ContinuousOn (fun r => L (w r)) (Icc s t) :=
    L.continuous.comp_continuousOn (prefix_cont cw ht)
  have hd : ∀ r ∈ Ioo s t, HasDerivAt (fun u => L (z u)) (L (w r)) r := by
    intro r hu
    have hu' : r ∈ Ioo s T := ⟨hu.1, hu.2.trans_le ht.2⟩
    exact (h.projected n r hu').congr_deriv (hr r ⟨hu'.1.le, hu'.2.le⟩ n).symm
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc' hd
    (cw'.intervalIntegrable_of_Icc ht.1)
  change L (z t) = L (z s + ∫ r in s..t, w r)
  rw [map_add, ← L.intervalIntegral_comp_comm ((prefix_cont cw ht).intervalIntegrable_of_Icc ht.1),
    eq]
  abel

/-- At each step, the bounded operator B acts on the old integral and
the projection E acts on the new one. -/
private theorem high_primitive {w : ℝ → M.X}
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore) (hw : ∀ t ∈ Icc s T, w t ∈ M.smoothCore)
    (cw : ∀ m, ContinuousOn (fun r => M.higher m (w r)) (Icc s T))
    (base : ∀ t ∈ Icc s T, z t = z s + ∫ r in s..t, w r) (m : ℕ)
    (t : ℝ) (ht : t ∈ Icc s T) :
    M.higher m (z t) = M.higher m (z s) + ∫ r in s..t, M.higher m (w r) := by
  induction m with
  | zero => simpa only [higher_zero] using base t ht
  | succ m ih =>
      have hs : s ∈ Icc s T := ⟨le_rfl, ht.1.trans ht.2⟩
      have hi (k : ℕ) :
          IntervalIntegrable (fun r => M.higher k (w r)) volume s t :=
        (prefix_cont (cw k) ht).intervalIntegrable_of_Icc ht.1
      apply cut_ext (M := M)
      intro n
      rw [cut_raise (hz t ht), map_add, cut_raise (hz s hs), ih, map_add,
        ← (E M n).intervalIntegral_comp_comm (hi (m+1)),
        ← (B M n).intervalIntegral_comp_comm (hi m)]
      apply congrArg (B M n (M.higher m (z s)) + ·)
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      exact (cut_raise (hw r ⟨hr.1, hr.2.trans ht.2⟩) n m).symm

/-- Prove both one-sided statements from a continuous extension of the
integrand. The primitive itself is compared only on the closed interval. -/
private theorem from_primitive {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f g : ℝ → Y} (cg : ContinuousOn g (Icc s T))
    (hi : ∀ t ∈ Icc s T, f t = f s + ∫ r in s..t, g r)
    {t : ℝ} (ht : t ∈ Icc s T) : HasDerivWithinAt f (g t) (Icc s T) t := by
  let k := fun r : ℝ => max s (min r T)
  let v := fun r => g (k r)
  have hm (r : ℝ) : k r ∈ Icc s T :=
    ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_right _ _)⟩
  have cv : Continuous v :=
    cg.comp_continuous (show Continuous k by unfold k; fun_prop) hm
  have he (r : ℝ) (hr : r ∈ Icc s T) : v r = g r := by
    simp only [v,k,min_eq_left hr.2,max_eq_right hr.1]
  have hd := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable s t)
    cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have hd' : HasDerivAt (fun u => f s + ∫ r in s..u, v r) (v t) t := hd.const_add (f s)
  rw [← he t ht]
  apply hd'.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  rw [hi u hu]
  apply congrArg (f s + ·)
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hu.1] at hr
  exact (he r ⟨hr.1, hr.2.trans hu.2⟩).symm

private theorem next_order {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : ℕ} {f g : ℝ → Y} (hT : s < T) (hg : ContDiffOn ℝ j g (Icc s T))
    (hd : ∀ t ∈ Icc s T, HasDerivWithinAt f (g t) (Icc s T) t) :
    ContDiffOn ℝ (↑(j+1) : ℕ∞ω) f (Icc s T) := by
  have hu := uniqueDiffOn_Icc hT
  rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨fun t ht => (hd t ht).differentiableWithinAt, ?_, ?_⟩
  · intro hn
    simp at hn
  · exact hg.congr (fun t ht => (hd t ht).derivWithin (hu t ht))

end TimeFacts

open TimeFacts

theorem upgrade (hs : 0 ≤ s) (hT : s < T)
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore)
    (hc : ∀ m, ContinuousOn (fun t => M.higher m (z t)) (Icc s T))
    (h : TimeFacts P ν s T z) :
    (∀ m, ContDiffOn ℝ ∞ (fun t => M.higher m (z t)) (Icc s T)) ∧
    ∀ t ∈ tailSet s T, HasDerivWithinAt (fun r => twice M (z r))
      ((-ν.val) • (z t - twice M (z t)) - graphFlux P (M.half (z t)) (M.half (z t)))
      (Ici 0) t := by
  obtain ⟨w, hw, hr, boot⟩ := h.rate
  have zero : ∀ m, ContDiffOn ℝ (↑(0 : ℕ) : ℕ∞ω)
      (fun r => M.higher m (z r)) (Icc s T) := by
    intro m
    simpa only [Nat.cast_zero, contDiffOn_zero] using hc m
  have cw : ∀ m, ContinuousOn (fun r => M.higher m (w r)) (Icc s T) := by
    intro m
    simpa only [Nat.cast_zero, contDiffOn_zero] using boot 0 zero m
  have cz : ContinuousOn z (Icc s T) := by simpa only [higher_zero] using hc 0
  have cw₀ : ContinuousOn w (Icc s T) := by simpa only [higher_zero] using cw 0
  have base : ∀ t ∈ Icc s T, z t = z s + ∫ r in s..t, w r :=
    fun _ ht => base_primitive h cz cw₀ hr ht
  have hd (m : ℕ) (t : ℝ) (ht : t ∈ Icc s T) :
      HasDerivWithinAt (fun r => M.higher m (z r)) (M.higher m (w t)) (Icc s T) t :=
    from_primitive (cw m) (high_primitive hz hw cw base m) ht
  constructor
  · have all (j : ℕ) : ∀ m, ContDiffOn ℝ j (fun r => M.higher m (z r)) (Icc s T) := by
      induction j with
      | zero => exact zero
      | succ j ih => exact fun m => next_order hT (boot j ih m) (hd m)
    exact fun m => contDiffOn_infty.mpr (fun j => all j m)
  · intro t ht
    have hst : s ≤ t := by
      rcases ht.2.1 with h0 | hl
      · exact h0.le.trans ht.1
      · exact hl.le
    have ht' : t ∈ Icc s T := ⟨hst, ht.2.2.le⟩
    have hm : Icc s T ∈ 𝓝[Ici (0 : ℝ)] t := by
      rcases hs.eq_or_lt with h0 | hp
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2.2)] with r hr hlt
        exact ⟨h0.ge.trans hr, le_of_lt hlt⟩
      · have hl := ht.2.1.resolve_left hp.ne'
        exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl ht.2.2)
    have dz := (from_primitive cw₀ base ht').mono_of_mem_nhdsWithin hm
    exact ((twice M).hasFDerivAt.comp_hasDerivWithinAt t dz).congr_deriv
      (band_ext (hr t ht'))

end MMSMPhysical.LocalNative.Deterministic
end
