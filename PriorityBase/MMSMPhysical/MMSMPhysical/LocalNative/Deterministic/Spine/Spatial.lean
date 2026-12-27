import MMSMPhysical.LocalNative.Deterministic.Spine.Synthesis
import MMSMPhysical.LocalNative.Deterministic.Spine.Variation
import MMSMPhysical.LocalNative.Deterministic.Spine.Products

/-! Initial trace, slices and testing against bounded frequency bands. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}

def forcing (P : ProductFacts M) (z : ℝ → M.X) (t : ℝ) :=
  -(graphFlux P (M.half (z t)) (M.half (z t)))

theorem forcing_cont {P : ProductFacts M} {z : ℝ → M.X} {I : Set ℝ}
    (h : ContinuousOn z I) : ContinuousOn (forcing P z) I := by
  have hc := M.half.continuous.comp_continuousOn h
  exact (((graphFlux P).continuous.comp_continuousOn hc).clm_apply hc).neg

/-- Only the linearity of the initial Fourier transform and the trace
seminorm estimate are used. No continuity of the unbounded inverse. -/
structure InitialFacts (S : Model i M) : Prop where
  represented : ∀ a, S.Represented (initial i a)
  add : ∀ a b, S.lift (initial i (a+b)) = S.lift (initial i a) + S.lift (initial i b)
  smul : ∀ (c : ℝ) a, S.lift (initial i (c • a)) = c • S.lift (initial i a)
  trace : Continuous (fun a => M.lower (S.high (initial i a)))

structure SliceFacts (S : Model i M) (P : ProductFacts M) (ν : MMSM.RealViscosity) : Prop where
  represented : ∀ a u p H, Solves i ν a u p H → ∀ t ∈ Ico (0 : ℝ) H, S.Represented (u t)
  pressure : ∀ a u p H, Solves i ν a u p H → Gauge i p H →
    ∀ t ∈ Ico (0 : ℝ) H, S.pressure (u t) = p t
  continuous : ∀ a u p H, Solves i ν a u p H →
    ContinuousOn (fun t => S.high (u t)) (Ico 0 H)
  tested : ∀ a u p H, Solves i ν a u p H → ∀ t ∈ Ioo (0 : ℝ) H,
    let z := fun r => S.high (u r)
    Rate M ν z (forcing P z) t

variable {S : Model i M} {P : ProductFacts M}

def datum (c : CoreLaw S) (a₀ : InitialFacts S) : Data i →L[ℝ] M.X where
  toFun a := M.lower (S.high (initial i a))
  map_add' a b := by
    have e : S.high (initial i (a+b)) = S.high (initial i a) + S.high (initial i b) := by
      apply bridge_inj M
      rw [map_add, (S.identify c (a₀.represented _)).2.2, (S.identify c (a₀.represented a)).2.2,
        (S.identify c (a₀.represented b)).2.2, a₀.add]
    rw [e,map_add]
  map_smul' r a := by
    have e : S.high (initial i (r • a)) = r • S.high (initial i a) := by
      apply bridge_inj M
      rw [map_smul,(S.identify c (a₀.represented _)).2.2,(S.identify c (a₀.represented a)).2.2,
        a₀.smul]
    rw [e,map_smul] <;> rfl
  cont := a₀.trace

theorem slab_four {H h : ℝ} (hh : 0 < h) (hl : h < H)
    {z : ℝ → M.X} (hz : ContinuousOn z (Ico 0 H)) :
    MemLp (fun t => M.half (z t)) 4 (slabMeasure h) := by
  have hs : slabLength h = h := if_pos hh
  have hc : ContinuousOn (fun t => M.half (z t)) (Icc 0 (slabLength h)) :=
    M.half.continuous.comp_continuousOn (hz.mono fun _ hr =>
      ⟨hr.1, lt_of_le_of_lt (hr.2.trans_eq hs) hl⟩)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : MemLp (fun t => M.half (z t)) ∞ (slabMeasure h) :=
    memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)
  exact hi.mono_exponent le_top

theorem seed_represented (a₀ : InitialFacts S) (r : SliceFacts S P ν)
    {a : Data i} {s : ℝ} {b : SpaceField i} (hs : Seed i ν a s b) : S.Represented b := by
  rcases hs with ⟨_,hb⟩ | ⟨hs,H,hl,u,p,sol,_,hb⟩
  · rw [hb]
    exact a₀.represented a
  · rw [hb]
    exact r.represented _ _ _ _ sol _ ⟨hs,hl⟩

def spatial (hd : 2 ≤ d) (c : CoreLaw S) (a₀ : InitialFacts S) (r : SliceFacts S P ν) :
    SpatialEstimates i ν M S.lift where
  datum := datum c a₀
  flux := graphFlux P
  decode := S.read
  datum_eq _ := rfl
  datum_read a := congrArg Prod.fst (S.read_high c (a₀.represented a))
  charge := S.read_bound c (by omega)
  regular _ _ _ _ sol _ hh hl := slab_four hh hl (r.continuous _ _ _ _ sol)
  projected := by
    intro a u p H sol t ht
    let z := fun r => S.high (u r)
    have hc : ContinuousOn z (Icc 0 t) :=
      (r.continuous _ _ _ _ sol).mono (fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩)
    have h := variation (ν := ν) (f := forcing P z) ht.1 hc (forcing_cont hc)
      (fun s hs => r.tested _ _ _ _ sol s ⟨hs.1,hs.2.trans ht.2⟩)
    have hi : z 0 = S.high (initial i a) := congrArg S.high (start_value sol)
    rw [hi] at h
    exact h
  reconstruction := by
    intro a u p H sol g t ht
    change S.read (M.lower (S.high (u t))) = _
    rw [S.read_high c (r.represented _ _ _ _ sol t ht),r.pressure _ _ _ _ sol g t ht]

end MMSMPhysical.LocalNative.Deterministic
end
