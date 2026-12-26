import EmporerAllDimensions.HerglotzDynamics.main
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Algebra

/-! Compact models of continuous time cannot forget a separated sequence
in times tending to zero. A translation semiflow on C([0,1], ℝ) does. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Filter Topology
open scoped unitInterval

/-- At time zero, convergence of the outputs forces convergence of the inputs.
No continuity of an inverse, or semigroup law, is assumed for S. -/
theorem compact_time_lift {A Y J : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {O : A} {S : A → Y → Y}
    (hc : Continuous (fun p : A × Y => S p.1 p.2)) (hid : ∀ y, S O y = y)
    {l : Filter J} {t : J → A} {u : J → Y} {y : Y}
    (ht : Tendsto t l (𝓝 O)) (hy : Tendsto (fun j => S (t j) (u j)) l (𝓝 y)) :
    Tendsto u l (𝓝 y) := by
  apply tendsto_nhds.mpr
  intro U hU hmem
  let G := {p : (A × Y) × Y | S p.1.1 p.2 ≠ p.1.2}
  have hg : IsOpen G := isOpen_ne_fun
    (hc.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd
  have hs : ({(O,y)} : Set (A × Y)) ×ˢ Uᶜ ⊆ G := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    change p = (O,y) at hp
    subst p
    change S O w ≠ y
    rw [hid]
    exact fun h => hw (h.symm ▸ hmem)
  obtain ⟨V, W, hV, _, hsub, hcw, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hU.isClosed_compl.isCompact hg hs
  have hv : V ∈ 𝓝 (O,y) := hV.mem_nhds (hsub (Set.mem_singleton _))
  have hv' : (fun j => (t j, S (t j) (u j))) ⁻¹' V ∈ l := (ht.prodMk_nhds hy) hv
  apply Filter.mem_of_superset hv'
  intro j hj
  change u j ∈ U
  by_contra hn
  have h : ((t j, S (t j) (u j)), u j) ∈ G := hprod ⟨hj, hcw hn⟩
  exact h rfl

/-- A necessary condition expressed entirely on the original state space.
It applies without any compactness or completeness of X. -/
theorem lift_through_embedding {A X Y J : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {O : A} {S : A → Y → Y} {T : A → X → X}
    (hc : Continuous (fun p : A × Y => S p.1 p.2)) (hid : ∀ y, S O y = y)
    {e : X → Y} (he : IsEmbedding e) (h : ∀ a x, S a (e x) = e (T a x))
    {l : Filter J} {t : J → A} {u : J → X} {x : X}
    (ht : Tendsto t l (𝓝 O)) (hx : Tendsto (fun j => T (t j) (u j)) l (𝓝 x)) :
    Tendsto u l (𝓝 x) := by
  apply he.tendsto_nhds_iff.mpr
  refine compact_time_lift hc hid ht ?_
  have hlim := (he.continuous.tendsto x).comp hx
  simpa only [Function.comp_def, h] using hlim

abbrev Signal := C(I, ℝ)

/-- Clamp negative times to zero. Only nonnegative times are used in the action. -/
def siteAt (t : ℝ) (x : I) : I :=
  ⟨min 1 (x.val + max t 0), le_min zero_le_one
    (add_nonneg x.property.1 (le_max_right _ _)), min_le_left _ _⟩

theorem siteAt_continuous : Continuous (fun p : ℝ × I => siteAt p.1 p.2) := by
  unfold siteAt
  exact Continuous.subtype_mk (continuous_const.min
    ((continuous_subtype_val.comp continuous_snd).add (continuous_fst.max continuous_const))) _

def slide (t : ℝ) (f : Signal) : Signal :=
  ⟨fun x => f (siteAt t x), f.continuous.comp
    (siteAt_continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem slide_continuous : Continuous (fun p : ℝ × Signal => slide p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : (ℝ × Signal) × I => (p.1.2, siteAt p.1.1 p.2)) :=
    continuous_fst.snd.prodMk (siteAt_continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  exact continuous_eval.comp h

theorem slide_zero (f : Signal) : slide 0 f = f := by
  apply ContinuousMap.ext
  intro x
  change f (siteAt 0 x) = f x
  apply congrArg f
  apply Subtype.ext
  change min 1 (x.val + max (0 : ℝ) 0) = x.val
  rw [max_self, add_zero, min_eq_right x.property.2]

theorem slide_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Signal) :
    slide (s + t) f = slide s (slide t f) := by
  apply ContinuousMap.ext
  intro x
  change f (siteAt (s+t) x) = f (siteAt t (siteAt s x))
  apply congrArg f
  apply Subtype.ext
  change min 1 (x.val + max (s+t) 0) =
    min 1 (min 1 (x.val + max s 0) + max t 0)
  rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht, ← add_assoc]
  rcases le_total 1 (x.val + s) with h | h
  · rw [min_eq_left h, min_eq_left (show 1 ≤ x.val + s + t by linarith),
      min_eq_left (show 1 ≤ 1 + t by linarith)]
  · rw [min_eq_right h]

def ramp (t : ℝ) : Signal :=
  ⟨fun x => max (t - x.val) 0 / t,
    ((continuous_const.sub continuous_subtype_val).max continuous_const).div_const t⟩

theorem slide_ramp {t : ℝ} (_ht : 0 < t) (ht' : t ≤ 1) : slide t (ramp t) = 0 := by
  apply ContinuousMap.ext
  intro x
  have hx : t ≤ (siteAt t x).val :=
    le_min ht' ((le_max_left t 0).trans (le_add_of_nonneg_left x.property.1))
  change max (t - (siteAt t x).val) 0 / t = 0
  rw [max_eq_right (sub_nonpos.mpr hx), zero_div]

theorem ramp_not_tendsto : ¬ Tendsto ramp (𝓝[>] 0) (𝓝 (0 : Signal)) := by
  intro h
  have hc : Continuous (fun f : Signal => f 0) := continuous_eval_const _
  have ht : Tendsto (fun t => ramp t 0) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    (hc.tendsto 0).comp h
  have he : Tendsto (fun t => ramp t 0) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    change (1 : ℝ) = max (t - 0) 0 / t
    rw [sub_zero, max_eq_left ht.le, div_self ht.ne']
  exact zero_ne_one (tendsto_nhds_unique ht he)

/-- A positive-time semiflow cannot in general be embedded in a compact
jointly continuous model. S may be extended constantly to negative times. -/
theorem no_compact_slide {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {S : ℝ → Y → Y} (hc : Continuous (fun p : ℝ × Y => S p.1 p.2))
    (hid : ∀ y, S 0 y = y) {e : Signal → Y} (he : IsEmbedding e) :
    ¬ ∀ t : ℝ, 0 ≤ t → ∀ f, S t (e f) = e (slide t f) := by
  intro h
  apply ramp_not_tendsto
  apply he.tendsto_nhds_iff.mpr
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine compact_time_lift hc hid ht ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht0 ht1
  change 0 < t at ht0
  change t < 1 at ht1
  change e 0 = S t (e (ramp t))
  rw [h t ht0.le, slide_ramp ht0 ht1.le]

#print axioms compact_time_lift
#print axioms lift_through_embedding
#print axioms slide_continuous
#print axioms slide_add
#print axioms no_compact_slide

end EmporerAllDimensions.HerglotzDynamics
end
