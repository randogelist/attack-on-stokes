import PriorityBase.FouriermanPressureOverlap

namespace Mejor.Fourierman
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "T" => UnitAddTorus (Fin d)
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

private abbrev cylinder (I : Set ℝ) : Set (ℝ × X) := {z | z.1 ∈ I}

def fouriermanAdvection (u : X → X) (x : X) : X := fderiv ℝ u x (u x)

def fouriermanLaplacian (u : X → X) (x : X) : X :=
  ∑ j : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)

/-- The physical unforced equations on a time interval. The covering map is
the identity on the whole space and reduction modulo the unit lattice on the
torus. The probability measure specifies the pressure normalization. -/
structure FouriermanClassicalOn (π : X → Ω) (γ : Measure Ω) (ν : ℝ) (I : Set ℝ)
    (u : ℝ → Ω → X) (p : ℝ → Ω → ℝ) : Prop where
  velocitySmooth : ContDiffOn ℝ ∞ (fun z : ℝ × X => u z.1 (π z.2)) (cylinder I)
  pressureSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × X => p z.1 (π z.2)) (cylinder I)
  solenoidal : ∀ t ∈ I, ∀ x : X, ∑ j : Fin d, (fderiv ℝ (u t ∘ π) x (EuclideanSpace.single j 1)) j = 0
  momentum : ∀ t ∈ I, ∀ x : X, deriv (fun s => u s (π x)) t + fouriermanAdvection (u t ∘ π) x +
    gradient (p t ∘ π) x = ν • fouriermanLaplacian (u t ∘ π) x
  pressureIntegrable : ∀ t ∈ I, Integrable (p t) γ
  pressureMean : ∀ t ∈ I, ∫ x, p t x ∂γ = 0

private theorem slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → X → F} {I : Set ℝ} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (cylinder I))
    {s : ℝ} (hs : s ∈ I) : ContDiff ℝ ∞ (f s) :=
  contDiffOn_univ.mp (hf.comp (contDiff_prodMk_right s).contDiffOn (fun _ _ => hs))

private theorem time_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → X → F} {I : Set ℝ} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (cylinder I))
    (x : X) : ContinuousOn (fun s => f s x) I :=
  hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => hs)

variable {π : EuclideanSpace ℝ (Fin d) → Ω} {γ : Measure Ω} {ν : ℝ} {a b : ℝ}
variable {u v w : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {p q : ℝ → Ω → ℝ}

omit [TopologicalSpace Ω] in
private theorem normalized_eq {p q : Ω → ℝ} [IsProbabilityMeasure γ] (hp : Integrable p γ) (hq : Integrable q γ)
    (hp₀ : ∫ x, p x ∂γ = 0) (hq₀ : ∫ x, q x ∂γ = 0)
    {c : ℝ} (h : ∀ x, p x - q x = c) : p = q := by
  have he : (∫ x, p x - q x ∂γ) = ∫ _ : Ω, c ∂γ := integral_congr_ae (Eventually.of_forall h)
  rw [integral_sub hp hq, hp₀, hq₀] at he
  have hc : c = 0 := by simpa using he.symm
  exact funext fun x => sub_eq_zero.mp ((h x).trans hc)

/-- On the overlap of a classical prefix and a classical tail of the same
weak path, both velocities and the gauge-fixed scalar pressures agree at
every time and point. -/
theorem fourierman_same_path_overlap [IsProbabilityMeasure γ] (μ : Measure Ω) [μ.IsOpenPosMeasure]
    (hπ : IsQuotientMap π) {I J : Set ℝ} (hopen : IsOpen (I ∩ J))
    (front : FouriermanClassicalOn π γ ν I u p) (tail : FouriermanClassicalOn π γ ν J v q)
    (hu : ∀ᵐ t ∂volume.restrict (I ∩ J), u t =ᵐ[μ] w t)
    (hv : ∀ᵐ t ∂volume.restrict (I ∩ J), v t =ᵐ[μ] w t) :
    ∀ t ∈ I ∩ J, u t = v t ∧ p t = q t := by
  have hu' := velocity_eq_on_open_overlap_of_same_weak_path μ hopen
    (fun s hs => hπ.continuous_iff.mpr (slice_smooth (f := fun s => u s ∘ π) front.velocitySmooth hs.1).continuous)
    (fun s hs => hπ.continuous_iff.mpr (slice_smooth (f := fun s => v s ∘ π) tail.velocitySmooth hs.2).continuous)
    (fun x => by obtain ⟨z,rfl⟩ := hπ.surjective x; exact (time_cont (f := fun s => u s ∘ π) front.velocitySmooth z).mono inter_subset_left)
    (fun x => by obtain ⟨z,rfl⟩ := hπ.surjective x; exact (time_cont (f := fun s => v s ∘ π) tail.velocitySmooth z).mono inter_subset_right)
    hu hv
  have hnorm := pointNormalizedPressure_eq_on_velocity_overlap hopen (u := fun s => u s ∘ π)
    (v := fun s => v s ∘ π) (p := fun s => p s ∘ π) (q := fun s => q s ∘ π)
    fouriermanAdvection fouriermanLaplacian ν (fun s hs => congrArg (· ∘ π) (hu' s hs))
    (fun s hs => (slice_smooth (f := fun s => p s ∘ π) front.pressureSmooth hs.1).differentiable (by simp))
    (fun s hs => (slice_smooth (f := fun s => q s ∘ π) tail.pressureSmooth hs.2).differentiable (by simp))
    (fun s hs => front.momentum s hs.1) (fun s hs => tail.momentum s hs.2) 0
  intro t ht
  refine ⟨hu' t ht, normalized_eq (front.pressureIntegrable t ht.1) (tail.pressureIntegrable t ht.2)
    (front.pressureMean t ht.1) (tail.pressureMean t ht.2) (c := p t (π 0) - q t (π 0)) ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hπ.surjective y
  have hx := congrFun (hnorm t ht) x
  simp only [Function.comp_apply] at hx
  linarith

private theorem smooth_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I J : Set ℝ} {f g : ℝ → X → F} {t : ℝ} (ht : t ∈ I)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (cylinder I))
    (hset : I =ᶠ[𝓝 t] J) (he : g =ᶠ[𝓝 t] f) (x : X) :
    ContDiffWithinAt ℝ ∞ (fun z : ℝ × X => g z.1 z.2) (cylinder J) (t,x) := by
  have hfst : Tendsto (Prod.fst : ℝ × X → ℝ) (𝓝 (t,x)) (𝓝 t) := continuous_fst.continuousAt
  have hs : cylinder (d := d) I =ᶠ[𝓝 (t,x)] cylinder J := hfst.eventually hset
  have hfg : (fun z : ℝ × X => g z.1 z.2) =ᶠ[𝓝 (t,x)] fun z => f z.1 z.2 :=
    (hfst.eventually he).mono fun z hz => congrFun hz z.2
  exact ((hf (x := (t,x)) ht).congr_set hs).congr_of_eventuallyEq
    (hfg.filter_mono nhdsWithin_le_nhds) hfg.self_of_nhds

private def splice {F : Type*} (η : ℝ) (f g : ℝ → F) (s : ℝ) := if s < η then f s else g s

private theorem splice_left {F : Type*} {η t : ℝ} (f g : ℝ → F) (h : t < η) :
    splice η f g =ᶠ[𝓝 t] f := by
  filter_upwards [Iio_mem_nhds h] with r hr
  exact if_pos hr

private theorem splice_right {F : Type*} {δ η cap : ℝ} (hηcap : η < cap) {f g : ℝ → F}
    (h : ∀ s ∈ Ioo δ cap, f s = g s) {t : ℝ} (ht : δ < t) :
    splice η f g =ᶠ[𝓝 t] g := by
  filter_upwards [Ioi_mem_nhds ht] with r hr
  by_cases hlt : r < η
  · exact (if_pos hlt).trans (h r ⟨hr, hlt.trans hηcap⟩)
  · exact if_neg hlt

omit [TopologicalSpace Ω] in
private theorem classical_of_local {K : Set ℝ} {U : ℝ → Ω → X} {P : ℝ → Ω → ℝ}
    (hloc : ∀ t ∈ K, ∃ (I : Set ℝ) (f : ℝ → Ω → X) (g : ℝ → Ω → ℝ),
      FouriermanClassicalOn π γ ν I f g ∧ t ∈ I ∧ I =ᶠ[𝓝 t] K ∧ U =ᶠ[𝓝 t] f ∧ P =ᶠ[𝓝 t] g) :
    FouriermanClassicalOn π γ ν K U P := by
  constructor
  · intro z hz
    obtain ⟨I, f, g, h, hi, hs, hu, _⟩ := hloc z.1 hz
    exact smooth_germ hi (f := fun s => f s ∘ π) h.velocitySmooth hs (hu.mono fun _ h => congrArg (· ∘ π) h) z.2
  · intro z hz
    obtain ⟨I, f, g, h, hi, hs, _, hp⟩ := hloc z.1 hz
    exact smooth_germ hi (f := fun s => g s ∘ π) h.pressureSmooth hs (hp.mono fun _ h => congrArg (· ∘ π) h) z.2
  · intro t ht
    obtain ⟨I, f, g, h, hi, _, hu, _⟩ := hloc t ht
    rw [hu.self_of_nhds]; exact h.solenoidal t hi
  · intro t ht x
    obtain ⟨I, f, g, h, hi, _, hu, hp⟩ := hloc t ht
    have hu' : (fun r => U r (π x)) =ᶠ[𝓝 t] fun r => f r (π x) := hu.mono fun _ he => congrFun he (π x)
    rw [hu'.deriv_eq, hu.self_of_nhds, hp.self_of_nhds]
    exact h.momentum t hi x
  · intro t ht
    obtain ⟨I, f, g, h, hi, _, _, hp⟩ := hloc t ht
    rw [hp.self_of_nhds]; exact h.pressureIntegrable t hi
  · intro t ht
    obtain ⟨I, f, g, h, hi, _, _, hp⟩ := hloc t ht
    rw [hp.self_of_nhds]; exact h.pressureMean t hi

/-- A regular prefix beyond a strict QFB restart and a smooth tail of the
same weak path give one normalized global physical solution, including
the original initial time. -/
theorem fourierman_matched_tail_global [IsProbabilityMeasure γ] (μ : Measure Ω) [μ.IsOpenPosMeasure]
    (hπ : IsQuotientMap π) {δ cap : ℝ} (hδ : 0 ≤ δ) (hδcap : δ < cap)
    (front : FouriermanClassicalOn π γ ν (Ico 0 cap) u p)
    (tail : FouriermanClassicalOn π γ ν (Ioi δ) v q)
    (hu : ∀ᵐ t ∂volume.restrict (Ioo δ cap), u t =ᵐ[μ] w t)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo δ cap), v t =ᵐ[μ] w t) :
    ∃ U P, FouriermanClassicalOn π γ ν (Ici 0) U P ∧
      (∀ t ∈ Ico 0 cap, U t = u t ∧ P t = p t) ∧ (∀ t ∈ Ioi δ, U t = v t ∧ P t = q t) := by
  have hI : Ico 0 cap ∩ Ioi δ = Ioo δ cap := Set.ext fun r =>
    ⟨fun hr => ⟨hr.2,hr.1.2⟩, fun hr => ⟨⟨hδ.trans hr.1.le,hr.2⟩,hr.1⟩⟩
  have matchEq := fourierman_same_path_overlap μ hπ (I := Ico 0 cap) (J := Ioi δ) (hI ▸ isOpen_Ioo)
    front tail (hI ▸ hu) (hI ▸ hv)
  rw [hI] at matchEq
  obtain ⟨η, hδη, hηcap⟩ := exists_between hδcap
  let U := splice η u v
  let P := splice η p q
  have right (t : ℝ) (ht : δ < t) : U =ᶠ[𝓝 t] v ∧ P =ᶠ[𝓝 t] q :=
    ⟨splice_right hηcap (fun s hs => (matchEq s hs).1) ht, splice_right hηcap (fun s hs => (matchEq s hs).2) ht⟩
  refine ⟨U, P, classical_of_local ?_, ?_, fun t ht => ⟨(right t ht).1.self_of_nhds, (right t ht).2.self_of_nhds⟩⟩
  · intro t ht
    by_cases h : t < η
    · refine ⟨Ico 0 cap, u, p, front, ⟨ht,h.trans hηcap⟩, ?_, splice_left u v h, splice_left p q h⟩
      filter_upwards [Iio_mem_nhds (h.trans hηcap)] with r hr
      exact propext ⟨And.left,fun h => ⟨h,hr⟩⟩
    · have h' := hδη.trans_le (le_of_not_gt h)
      refine ⟨Ioi δ, v, q, tail, h', ?_, (right t h').1, (right t h').2⟩
      filter_upwards [Ioi_mem_nhds h'] with r hr
      exact propext ⟨fun _ => hδ.trans (le_of_lt hr), fun _ => hr⟩
  · intro t ht
    by_cases h : t < η
    · exact ⟨(splice_left u v h).self_of_nhds,(splice_left p q h).self_of_nhds⟩
    · have h' := hδη.trans_le (le_of_not_gt h)
      have hm := matchEq t ⟨h',ht.2⟩
      exact ⟨(right t h').1.self_of_nhds.trans hm.1.symm, (right t h').2.self_of_nhds.trans hm.2.symm⟩

/-- The velocity and normalized pressure supplied by QFB at each strict
restart represent this specified weak velocity at every later time. -/
def FouriermanSamePathTails (π : X → Ω) (μ γ : Measure Ω) (ν τ : ℝ) (w : ℝ → Ω → X) : Prop :=
  ∀ δ : ℝ, τ < δ → ∃ v q, FouriermanClassicalOn π γ ν (Ioi δ) v q ∧ ∀ t ∈ Ioi δ, v t =ᵐ[μ] w t

/-- A prefix reaching beyond the QFB cutoff glues to a tail of the specified
path. Almost-everywhere weak comparison on the prefix suffices. -/
theorem fourierman_global_of_same_path_tails [IsProbabilityMeasure γ] (μ : Measure Ω) [μ.IsOpenPosMeasure]
    (hπ : IsQuotientMap π) {τ cap : ℝ} (hcap : 0 < cap) (hτ : τ < cap)
    (front : FouriermanClassicalOn π γ ν (Ico 0 cap) u p)
    (tails : FouriermanSamePathTails π μ γ ν τ w)
    (hcompare : ∀ᵐ t ∂volume.restrict (Ico 0 cap), u t =ᵐ[μ] w t) :
    ∃ U P, FouriermanClassicalOn π γ ν (Ici 0) U P ∧
      (∀ t ∈ Ico 0 cap, U t = u t ∧ P t = p t) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), U t =ᵐ[μ] w t) := by
  obtain ⟨δ, hδ, hδcap⟩ := exists_between (max_lt hcap hτ)
  have hδ₀ := (le_max_left 0 τ).trans_lt hδ
  obtain ⟨v,q,tail,hv⟩ := tails δ ((le_max_right 0 τ).trans_lt hδ)
  have hsub : Ioo δ cap ⊆ Ico 0 cap := fun r hr => ⟨(hδ₀.trans hr.1).le,hr.2⟩
  have hc := (ae_restrict_iff' measurableSet_Ico).1 hcompare
  obtain ⟨U,P,global,hu,htail⟩ := fourierman_matched_tail_global μ hπ hδ₀.le hδcap front tail
    ((ae_restrict_iff' measurableSet_Ioo).2 (hc.mono fun _ hr ht => hr (hsub ht)))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hv t ht.1)
  refine ⟨U, P, global, hu, (ae_restrict_iff' measurableSet_Ici).2 ?_⟩
  filter_upwards [hc] with t h ht
  by_cases hlt : t < cap
  · rw [(hu t ⟨ht,hlt⟩).1]; exact h ⟨ht,hlt⟩
  · have hδt := hδcap.trans_le (le_of_not_gt hlt)
    rw [(htail t hδt).1]; exact hv t hδt

/-- Whole-space scalar pressure is fixed by its value at the spatial origin. -/
abbrev FouriermanWholeClassical (ν : ℝ) (I : Set ℝ) (u : ℝ → X → X) (p : ℝ → X → ℝ) :=
  FouriermanClassicalOn id (Measure.dirac (0 : X)) ν I u p

theorem fourierman_whole_global_of_same_path_tails {τ cap : ℝ} (hcap : 0 < cap) (hτ : τ < cap)
    (u w : ℝ → X → X) (p : ℝ → X → ℝ)
    (front : FouriermanWholeClassical ν (Ico 0 cap) u p)
    (tails : FouriermanSamePathTails id volume (Measure.dirac (0 : X)) ν τ w)
    (hcompare : ∀ᵐ t ∂volume.restrict (Ico 0 cap), u t =ᵐ[volume] w t) :
    ∃ U P, FouriermanWholeClassical ν (Ici 0) U P ∧
      (∀ t ∈ Ico 0 cap, U t = u t ∧ P t = p t) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), U t =ᵐ[volume] w t) :=
  fourierman_global_of_same_path_tails volume IsQuotientMap.id hcap hτ front tails hcompare

/-- The Euclidean coordinate cover of the unit flat torus. -/
def fouriermanTorusCover (x : X) : T := fun i => (x i : UnitAddCircle)

private theorem torusCover_quotient : IsQuotientMap (fouriermanTorusCover (d := d)) := by
  have h (i : Fin d) : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) := QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap h).isQuotientMap.comp (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isQuotientMap

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Periodic pressure has zero normalized Haar mean. -/
abbrev FouriermanTorusClassical (ν : ℝ) (I : Set ℝ) (u : ℝ → T → X) (p : ℝ → T → ℝ) :=
  FouriermanClassicalOn fouriermanTorusCover volume ν I u p

theorem fourierman_torus_global_of_same_path_tails {τ cap : ℝ} (hcap : 0 < cap) (hτ : τ < cap)
    (u w : ℝ → T → X) (p : ℝ → T → ℝ)
    (front : FouriermanTorusClassical ν (Ico 0 cap) u p)
    (tails : FouriermanSamePathTails fouriermanTorusCover volume volume ν τ w)
    (hcompare : ∀ᵐ t ∂volume.restrict (Ico 0 cap), u t =ᵐ[volume] w t) :
    ∃ U P, FouriermanTorusClassical ν (Ici 0) U P ∧
      (∀ t ∈ Ico 0 cap, U t = u t ∧ P t = p t) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), U t =ᵐ[volume] w t) :=
  fourierman_global_of_same_path_tails volume torusCover_quotient hcap hτ front tails hcompare

omit [TopologicalSpace Ω] in
/-- If every shorter regular prefix extends to an admissible global weak path,
strict QFB restart uniqueness selects one such path agreeing throughout the
entire original front. Initial data and restart traces are physical L² classes. -/
theorem fourierman_select_weak_path (μ : Measure Ω)
    (LH : Lp X 2 μ → (ℝ → Lp X 2 μ) → Prop) (datum : Lp X 2 μ)
    (u : ℝ → Ω → X) {τ cap : ℝ} (hcap : 0 < cap) (hτ : τ < cap)
    (extendPrefix : ∀ η ∈ Ioo 0 cap, ∃ w, LH datum w ∧ ∀ t ∈ Ico 0 η, ⇑(w t) =ᵐ[μ] u t)
    (restart : ∀ w, LH datum w → ∀ δ, τ < δ →
      LH (w δ) (fun s => w (δ+s)) ∧ ∀ z, LH (w δ) z → ∀ s ≥ 0, z s = w (δ+s)) :
    ∃ w, LH datum w ∧ ∀ t ∈ Ico 0 cap, ⇑(w t) =ᵐ[μ] u t := by
  obtain ⟨δ, hδ, hδT⟩ := exists_between (max_lt hcap hτ)
  have hτδ := (le_max_right 0 τ).trans_lt hδ
  have hδ₀ := (le_max_left 0 τ).trans_lt hδ
  obtain ⟨η, hδη, hηT⟩ := exists_between hδT
  obtain ⟨w, hw, hwu⟩ := extendPrefix η ⟨hδ₀.trans hδη, hηT⟩
  refine ⟨w, hw, fun t ht => ?_⟩
  by_cases hearly : t < η
  · exact hwu t ⟨ht.1,hearly⟩
  · obtain ⟨e, hte, heT⟩ := exists_between ht.2
    have hδt := hδη.trans_le (le_of_not_gt hearly)
    obtain ⟨z, hz, hzu⟩ := extendPrefix e ⟨hδ₀.trans (hδt.trans hte), heT⟩
    have htrace : w δ = z δ := Lp.ext ((hwu δ ⟨hδ₀.le,hδη⟩).trans (hzu δ ⟨hδ₀.le,hδt.trans hte⟩).symm)
    have hshift := (restart z hz δ hτδ).1
    rw [← htrace] at hshift
    have he := (restart w hw δ hτδ).2 _ hshift (t-δ) (sub_nonneg.mpr hδt.le)
    simp only [add_sub_cancel] at he
    rw [← he]; exact hzu t ⟨ht.1,hte⟩

/-- An every-path QFB statement and admissible extensions of compact
prefixes produce a single global classical pair, with agreement with the
selected Leray–Hopf path in spatial L² at every nonnegative time. -/
theorem fourierman_global_of_extendible_prefixes [IsProbabilityMeasure γ] (μ : Measure Ω) [μ.IsOpenPosMeasure]
    (hπ : IsQuotientMap π) {τ cap : ℝ} (hcap : 0 < cap) (hτ : τ < cap)
    (front : FouriermanClassicalOn π γ ν (Ico 0 cap) u p)
    (LH : Lp X 2 μ → (ℝ → Lp X 2 μ) → Prop) (datum : Lp X 2 μ)
    (extendPrefix : ∀ η ∈ Ioo 0 cap, ∃ w, LH datum w ∧ ∀ t ∈ Ico 0 η, ⇑(w t) =ᵐ[μ] u t)
    (tails : ∀ w, LH datum w → FouriermanSamePathTails π μ γ ν τ (fun s => ⇑(w s)))
    (restart : ∀ w, LH datum w → ∀ δ, τ < δ →
      LH (w δ) (fun s => w (δ+s)) ∧ ∀ z, LH (w δ) z → ∀ s ≥ 0, z s = w (δ+s)) :
    ∃ w U P, LH datum w ∧ FouriermanClassicalOn π γ ν (Ici 0) U P ∧
      (∀ t ∈ Ico 0 cap, U t = u t ∧ P t = p t) ∧ (∀ t ≥ 0, U t =ᵐ[μ] ⇑(w t)) := by
  obtain ⟨w, hw, hwu⟩ := fourierman_select_weak_path μ LH datum u hcap hτ extendPrefix restart
  obtain ⟨δ,hδ,hδT⟩ := exists_between (max_lt hcap hτ)
  have hδ₀ := (le_max_left 0 τ).trans_lt hδ
  obtain ⟨v,q,tail,hv⟩ := tails w hw δ ((le_max_right 0 τ).trans_lt hδ)
  obtain ⟨U,P,global,hu,htail⟩ := fourierman_matched_tail_global μ hπ hδ₀.le hδT front tail
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hwu t ⟨(hδ₀.trans ht.1).le, ht.2⟩).symm)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hv t ht.1)
  refine ⟨w,U,P,hw,global,hu,fun t ht => ?_⟩
  by_cases hlt : t < cap
  · rw [(hu t ⟨ht,hlt⟩).1]; exact (hwu t ⟨ht,hlt⟩).symm
  · have hδt := hδT.trans_le (le_of_not_gt hlt)
    rw [(htail t hδt).1]; exact hv t hδt

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_same_path_overlap
#print axioms Mejor.Fourierman.fourierman_matched_tail_global
#print axioms Mejor.Fourierman.fourierman_whole_global_of_same_path_tails
#print axioms Mejor.Fourierman.fourierman_torus_global_of_same_path_tails
#print axioms Mejor.Fourierman.fourierman_select_weak_path
#print axioms Mejor.Fourierman.fourierman_global_of_extendible_prefixes
