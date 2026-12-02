import Spine.Bridges.DU03
import MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness
import MethbokeAddon.WeakFouriermanB.FiniteCapOverlap

namespace AttackOnStokes.Bridges.M3_2

open Set Filter MeasureTheory SingularClosure QuasiFeffermanB
open MethbokeAddon.WeakFouriermanB
open scoped Topology ContDiff

noncomputable section
abbrev PhysicalPair := ℝ → Field × (Vec → ℝ)
abbrev velocityOf (u : PhysicalPair) : Velocity := fun t => (u t).1
abbrev pressureOf (u : PhysicalPair) : Pressure := fun t => (u t).2

def physicalFront (ν : ℝ) (a : Field) (s : ℝ) (x : PhysicalPair) : Prop :=
  InitialClassicalFront ν s a (velocityOf x) (pressureOf x)

private theorem smoothOfFronts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × Vec → E)
    (hf : ∀ s, 0 < s → ContDiffOn ℝ ∞ f (initialFrontSpacetime s)) :
    ContDiffOn ℝ ∞ f forwardSpacetime := by
  intro z hz
  let s := z.1 + 1
  have hz0 : 0 ≤ z.1 := hz
  have hzs : z.1 < s := by dsimp [s]; linarith
  have localSlab : initialFrontSpacetime s ∈ 𝓝[forwardSpacetime] z := by
    have openSlab := (continuous_fst.tendsto z).eventually (Iio_mem_nhds hzs)
    filter_upwards [self_mem_nhdsWithin, openSlab.filter_mono nhdsWithin_le_nhds] with x hx hxs
    exact ⟨hx,hxs⟩
  exact (hf s (hz0.trans_lt hzs) z ⟨hz0,hzs⟩).mono_of_mem_nhdsWithin localSlab

private theorem globalOfFronts (ν : ℝ) (a : Field) (u : Velocity) (p : Pressure)
    (H : ∀ s, 0 < s → InitialClassicalFront ν s a u p) :
    GlobalSmoothNSE ν a u p := by
  have front (t : ℝ) (ht : 0 ≤ t) := H (t+1) (by linarith)
  have mem (t : ℝ) (ht : 0 ≤ t) : t ∈ Ico 0 (t+1) := ⟨ht,by linarith⟩
  exact {
    velocity_smooth := smoothOfFronts _ (fun s hs => (H s hs).velocity_smooth)
    pressure_smooth := smoothOfFronts _ (fun s hs => (H s hs).pressure_smooth)
    velocity_periodic := fun t ht => (front t ht).velocity_periodic t (mem t ht)
    pressure_periodic := fun t ht => (front t ht).pressure_periodic t (mem t ht)
    divergence_free := fun t ht => (front t ht).divergence_free t (mem t ht)
    equation := fun t ht => (front t ht).equation t (mem t ht)
    initial := (H 1 one_pos).initial
    velocity_mean_zero := fun t ht => (front t ht).velocity_mean_zero t (mem t ht)
    pressure_mean_zero := fun t ht => (front t ht).pressure_mean_zero t (mem t ht) }

/-- A certified cutoff-crossing front and a tail on its very same Leray–Hopf path. -/
def pathMatch (ν : ℝ) (a : Field) (x y : PhysicalPair) (δ T : ℝ) : Prop :=
  0 ≤ δ ∧ δ < T ∧ cutoff (criticalL2Representative a) ν < δ ∧ physicalFront ν a T x ∧
  ClassicalTail ν δ (velocityOf y) (pressureOf y) ∧
  ∃ (w : Velocity) (G : WeakGradientTrajectory),
    CriticalLerayHopf ν (criticalL2Representative a) w G ∧
    ∀ r, δ ≤ r → w r =ᵐ[volume.restrict unitCube] velocityOf y r

private noncomputable def seam (ν : ℝ) (x y : PhysicalPair) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, ∃ δ T, pathMatch ν ((x 0).1) x y δ T ∧ t = (δ + T) / 2
  then h.choose else 0

def periodicContext (ν : ℝ) : Context Field PhysicalPair where
  hit s a x := physicalFront ν a s x ∧ prefixOn 0 s x = x
  restrict := prefixOn 0
  globalSolution a U := GlobalSmoothNSE ν a (velocityOf U) (pressureOf U)
  matchedPeriodicTail a x y := ∃ δ T, pathMatch ν a x y δ T
  glued x y := finiteCapSplice (seam ν x y) x y

/-- Both routes for a fixed datum on the unit three-torus. The cofinal case
uses classical uniqueness for both velocity and normalized pressure. -/
theorem periodicConclusion (ν : ℝ) (hν : 0 < ν) : conclusion (periodicContext ν) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a s t u v hs hst hu hv
    have H := initial_classical_front_unique ν s t a (velocityOf u) (velocityOf v)
      (pressureOf u) (pressureOf v) hν hs (hs.trans_le hst) hu.1 hv.1
    change prefixOn 0 s v = u
    rw [← hu.2]
    funext r
    by_cases hr : r ∈ Ico 0 s
    · obtain ⟨hv,hp⟩ := H r (by simpa only [min_eq_left hst] using hr)
      exact (if_pos hr).trans ((Prod.ext hv.symm hp.symm).trans (if_pos hr).symm)
    · exact (if_neg hr).trans (if_neg hr).symm
  · intro a T u hT hcof hits
    have fronts (n : ℕ) := (hits n).1
    obtain ⟨U, hU, _⟩ := cofinalGluing (0 : Field × (Vec → ℝ)) (physicalFront ν a)
      (fun s t x _ hst hx => initial_front_restrict ν t s a _ _ hx hst)
      (fun s x y hs hx hxy => initial_front_congr ν s a _ _ _ _ hx hs
        (fun r hr => congrArg Prod.fst (hxy hr).symm) (fun r hr => congrArg Prod.snd (hxy hr).symm))
      T u hcof fronts (fun i j r hr =>
        let h := initial_classical_front_unique ν (T i) (T j) a _ _ _ _ hν (hT i) (hT j)
          (fronts i) (fronts j) r hr
        Prod.ext h.1 h.2)
    refine ⟨U, globalOfFronts ν a _ _ hU.1, ?_⟩
    intro n
    change prefixOn 0 (T n) U = u n
    rw [← (hits n).2]
    funext r
    by_cases hr : r ∈ Ico 0 (T n)
    · exact (if_pos hr).trans ((hU.2.2 n hr).trans (if_pos hr).symm)
    · exact (if_neg hr).trans (if_neg hr).symm
  · intro a x y hm
    obtain ⟨δ,T,h⟩ := hm
    have ha : (x 0).1 = a := h.2.2.2.1.initial
    have existsSeam : ∃ t : ℝ, ∃ d b, pathMatch ν ((x 0).1) x y d b ∧ t = (d+b)/2 :=
      ⟨_,δ,T,ha.symm ▸ h,rfl⟩
    have choice : ∃ d b, pathMatch ν a x y d b ∧ seam ν x y = (d+b)/2 := by
      unfold seam
      rw [dif_pos existsSeam]
      simpa only [ha] using existsSeam.choose_spec
    obtain ⟨d,b,hd,hmiddle⟩ := choice
    obtain ⟨hd0,hdb,_,front,tail,w,G,hw,hy⟩ := hd
    have bound := initial_front_leray_hopf_identification ν b a _ _ w G front hν (hd0.trans_lt hdb) hw
    obtain ⟨hu,hp⟩ := finite_cap_tail_overlap_of_same_path_ae ν b d a (velocityOf x) (velocityOf y)
      w (pressureOf x) (pressureOf y) front tail hd0
      (fun r hr => bound r ⟨hd0.trans_lt hr.1,hr.2⟩) (fun r hr => hy r hr.1.le)
    have H := finite_cap_splice_global_smooth ν b d (seam ν x y) a (velocityOf x) (velocityOf y)
      (pressureOf x) (pressureOf y) front tail (by rw [hmiddle]; linarith)
      (by rw [hmiddle]; linarith) (by rw [hmiddle]; linarith) hu hp
    have proj {B : Type} (p : Field × (Vec → ℝ) → B) :
        (fun r => p (finiteCapSplice (seam ν x y) x y r)) =
        finiteCapSplice (seam ν x y) (fun r => p (x r)) (fun r => p (y r)) := by
      funext r
      simp only [finiteCapSplice]
      split <;> rfl
    change GlobalSmoothNSE ν a (fun r => (finiteCapSplice _ x y r).1)
      (fun r => (finiteCapSplice _ x y r).2)
    rw [proj Prod.fst, proj Prod.snd]
    exact H
end
end AttackOnStokes.Bridges.M3_2

namespace AttackOnStokes.Bridges.DU03

/-- Global branch assembly for actual periodic velocity/pressure fronts. -/
theorem periodicConclusion (ν : ℝ) (hν : 0 < ν) : conclusion (ofHorizons (M3_2.periodicContext ν)) :=
  ofCompatibleHorizons _ (M3_2.periodicConclusion ν hν)

end AttackOnStokes.Bridges.DU03
