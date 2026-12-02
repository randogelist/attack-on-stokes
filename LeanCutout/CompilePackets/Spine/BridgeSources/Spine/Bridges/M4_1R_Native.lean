import Spine.Bridges.StokesDuhamel
import Spine.Bridges.EuclideanNearZero
import Spine.Bridges.StokesSharp
import Spine.Bridges.StokesInhomogeneous
import Spine.Bridges.M4_1R

namespace AttackOnStokes.Bridges.EuclideanGraph
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {d : ℕ}

abbrev M (d : ℕ) := euclidean d
abbrev H (d : ℕ) : Type := ↥(solenoidal (M d))
abbrev F (d : ℕ) (T : ℝ) : Type := StokesGraph.TimeField (H d) T
abbrev X (d : ℕ) (T : ℝ) : Type := ↥(StokesGraph.trajectories (StokesSpectrum.J (M d)) T)

private abbrev S (d : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) := StokesSpectrum.graphEquiv (M d) true hT hν

def evaluation (d : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (t : ℝ) (ht : t ∈ Icc 0 T) : H d × F d T →L[ℝ] H d :=
  (StokesEvaluation.eval (scale (M d)) hT t ht).comp (S d hT hν).symm.toContinuousLinearMap

private def evolution {T : ℝ} (ν t : ℝ) (af : H d × F d T) :=
  StokesHeat.heat (M d) true (ν*t) (StokesSpectrum.J (M d) af.1) +
    ∫ r in 0..t, StokesHeat.heat (M d) true (ν*(t-r)) (af.2 r)

private theorem eval_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (R : SpectralTrace.Scale V) {T : ℝ} (hT : 0 < T) (x : StokesGraph.trajectories R.embed T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    StokesEvaluation.eval R hT t ht x = StokesEvaluation.trace R hT x t := rfl

private theorem initial {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : X d T) : (S d hT hν x).1 = x.1.1 :=
  congrArg (fun z : H d × F d T => z.1) (StokesSpectrum.graphEquiv_apply (M d) true hT hν x)

private theorem substitute {A F Y : Type*} (af : A × F) (a : A) (ha : af.1=a) (q : A → F → Y) {y : Y}
    (hy : y = q a af.2) : y=q af.1 af.2 := hy.trans (congrArg (fun z => q z af.2) ha.symm)

private theorem all_paths {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : X d T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    StokesSpectrum.J (M d) (StokesEvaluation.eval (scale (M d)) hT t ht x) = evolution (d:=d) ν t (S d hT hν x) := by
  refine (congrArg (StokesSpectrum.J (M d)) (eval_eq (scale (M d)) hT x t ht)).trans ?_
  exact substitute (S d hT hν x) x.1.1 (initial hT hν x) (fun a f => evolution (d:=d) ν t (a,f))
    (StokesDuhamel.native (M d) true hT hν x ht)

private theorem pullback {U W Z : Type*} (e : U → W) (inv : W → U)
    (left : ∀ a, e (inv a) = a) (read : U → Z) (q : W → Z)
    (hm : ∀ x, read x = q (e x)) (a : W) : read (inv a) = q a :=
  (hm (inv a)).trans (congrArg q (left a))

theorem duhamel {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (t : ℝ) (ht : t ∈ Icc 0 T) (a : H d) (f : F d T) :
    StokesSpectrum.J (M d) (evaluation d hT hν t ht (a,f)) = StokesHeat.heat (M d) true (ν*t) (StokesSpectrum.J (M d) a) +
      ∫ r in 0..t, StokesHeat.heat (M d) true (ν*(t-r)) (f r) :=
  pullback (S d hT hν) (S d hT hν).symm (S d hT hν).apply_symm_apply
    (fun x => StokesSpectrum.J (M d) (StokesEvaluation.eval (scale (M d)) hT t ht x)) (evolution (d:=d) ν t)
    (fun x => all_paths hT hν x t ht) (a,f)

private theorem pullback_bound {U A F Y : Type*} (e : U → A × F) (inv : A × F → U)
    (left : ∀ af, e (inv af)=af) (first : U → A) (cal : ∀ x, (e x).1=first x)
    (read : U → Y) (sq : Y → ℝ) (q : A × F → ℝ) (h : ∀ x, sq (read x) ≤ q (first x,(e x).2))
    (af : A × F) : sq (read (inv af)) ≤ q af :=
  ((h (inv af)).trans_eq (congrArg (fun a => q (a,(e (inv af)).2)) (cal (inv af)).symm)).trans_eq (congrArg q (left af))

private theorem bound {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (t : ℝ) (ht : t ∈ Icc 0 T) (a : H d) (f : F d T) :
    ‖evaluation d hT hν t ht (a,f)‖^2 ≤ (1+ν*t)*(‖a‖^2+‖f‖^2/ν) := by
  let R := scale (M d)
  let x := (S d hT hν).symm (a,f)
  have he := congrArg (fun y : H d => ‖y‖^2) (eval_eq R hT x t ht)
  refine he.le.trans ?_
  exact pullback_bound (S d hT hν) (S d hT hν).symm (S d hT hν).apply_symm_apply
    (fun z => z.1.1) (initial hT hν) (fun z => StokesEvaluation.trace R hT z t) (fun y => ‖y‖^2)
    (fun af => (1+ν*t)*(‖af.1‖^2+‖af.2‖^2/ν)) (fun z => StokesInhomogeneous.native_bound (M d) hν hT z t ht) (a,f)

/-- The frequency annuli yield the exact squared operator norm of the
evaluation map in the weighted Hilbert product, for every dimension d≥2. -/
theorem evaluation_norm {T ν : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hν : 0 < ν) (t : ℝ) (ht : t ∈ Icc 0 T) :
    StokesSharp.weightedSq (V:=H d) (F:=F d T) ν (evaluation d hT hν t ht) = 1+ν*t := by
  let c := 1+ν*t
  have hc : 0 ≤ c := by dsimp [c]; have := ht.1; positivity
  apply StokesSharp.norm_sq (V:=H d) ht hν (evaluation d hT hν t ht) (StokesSpectrum.J (M d)) EuclideanNearZero.embed_contraction
    (bound hT hν t ht) (c^2*(4*Real.pi^2))
  intro ε hε
  let i : Fin d := ⟨0,by omega⟩; let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro he; have hh := congrArg Fin.val he; change (0:ℕ)=1 at hh; omega
  obtain ⟨a,ha,hs⟩ := EuclideanPacket.exists_unit i j ε hij hε
  refine ⟨a,ha,?_⟩
  let f := StokesPulse.forcing T t (ν • StokesSpectrum.J (M d) a)
  have near (s : ℝ) (hr : s ∈ Icc 0 (ν*t)) : ‖StokesHeat.heat (M d) true s (StokesSpectrum.J (M d) a)-a‖ ≤ c*(4*Real.pi^2*ε^2) := by
    apply (EuclideanNearZero.heat_close hε hr.1 a ha hs).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [c]; linarith [hr.2]
  have h := StokesPulse.approximate ht hν.le (StokesSpectrum.J (M d)) (StokesHeat.heat (M d) true) a
    (evaluation d hT hν t ht (a,f)) (StokesDuhamel.strongly_continuous (M d) true _) near (duhamel hT hν t ht a f)
  exact h.trans_eq (by dsimp only [c]; ring)

def context (d : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) : M4_1R.Context (H d) (F d T) (X d T) where
  nu := ν
  coords := S d hT hν
  solve a f := (S d hT hν).symm (a,f)
  graphSq x := ‖(S d hT hν x).1‖^2+‖(S d hT hν x).2‖^2 /ν
  dataSq a := ‖a‖^2
  forceSq f := ‖f‖^2
  band n a f := (S d hT hν).symm (StokesSpectrum.P (M d) n a,(StokesSpectrum.P (M d) n).compLp f)
  evalNormSq t := if ht : t ∈ Icc 0 T then StokesSharp.weightedSq (V:=H d) (F:=F d T) ν (evaluation d hT hν t ht) else 0
  horizon := T

theorem native_conclusion {T ν : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hν : 0 < ν) :
    M4_1R.conclusion (context d hT hν) := by
  refine ⟨StokesSpectrum.graph_band_tendsto (M d) true hT hν,⟨fun a f => (S d hT hν).apply_symm_apply (a,f),
    fun x => (S d hT hν).symm_apply_apply x⟩,?_⟩
  intro t ht; change t ∈ Icc 0 T at ht
  change (if h : t ∈ Icc 0 T then _ else _) = 1+ν*t
  rw [dif_pos ht]; exact evaluation_norm hd hT hν t ht


theorem graph_identity {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H d) (f : F d T) :
    (context d hT hν).graphSq ((context d hT hν).solve a f) = ‖a‖^2+‖f‖^2/ν := by
  change ‖(S d hT hν ((S d hT hν).symm (a,f))).1‖^2+‖(S d hT hν ((S d hT hν).symm (a,f))).2‖^2/ν = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem uniform_bands {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H d) (f : F d T) (ε : ℝ) (hε : 0 < ε) :
    let ctx := context d hT hν
    let read x := StokesEvaluation.trace (scale (M d)) hT x
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ‖read (ctx.band n a f) t-read (ctx.solve a f) t‖ < ε :=
  StokesDuhamel.uniform_trace (scale (M d)) hT (StokesSpectrum.graph_band_tendsto (M d) true hT hν a f) ε hε

#print axioms graph_identity
#print axioms uniform_bands
#print axioms evaluation_norm
#print axioms native_conclusion
#print axioms duhamel
end
end AttackOnStokes.Bridges.EuclideanGraph
