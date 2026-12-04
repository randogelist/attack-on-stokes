import Spine.Bridges.O4PeriodicAtlas
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # O4: actual half-line smooth spectral reference density

The data and force coordinates are those of O4PeriodicGraph, on the
physical nonzero periodic lattice in dimension q+2. No replacement lp
model or abstract density premise is needed for the spectral core.

The core consists of finitely band-limited data and L² half-line force
classes with smooth, compactly time-supported, finitely band-limited
representatives. The Stokes inverse supplies the associated references.
The final identification with the prescribed physical Frechet core
requires the physical synthesis and trace calibration separately.

Source candidate; not a native compiler receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicReference

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine
open scoped ENNReal Interval Topology ContDiff InnerProductSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (q : ℕ)

abbrev Force := StrongMeasureman.GlobalForcing.HalfLine (V q)
abbrev band (n : ℕ) := P (model q) n

/-- Each physical spectral band is actually finite, not merely a bounded
set in an abstract coefficient space. -/
theorem finite_band (n : ℕ) :
    {k : Lattice (q+2) | (model q).m k ≤ n}.Finite := by
  let R : ℤ := (n : ℤ)+1
  let box := Fintype.piFinset (fun _ : Fin (q+2) => Finset.Icc (-R) R)
  refine Set.Finite.of_injOn (f := Subtype.val)
    (t := (box : Set (Fin (q+2) → ℤ))) ?_ Subtype.val_injective.injOn box.finite_toSet
  intro k hk
  apply Fintype.mem_piFinset.mpr
  intro i
  have he : latticeEigen k ≤ (n : ℝ) := by
    change (0 : ℝ)+latticeEigen k ≤ (n : ℝ) at hk
    simpa only [zero_add] using hk
  have hsum : (∑ j : Fin (q+2), (k.val j : ℝ)^2) ≤ (n : ℝ) := by
    apply le_trans _ he
    unfold latticeEigen
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      FourierScale.one_le_four_pi_sq
  have hsq : (k.val i : ℝ)^2 ≤ (n : ℝ) :=
    (Finset.single_le_sum (f := fun j : Fin (q+2) => (k.val j : ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum
  have hab : |(k.val i : ℝ)| ≤ (n : ℝ)+1 := by
    nlinarith [sq_abs (k.val i : ℝ), sq_nonneg (|(k.val i : ℝ)|-1)]
  apply Finset.mem_Icc.mpr
  have hpair := abs_le.mp hab
  exact ⟨by dsimp [R]; exact_mod_cast hpair.1,
    by dsimp [R]; exact_mod_cast hpair.2⟩

/-- Cutoffs preserve the original real solenoidal sector automatically.
For the periodic counting measure the support statement is pointwise. -/
theorem band_zero (n : ℕ) (a : V q) (k : Lattice (q+2))
    (hk : ¬ (model q).m k ≤ n) :
    (band q n a).val k = 0 := by
  have h := Measure.ae_count_iff.mp
    (multiplier_ae (model q) (FourierTrace.cut (model q) n) a) k
  simpa [band, P, FourierTrace.cut, hk] using h

def dataCore : Set (V q) :=
  {a | ∃ n : ℕ, band q n a = a}

theorem dataCore_dense : Dense (dataCore q) := by
  intro a
  exact mem_closure_of_tendsto ((scale (model q)).strong a)
    (Filter.Eventually.of_forall fun n => ⟨n,proj_idem (model q) n a⟩)

theorem dataCore_finite {a : V q} (ha : a ∈ dataCore q) (r : ℝ) :
    (Function.support (coefficients (model q) r a)).Finite := by
  obtain ⟨n,hn⟩ := ha
  apply (finite_band q n).subset
  intro k hk
  by_contra hb
  apply hk
  have hz : a.val k = 0 := by
    rw [← hn]
    exact band_zero q n a k hb
  simp [coefficients,hz]

private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0 : ℝ))

def forceCut (n : ℕ) : Force q →L[ℝ] Force q :=
  (band q n).compLpL 2 halfMeasure

/-- Extend the finite-slab spectral truncation proof to the true half-line.
The dominated integrand is integrable on the half-line itself. -/
theorem forceCut_tendsto (f : Force q) :
    Tendsto (fun n => forceCut q n f) atTop (𝓝 f) := by
  let S := spectrum (model q) false
  let e (n : ℕ) (r : ℝ) := ‖S.cut n (f r)-f r‖^2
  have time_norm (g : Force q) : ‖g‖^2 = ∫ r, ‖g r‖^2 ∂halfMeasure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)
  have he (n : ℕ) : ‖forceCut q n f-f‖^2 = ∫ r, e n r ∂halfMeasure := by
    rw [time_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (forceCut q n f) f,
      (S.cut n).coeFn_compLp f] with r h h'
    rw [h]
    change ‖(S.cut n).compLp f r-f r‖^2 = _
    rw [h']
  have hp (n : ℕ) (r : ℝ) : ‖e n r‖ ≤ 4*‖f r‖^2 := by
    dsimp only [e]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖f r‖+‖f r‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le (S.cut n (f r)) (f r)).trans
            (add_le_add (S.contraction n (f r)) le_rfl)) _
      _ = _ := by ring
  have H := tendsto_integral_of_dominated_convergence (μ:=halfMeasure)
    (F:=e) (f:=fun _ => 0) (fun r => 4*‖f r‖^2)
    (fun n => (((S.cut n).comp_memLp f).sub (Lp.memLp f)).1.norm.pow 2)
    (((Lp.memLp f).integrable_norm_pow (p:=2) (by decide)).const_mul 4)
    (fun n => .of_forall (hp n))
    (.of_forall fun t => by simpa [e] using ((S.strong (f t)).sub_const (f t)).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa only [integral_zero,Real.sqrt_zero,← he,Real.sqrt_sq (norm_nonneg _),
    Function.comp_def] using hs

private def timeCore : Set (Force q) :=
  {f | ∃ g : ℝ → V q, f =ᵐ[halfMeasure] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g}

private theorem timeCore_dense : Dense (timeCore q) :=
  Lp.dense_hasCompactSupport_contDiff (by norm_num)

/-- A genuine time-smooth force of one common finite spatial bandwidth.
Compact time support is retained explicitly in the representative. -/
def forceCore : Set (Force q) :=
  {f | ∃ (n : ℕ) (g : ℝ → V q), f =ᵐ[halfMeasure] g ∧
    ContDiff ℝ ∞ g ∧ (∀ t, band q n (g t) = g t) ∧
    ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, g t = 0}

private theorem cut_maps_core (n : ℕ) :
    MapsTo (forceCut q n) (timeCore q) (forceCore q) := by
  rintro f ⟨g,he,hc,hs⟩
  refine ⟨n,fun t => band q n (g t),?_,(band q n).contDiff.comp hs,
    fun t => proj_idem (model q) n (g t),tsupport g,hc,?_⟩
  · filter_upwards [(band q n).coeFn_compLp f,he] with t h e
    exact h.trans (congrArg (band q n) e)
  · intro t ht
    have hg : g t = 0 := by
      by_contra h
      exact ht (subset_closure (show t ∈ Function.support g from h))
    rw [hg,map_zero]

/-- First smooth in time and project onto a finite spectral band;
then let the bandwidth increase in the unweighted L² norm. -/
theorem forceCore_dense : Dense (forceCore q) := by
  intro f
  apply mem_closure_of_tendsto (forceCut_tendsto q f)
  apply Filter.Eventually.of_forall
  intro n
  exact (cut_maps_core q n).closure (forceCut q n).continuous
    (timeCore_dense q f)

def referenceCore : Set (Coordinate q) :=
  {x | x.fst ∈ dataCore q ∧ x.snd ∈ forceCore q}

theorem referenceCore_dense : Dense (referenceCore q) := by
  intro x
  let e := O4PeriodicAtlas.coordinates q
  have h : MapsTo e.symm (dataCore q ×ˢ forceCore q) (referenceCore q) := by
    rintro ⟨a,f⟩ hf
    exact hf
  simpa only [e.symm_apply_apply] using
    h.closure e.symm.continuous (((dataCore_dense q).prod (forceCore_dense q)) (e x))

/-- The strict reference density needed by M07 is derived, with the
original Hilbert metric and trace, for this concrete spectral core. -/
theorem GGH_PERIODIC_HALF_LINE_REFERENCE_DENSITY :
    GGHSmoothReferenceDense (O4PeriodicGraph.trace q)
      (fun a => a ∈ dataCore q) (fun u => u ∈ referenceCore q) := by
  intro u ε hε
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (referenceCore_dense q u) ε hε
  exact ⟨v,hv,hv.1,by simpa [dist_eq_norm,norm_sub_rev] using hd⟩

/-- At every fixed smooth spectral trace, the force approximation leaves
that trace exactly unchanged, including in the global graph metric. -/
theorem fixed_trace_dense (a : V q) (ha : a ∈ dataCore q) :
    closure {u : Coordinate q | u ∈ referenceCore q ∧
      O4PeriodicGraph.trace q u = a} =
      {u : Coordinate q | O4PeriodicGraph.trace q u = a} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => h.2)
      (isClosed_eq (O4PeriodicGraph.trace q).continuous continuous_const)
  · intro u hu
    let e := O4PeriodicAtlas.coordinates q
    let g : Force q → Coordinate q := fun f => e.symm (a,f)
    have hg : MapsTo g (forceCore q)
        {v : Coordinate q | v ∈ referenceCore q ∧ O4PeriodicGraph.trace q v = a} :=
      fun f hf => ⟨⟨ha,hf⟩,rfl⟩
    have h := hg.closure (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
      (forceCore_dense q u.snd)
    have he : g u.snd = u := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · exact hu.symm
      · rfl
    rwa [he] at h

/-- Exact strict GGH admission, with no density premise remaining for the
spectral reference class. This is a graph-admission equivalence, not
surjectivity onto all possible smooth initial data. -/
theorem GGH_PERIODIC_STRICT_ADMISSION_OF_SPECTRAL_CORE
    {ν : ℝ} (hν : 0 < ν) (a : V q) :
    a ∈ O4PeriodicAtlas.admitted q hν ↔
      ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
        (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
        (fun b => b ∈ dataCore q) (fun u => u ∈ referenceCore q),
        w.readout = a :=
  O4PeriodicAtlas.strict_iff_admitted q hν _ _
    (GGH_PERIODIC_HALF_LINE_REFERENCE_DENSITY q) a

/-- The frozen physical smooth predicates can replace this smaller
spectral core as soon as the actual finite-mode synthesis is calibrated.
This does not assume density again. -/
theorem strict_admission_of_core_inclusion
    {ν : ℝ} (hν : 0 < ν) (smoothData : V q → Prop)
    (smoothRef : Coordinate q → Prop)
    (data_in : ∀ a ∈ dataCore q, smoothData a)
    (ref_in : ∀ u ∈ referenceCore q, smoothRef u) (a : V q) :
    a ∈ O4PeriodicAtlas.admitted q hν ↔
      ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
        (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
        smoothData smoothRef, w.readout = a := by
  apply O4PeriodicAtlas.strict_iff_admitted q hν
  intro u ε hε
  obtain ⟨v,hv,ha,hd⟩ := GGH_PERIODIC_HALF_LINE_REFERENCE_DENSITY q u ε hε
  exact ⟨v,ref_in v hv,data_in _ ha,hd⟩

#check @GGH_PERIODIC_HALF_LINE_REFERENCE_DENSITY
#check @fixed_trace_dense
#check @GGH_PERIODIC_STRICT_ADMISSION_OF_SPECTRAL_CORE
#check @strict_admission_of_core_inclusion

end
end AttackOnStokes.Bridges.O4PeriodicReference
