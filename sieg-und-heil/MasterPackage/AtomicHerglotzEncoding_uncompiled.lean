import MasterPackage.IndependentPoissonResidueEdges_uncompiled
import MasterPackage.GPTraceMomentRib
import MasterPackage.CanonicalGPHVRRib
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.AtomicHerglotzEncoding

open SectorIdentity GPTraceMomentRib GenuineHerglotz
open IndependentPoissonResidueEdges

/-!
SOURCE ONLY — UNCOMPILED.

A new, coordinate-faithful, positive atomic Herglotz encoding, not an
inhabitant of the old global Kronecker interpolation interface.

For arbitrary real sequence x, encode its m-th coordinate as the positive
mass 2^(-m) exp(x_m)/(1+exp(x_m)) at the integer site m. The resulting
Cauchy transform is holomorphic with nonnegative imaginary part on the
upper half-plane. Its total atomic mass is at most 2, uniformly over x.
The finite Poisson leakage theorem extends to the infinite series by
summability. Interior convergence is equivalent to coordinatewise
convergence. Neither raw coordinate boundedness nor a pre-existing
Herglotz representation is assumed.
-/

def logistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

def logit (u : ℝ) : ℝ := Real.log (u / (1 - u))

theorem logistic_pos (x : ℝ) : 0 < logistic x := by
  unfold logistic
  positivity

theorem logistic_lt_one (x : ℝ) : logistic x < 1 := by
  unfold logistic
  apply (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp x)).mpr
  linarith

theorem logistic_continuous : Continuous logistic := by
  unfold logistic
  exact Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) (fun x => by positivity)

theorem logit_logistic (x : ℝ) : logit (logistic x) = x := by
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  have hsub : 1 - logistic x = 1 / (1 + Real.exp x) := by
    unfold logistic
    field_simp [hden] <;> ring
  unfold logit
  rw [hsub]
  have hquot :
      logistic x / (1 / (1 + Real.exp x)) = Real.exp x := by
    unfold logistic
    field_simp [hden] <;> ring
  rw [hquot, Real.log_exp]

theorem LOGISTIC_CONVERGENCE_IFF (a : ℕ → ℝ) (b : ℝ) :
    Tendsto (fun r => logistic (a r)) atTop (𝓝 (logistic b)) ↔
      Tendsto a atTop (𝓝 b) := by
  constructor
  · intro h
    have hden : 0 < 1 - logistic b := sub_pos.mpr (logistic_lt_one b)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hquot := h.div (hconst.sub h) hden.ne'
    have hqpos : 0 < logistic b / (1 - logistic b) :=
      div_pos (logistic_pos b) hden
    have hh := (Real.continuousAt_log hqpos.ne').tendsto.comp hquot
    change Tendsto (fun r => logit (logistic (a r))) atTop
      (𝓝 (logit (logistic b))) at hh
    simpa only [logit_logistic] using hh
  · intro h
    exact (logistic_continuous.tendsto b).comp h

def massWeight (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

theorem massWeight_pos (m : ℕ) : 0 < massWeight m := by
  unfold massWeight
  positivity

theorem massWeight_summable : Summable massWeight := by
  exact summable_geometric_two

def encodedMass (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  massWeight m * logistic (a m)

def MassBound (a : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ a n ∧ a n ≤ massWeight n

theorem encodedMass_bound (a : ℕ → ℝ) : MassBound (encodedMass a) := by
  intro n
  exact ⟨mul_nonneg (massWeight_pos n).le (logistic_pos (a n)).le,
    by
      unfold encodedMass
      calc
        _ ≤ massWeight n * 1 :=
          mul_le_mul_of_nonneg_left (logistic_lt_one (a n)).le
            (massWeight_pos n).le
        _ = _ := mul_one _⟩

theorem ENCODED_MASS_CONVERGENCE_IFF
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun r => encodedMass (a r) m) atTop (𝓝 (encodedMass b m)) ↔
      Tendsto (fun r => a r m) atTop (𝓝 (b m)) := by
  constructor
  · intro h
    have hc : Tendsto (fun _ : ℕ => massWeight m) atTop
        (𝓝 (massWeight m)) := tendsto_const_nhds
    have hdiv := h.div hc (massWeight_pos m).ne'
    have hcancel (x : ℝ) :
        massWeight m * logistic x / massWeight m = logistic x := by
      field_simp [(massWeight_pos m).ne']
    have hlog : Tendsto (fun r => logistic (a r m)) atTop
        (𝓝 (logistic (b m))) := by
      exact hdiv.congr' (Eventually.of_forall (fun r => by
        simpa [encodedMass] using hcancel (a r m)))
    exact (LOGISTIC_CONVERGENCE_IFF (fun r => a r m) (b m)).mp hlog
  · intro h
    have h' := (LOGISTIC_CONVERGENCE_IFF (fun r => a r m) (b m)).mpr h
    exact tendsto_const_nhds.mul h'

/-- The actual, infinite atomic Cauchy transform. -/
def atomicProfile (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (a n : ℂ) * cauchyAtom n z

theorem cauchyAtom_norm_le (n : ℕ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hz : δ ≤ z.im) :
    ‖cauchyAtom n z‖ ≤ 1 / δ := by
  have hz0 : 0 < z.im := lt_of_lt_of_le hδ hz
  have hn : δ ≤ ‖((n : ℂ) - z)‖ := by
    calc
      δ ≤ z.im := hz
      _ = |((n : ℂ) - z).im| := by simp [abs_of_pos hz0]
      _ ≤ _ := Complex.abs_im_le_norm _
  rw [cauchyAtom, norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ hn

theorem atomicTerm_bound (a : ℕ → ℝ) (ha : MassBound a)
    (n : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : δ ≤ z.im) :
    ‖(a n : ℂ) * cauchyAtom n z‖ ≤ (1 / δ) * massWeight n := by
  rw [norm_mul, Complex.norm_of_nonneg (ha n).1]
  calc
    _ ≤ massWeight n * (1 / δ) :=
      mul_le_mul (ha n).2 (cauchyAtom_norm_le n z δ hδ hz)
        (norm_nonneg _) (massWeight_pos n).le
    _ = _ := mul_comm _ _

theorem atomicProfile_summable (a : ℕ → ℝ) (ha : MassBound a)
    (z : ℂ) (hz : 0 < z.im) :
    Summable (fun n : ℕ => (a n : ℂ) * cauchyAtom n z) :=
  (massWeight_summable.mul_left (1 / z.im)).of_norm_bounded
    (fun n => atomicTerm_bound a ha n z z.im hz le_rfl)

theorem atomicProfile_im_nonneg (a : ℕ → ℝ) (ha : MassBound a)
    (z : ℂ) (hz : z ∈ upperHalfPlane) : 0 ≤ (atomicProfile a z).im := by
  have hz' : 0 < z.im := hz
  unfold atomicProfile
  rw [Complex.im_tsum (atomicProfile_summable a ha z hz')]
  apply tsum_nonneg
  intro n
  simpa [Complex.mul_im] using
    mul_nonneg (ha n).1 (cauchyAtom_im_nonneg n hz')

/-- The normal convergence proof is local in height, not global over ℂ. -/
theorem atomicProfile_analytic (a : ℕ → ℝ) (ha : MassBound a) :
    AnalyticOnNhd ℂ (atomicProfile a) upperHalfPlane := by
  intro z hz
  have hz' : 0 < z.im := hz
  let δ : ℝ := z.im / 2
  let U : Set ℂ := {w | δ < w.im}
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by change δ < z.im; dsimp [δ]; linarith
  have hd : DifferentiableOn ℂ (atomicProfile a) U := by
    unfold atomicProfile
    refine Complex.differentiableOn_tsum_of_summable_norm
      (massWeight_summable.mul_left (1 / δ)) ?_ hU ?_
    · intro n w hw
      have hw' : δ < w.im := hw
      have hne : (n : ℂ) - w ≠ 0 := by
        intro heq
        have him := congrArg Complex.im heq
        simp at him
        linarith
      have hsub : DifferentiableWithinAt ℂ
          (fun v : ℂ => (n : ℂ) - v) U w :=
        (differentiableWithinAt_const (c := (n : ℂ))).sub
          differentiableWithinAt_id
      unfold cauchyAtom
      exact (differentiableWithinAt_const (c := (a n : ℂ))).mul
        (hsub.inv hne)
    · intro n w hw
      exact atomicTerm_bound a ha n w δ hδ (show δ < w.im from hw).le
  exact hd.analyticOnNhd hU z hzU

theorem atomicMass_prefix_le (a : ℕ → ℝ) (ha : MassBound a) (N : ℕ) :
    (∑ n ∈ Finset.range N, a n) ≤ 2 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, massWeight n :=
      Finset.sum_le_sum (fun n _ => (ha n).2)
    _ ≤ 2 := by
      simpa [massWeight] using sum_geometric_two_le N

theorem atomicProfile_prefix_tendsto (a : ℕ → ℝ) (ha : MassBound a)
    (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun N : ℕ => finiteCauchyProfile (Finset.range N) a z)
      atTop (𝓝 (atomicProfile a z)) := by
  exact (atomicProfile_summable a ha z hz).hasSum.tendsto_sum_nat

def interiorProbe (a : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  y * (atomicProfile a (Complex.mk (m : ℝ) y)).im

/-- Uniform-in-profile infinite residue estimate from the finite one. -/
theorem INFINITE_POISSON_RESIDUE_LEAKAGE
    (a : ℕ → ℝ) (ha : MassBound a) (m : ℕ) {y : ℝ}
    (hy : 0 < y) :
    0 ≤ interiorProbe a m y - a m ∧
      interiorProbe a m y - a m ≤ y ^ 2 * 2 := by
  let z : ℂ := Complex.mk (m : ℝ) y
  have hz : 0 < z.im := hy
  have hp := atomicProfile_prefix_tendsto a ha z hz
  have hi := (Complex.continuous_im.tendsto (atomicProfile a z)).comp hp
  have hc : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  have hm : Tendsto
      (fun N : ℕ => y * (finiteCauchyProfile (Finset.range N) a z).im - a m)
      atTop (𝓝 (interiorProbe a m y - a m)) := by
    exact (hc.mul hi).sub tendsto_const_nhds
  have hbound : ∀ᶠ N : ℕ in atTop,
      0 ≤ y * (finiteCauchyProfile (Finset.range N) a z).im - a m ∧
      y * (finiteCauchyProfile (Finset.range N) a z).im - a m ≤ y ^ 2 * 2 := by
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    have hmem : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hb := FINITE_POISSON_RESIDUE_LEAKAGE (Finset.range N) a
      (fun n => (ha n).1) m hmem (atomicMass_prefix_le a ha N) hy
    simpa [z, FINITE_CAUCHY_PROFILE_POISSON_READOUT] using hb
  exact ⟨ge_of_tendsto hm (hbound.mono (fun _ h => h.1)),
    le_of_tendsto hm (hbound.mono (fun _ h => h.2))⟩

/-- Dominated convergence for the actual infinite Cauchy transforms. -/
theorem ATOMIC_COORDINATES_TO_INTERIOR
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b)
    (h : ∀ n, Tendsto (fun r => a r n) atTop (𝓝 (b n)))
    (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun r => atomicProfile (a r) z) atTop (𝓝 (atomicProfile b z)) := by
  unfold atomicProfile
  refine tendsto_tsum_of_dominated_convergence
    (massWeight_summable.mul_left (1 / z.im)) ?_ ?_
  · intro n
    have hreal := (Complex.continuous_ofReal.tendsto (b n)).comp (h n)
    exact hreal.mul tendsto_const_nhds
  · exact Eventually.of_forall (fun r n =>
      atomicTerm_bound (a r) (ha r) n z z.im hz le_rfl)

/-- Conversely the interior probes recover each coordinate with uniform
quadratic leakage. This uses no boundary sample or interpolation premise. -/
theorem ATOMIC_INTERIOR_TO_COORDINATES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b)
    (h : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun r => atomicProfile (a r) z) atTop (𝓝 (atomicProfile b z))) :
    ∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m)) := by
  intro m
  apply COORDINATE_CONVERGENCE_OF_INTERIOR_PROBES
    (fun r => a r m) (b m)
    (fun r y => interiorProbe (a r) m y) (fun y => interiorProbe b m y)
  · intro ε hε
    let y : ℝ := min 1 (ε / 4)
    have hy : 0 < y := lt_min zero_lt_one (by positivity)
    have hy1 : y ≤ 1 := min_le_left _ _
    have hy2 : y ≤ ε / 4 := min_le_right _ _
    have hsq : y ^ 2 ≤ y := by
      nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)]
    have hsmall : y ^ 2 * 2 < ε := by linarith
    refine ⟨y, hy, ?_, ?_⟩
    · intro r
      obtain ⟨h0, hu⟩ := INFINITE_POISSON_RESIDUE_LEAKAGE (a r) (ha r) m hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0]
      exact hu.trans_lt hsmall
    · obtain ⟨h0, hu⟩ := INFINITE_POISSON_RESIDUE_LEAKAGE b hb m hy
      rw [Real.dist_eq, abs_of_nonneg h0]
      exact hu.trans_lt hsmall
  · intro y hy
    let z : ℂ := Complex.mk (m : ℝ) y
    have hz : 0 < z.im := hy
    have hi := (Complex.continuous_im.tendsto (atomicProfile b z)).comp (h z hz)
    have hc : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    exact hc.mul hi

/-- Every real GP tower now has a constructed genuine Herglotz carrier.
The carrier encodes the raw real coordinates nonlinearly, not by an
identification with any original completed-L logarithmic derivative. -/
def atomicHerglotzData (G : GPTraceMomentData) : GenuineHerglotzData where
  profile := fun s r => atomicProfile (encodedMass (G.traceMoment s r))
  targetProfile := fun s => atomicProfile (encodedMass (G.targetTraceMoment s))
  profile_analytic := fun s r =>
    atomicProfile_analytic _ (encodedMass_bound _)
  profile_im_nonneg := fun s r =>
    atomicProfile_im_nonneg _ (encodedMass_bound _)
  target_analytic := fun s =>
    atomicProfile_analytic _ (encodedMass_bound _)
  target_im_nonneg := fun s =>
    atomicProfile_im_nonneg _ (encodedMass_bound _)

def AtomicInteriorAt (G : GPTraceMomentData) (s : MasterSector) : Prop :=
  ∀ z : ℂ, z ∈ upperHalfPlane →
    Tendsto (fun r => (atomicHerglotzData G).profile s r z) atTop
      (𝓝 ((atomicHerglotzData G).targetProfile s z))

def AtomicInteriorFormulation (G : GPTraceMomentData) : Prop :=
  ∀ s : MasterSector, AtomicInteriorAt G s

theorem GP_IFF_CONSTRUCTED_ATOMIC_HERGLOTZ_AT
    (G : GPTraceMomentData) (s : MasterSector) :
    GPTraceMomentAt G s ↔ AtomicInteriorAt G s := by
  constructor
  · intro h z hz
    exact ATOMIC_COORDINATES_TO_INTERIOR
      (fun r => encodedMass (G.traceMoment s r))
      (encodedMass (G.targetTraceMoment s))
      (fun r => encodedMass_bound _) (encodedMass_bound _)
      (fun m => (ENCODED_MASS_CONVERGENCE_IFF
        (G.traceMoment s) (G.targetTraceMoment s) m).mpr (h m)) z hz
  · intro h m
    apply (ENCODED_MASS_CONVERGENCE_IFF
      (G.traceMoment s) (G.targetTraceMoment s) m).mp
    exact ATOMIC_INTERIOR_TO_COORDINATES
      (fun r => encodedMass (G.traceMoment s r))
      (encodedMass (G.targetTraceMoment s))
      (fun r => encodedMass_bound _) (encodedMass_bound _)
      (fun z hz => h z hz) m

theorem GP_IFF_CONSTRUCTED_ATOMIC_HERGLOTZ (G : GPTraceMomentData) :
    GPTraceMomentFormulation G ↔ AtomicInteriorFormulation G := by
  constructor
  · intro h s
    exact (GP_IFF_CONSTRUCTED_ATOMIC_HERGLOTZ_AT G s).mp (h s)
  · intro h s
    exact (GP_IFF_CONSTRUCTED_ATOMIC_HERGLOTZ_AT G s).mpr (h s)

end MasterPackage.AtomicHerglotzEncoding