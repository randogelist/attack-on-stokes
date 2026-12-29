import PNorm.SCBAnalysis.Spine.Fixed
import SCBGoal02.main

/-!
Native end points in PriorityBase/CanonicalIdentities.
The logical index n always represents the physical cutoff n+1.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Filter MethbokeAddon.EhrenfestObstruction

namespace PNorm.SCBAnalysis

/-- A direct native consequence before any Fourier or complexity input.
The reciprocal drift gives a threshold crossing by the common horizon. -/
theorem native_reach (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (r γ : ℝ) (R : ℕ → ℝ) (hs : StoppedForDatum ν hν a r γ R) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / γ ∧
      R n ≤ canonicalEnstrophy ν hν a n t := by
  obtain ⟨hr, hγ, _, _, n₀, hg⟩ := hs
  refine ⟨n₀, ?_⟩
  intro n hn
  by_contra hnoreach
  have ht : 0 < 1 / γ := div_pos zero_lt_one hγ
  have hbudget : canonicalReciprocal ν hν a r n 0 ≤ γ * (1 / γ) := by
    rw [one_div, mul_inv_cancel₀ hγ.ne']
    exact (canonical_reciprocal_bounds ν hν a r hr n 0 le_rfl).2
  refine positive_terminal_contradiction
    (canonicalReciprocal ν hν a r n) (canonicalDrift ν hν a r n)
    (1 / γ) γ ht (canonical_reciprocal_continuousOn_Icc ν hν a r hr n _)
    (fun s h => canonical_reciprocal_hasDerivAt ν hν a r hr n s h.1)
    ?_ hbudget (canonical_reciprocal_bounds ν hν a r hr n _ ht.le).1
  intro s h
  refine hg n hn s ⟨h.1.le, h.2, ?_⟩
  intro u hu hus
  exact lt_of_not_ge (fun hu' => hnoreach ⟨u, hu, hus.trans h.2.le, hu'⟩)

/-- One actual canonical image. The restart and viscosity may depend
on the image but must stay fixed as the cutoff grows. -/
structure ImageDatum where
  ν : ℝ
  pos : 0 < ν
  datum : SmoothDatum

def logLevel (n : ℕ) : ℝ := Real.log ((n : ℝ) + 2)

/-- Equations (33) and (52) at the physical cutoff n+1. -/
def nativeBudget (n : ℕ) : ℕ :=
  ⌈2 * Real.sqrt (Real.log (Real.log (logLevel n)) / Real.log 2)⌉₊

def lowerRadius (n : ℕ) : ℕ := ⌊(logLevel n) ^ ((1 : ℝ) / 3)⌋₊

def ImageDatum.modeEnergy (I : ImageDatum) (n : ℕ) (k : Mode) (t : ℝ) : ℝ :=
  (∑ j : Fin 3, (2 * Real.pi) ^ 2 * waveSq k *
    Complex.normSq ((canonicalFamily I.ν I.pos I.datum n).coeff t k j)) / 2

def ImageDatum.firstHalf (I : ImageDatum) (n : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ canonicalEnstrophy I.ν I.pos I.datum n t = logLevel n / 2 ∧
  ∀ s : ℝ, 0 ≤ s → s < t → canonicalEnstrophy I.ν I.pos I.datum n s < logLevel n / 2

def ImageDatum.stopped (I : ImageDatum) : Prop :=
  ∃ r γ : ℝ, StoppedForDatum I.ν I.pos I.datum r γ logLevel

/-- Interface for the normalization and visit identification of BX66–70.
It never requires any occurrence of a visit, or any successful budget. -/
structure Calibration (S : Spectrum) (T : Trace) where
  data : ℕ → ImageDatum
  guard : ∀ M ∈ S.cones.biUnion S.charts, (data M).stopped
  budget_eq : ∀ n : ℕ, T.budget n = nativeBudget n
  energy_eq : ∀ M ∈ S.cones.biUnion S.charts, T.energy M = (data M).modeEnergy
  half_eq : ∀ M ∈ S.cones.biUnion S.charts, ∀ n k,
    T.retained M n k → (data M).firstHalf n (T.half M n)
  band : ∀ M ∈ S.cones.biUnion S.charts, ∀ n k, T.retained M n k →
    (lowerRadius n : ℝ) ^ 2 < waveSq k ∧ waveSq k ≤ ((n : ℝ) + 1) ^ 2

/-- The native realization is an outstanding input. It includes the
restart, the Fourier defect estimate, the signed integral bound and
the continuum-to-cutoff comparison. None of these is defined by a
complexity conclusion. -/
def NativeRealization (S : Spectrum) : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (r γ : ℝ) (R : ℕ → ℝ),
    StoppedForDatum ν hν a r γ R →
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / γ ∧
      R n ≤ canonicalEnstrophy ν hν a n t) →
    ∃ (T : Trace) (B : Accounting S), Transport S T B ∧ Nonempty (Calibration S T)

theorem realize {S : Spectrum} (h : NativeRealization S) (hs : SCBNativeJoint.SCB) :
    ∃ (T : Trace) (B : Accounting S), Transport S T B ∧ Nonempty (Calibration S T) := by
  obtain ⟨ν, hν, a, r, γ, R, hg⟩ := hs
  exact h ν hν a r γ R hg (native_reach ν hν a r γ R hg)

/-- The half hit, sign of the physical derivative, and both word tests
refer to the same mode, cutoff, time and fixed smooth datum. -/
def NativeVisits (S : Spectrum) : Prop :=
  ∃ I : ImageDatum, I.stopped ∧ ∀ D N : ℕ, ∃ d ≥ D, ∃ n ≥ N,
    ∃ (t : ℝ) (k : Mode), nativeBudget n = d ∧ I.firstHalf n t ∧
      (lowerRadius n : ℝ) ^ 2 < waveSq k ∧ waveSq k ≤ ((n : ℝ) + 1) ^ 2 ∧
      0 < deriv (I.modeEnergy n k) t ∧ S.missed d k

theorem native_visits {S : Spectrum} {T : Trace}
    (h : T.fixedVisits S) (cal : Calibration S T) : NativeVisits S := by
  obtain ⟨M, hM, hv⟩ := h
  refine ⟨cal.data M, cal.guard M hM, ?_⟩
  intro D N
  obtain ⟨d, hd, n, hn, hbud, P, _, _, _, _, k, _, hm, hprod⟩ := hv D N
  have ht := cal.half_eq M hM n _ hprod.1
  have hk := cal.band M hM n _ hprod.1
  have hpos := T.slope_pos hprod
  rw [cal.energy_eq M hM] at hpos
  exact ⟨d, hd, n, hn, T.half M n, S.image M k, (cal.budget_eq n).symm.trans hbud,
    ht, hk.1, hk.2, hpos, hm⟩

theorem native_escapes {S : Spectrum} (h : NativeVisits S) : Escapes S := by
  obtain ⟨I, _, hv⟩ := h
  intro D
  obtain ⟨d, hd, _, _, _, k, _, _, _, _, _, hm⟩ := hv D 0
  exact ⟨d, hd, S.row k, S.cert k, hm⟩

end PNorm.SCBAnalysis
end
