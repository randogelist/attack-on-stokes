import LanglandsAssembly.PoissonLelongTopLevel

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology CompactlySupported ENNReal

namespace LanglandsAssembly.PLSIAxiomatic
open PoissonLelongTopLevel

def criticalTraceMeasure (D : PoissonLelong.Datum) : Measure ℝ :=
  Measure.map Prod.snd (D.divisor.restrict {p : PoissonLelong.Plane | p.1 = 0})

def criticalResolventWeight (B t : ℝ) : ℝ :=
  B / (B ^ 2 + t ^ 2)

def criticalResolvent (D : PoissonLelong.Datum) (B : ℝ) : ℝ :=
  ∫ t : ℝ, criticalResolventWeight B t ∂(criticalTraceMeasure D)

def fullResolvent (D : PoissonLelong.Datum) (B : ℝ) : ℝ :=
  (deriv D.F (B : ℂ) / D.F (B : ℂ)).re

def resolventExhaustionDefect (D : PoissonLelong.Datum) (B : ℝ) : ℝ :=
  fullResolvent D B - criticalResolvent D B

/-- The nonnegative off-axis kernel, supported left of the chosen anchor. -/
def offAxisWeight (B : ℝ) (p : PoissonLelong.Plane) : ℝ :=
  if p.1 ≠ 0 ∧ p.1 < B then
    (B - p.1) / ((B - p.1) ^ 2 + p.2 ^ 2)
  else 0

theorem offAxisWeight_nonneg (B : ℝ) (p : PoissonLelong.Plane) :
    0 ≤ offAxisWeight B p := by
  unfold offAxisWeight
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr h.2.le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

theorem offAxisWeight_pos (B : ℝ) (p : PoissonLelong.Plane)
    (h0 : p.1 ≠ 0) (hB : p.1 < B) :
    0 < offAxisWeight B p := by
  unfold offAxisWeight
  rw [if_pos ⟨h0, hB⟩]
  have h : 0 < B - p.1 := sub_pos.mpr hB
  exact div_pos h (by positivity)

/-- External exact Hadamard decomposition. It is not assumed to follow
from the PLSI core alone. -/
structure ResolventDecomposition (D : PoissonLelong.Datum) (B : ℝ) : Prop where
  anchor_pos : 0 < B
  anchor_nonzero : D.F (B : ℂ) ≠ 0
  zeros_left : ∀ z : ℂ, D.F z = 0 → z.re < B
  critical_integrable : Integrable (criticalResolventWeight B) (criticalTraceMeasure D)
  off_axis_integrable : Integrable (offAxisWeight B) D.divisor
  hadamard : resolventExhaustionDefect D B =
    ∫ p : PoissonLelong.Plane, offAxisWeight B p ∂D.divisor

theorem AHVR_RESOLVENT_DEFECT_NONNEG (D : PoissonLelong.Datum) (B : ℝ)
    (H : ResolventDecomposition D B) : 0 ≤ resolventExhaustionDefect D B := by
  rw [H.hadamard]
  exact integral_nonneg (offAxisWeight_nonneg B)

theorem AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE
    (D : PoissonLelong.Datum) (P : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B) :
    resolventExhaustionDefect D B = 0 ↔ PoissonLelong.CriticalLine D := by
  constructor
  · intro hn z hz
    by_contra hne
    have hw : 0 < offAxisWeight B (z.re, z.im) :=
      offAxisWeight_pos B (z.re, z.im) hne (H.zeros_left z hz)
    have hs : ({(z.re, z.im)} : Set PoissonLelong.Plane) ⊆
        Function.support (offAxisWeight B) := by
      intro p hp
      have he : p = (z.re, z.im) := Set.mem_singleton_iff.mp hp
      subst p
      change offAxisWeight B (z.re, z.im) ≠ 0
      exact ne_of_gt hw
    have hm : 0 < D.divisor (Function.support (offAxisWeight B)) :=
      lt_of_lt_of_le (P.atom_positive z hz) (measure_mono hs)
    have hi := (integral_pos_iff_support_of_nonneg
      (offAxisWeight_nonneg B) H.off_axis_integrable).2 hm
    rw [H.hadamard] at hn
    exact (ne_of_gt hi) hn
  · intro hl
    have hs : Function.support (offAxisWeight B) ⊆ PoissonLelong.offZero D := by
      intro p hp hz
      have he := hl (Complex.mk p.1 p.2) hz
      change p.1 = 0 at he
      change offAxisWeight B p ≠ 0 at hp
      exact hp (by simp [offAxisWeight, he])
    have hm : D.divisor (Function.support (offAxisWeight B)) = 0 := by
      have hle : D.divisor (Function.support (offAxisWeight B)) ≤
          D.divisor (PoissonLelong.offZero D) := measure_mono hs
      rw [P.offzero_null] at hle
      exact le_antisymm hle zero_le
    rw [H.hadamard]
    apply le_antisymm
    · apply le_of_not_gt
      intro hi
      have hmpos := (integral_pos_iff_support_of_nonneg
        (offAxisWeight_nonneg B) H.off_axis_integrable).1 hi
      rw [hm] at hmpos
      exact (lt_irrefl 0) hmpos
    · exact integral_nonneg (offAxisWeight_nonneg B)

theorem AHVR_RESOLVENT_EXHAUSTION_IFF_PLSI_CONSERVATION
    (D : PoissonLelong.Datum) (P : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B) :
    fullResolvent D B ≤ criticalResolvent D B ↔
      PoissonLelong.SpectralConservation D := by
  have hnn := AHVR_RESOLVENT_DEFECT_NONNEG D B H
  have he := AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE D P B H
  have hc := PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D P
  constructor
  · intro h
    have hle : resolventExhaustionDefect D B ≤ 0 := sub_nonpos.mpr h
    exact hc.mpr (he.mp (le_antisymm hle hnn))
  · intro h
    have hzero := he.mpr (hc.mp h)
    exact sub_nonpos.mp (le_of_eq hzero)

/-- Use the real registered principal reconstruction at a matched datum;
only the remaining indices require a new reconstruction provider. -/
structure AHVRPNTFamilyExtension {ι : Type} {Z : ι → ℂ → Prop}
    (G : GlobalPLSIAdapter Z) (A : PrincipalAHVR) (P : PrincipalAHVRPNT) where
  principalIndex : ι
  primeStatistic : ι → ℕ → TestFunction → ℝ
  principalPrime_eq : ∀ X f, primeStatistic principalIndex X f = P.primeStatistic X f
  principalMeasure_eq : A.zeroMeasure = criticalTraceMeasure (G.data principalIndex)
  principalZeroStatistic_eq : ∀ f : TestFunction,
    P.zeroStatistic f = ∫ t : ℝ, f t ∂A.zeroMeasure
  otherReconstruction : ∀ i, i ≠ principalIndex → ∀ f : TestFunction,
    Tendsto (fun X : ℕ => primeStatistic i X f) atTop
      (𝓝 (∫ t : ℝ, f t ∂(criticalTraceMeasure (G.data i))))

theorem AHVRPNT_PRINCIPAL_RECONSTRUCTION
    {ι : Type} {Z : ι → ℂ → Prop} {G : GlobalPLSIAdapter Z}
    {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G A P) (f : TestFunction) :
    Tendsto (fun X : ℕ => E.primeStatistic E.principalIndex X f) atTop
      (𝓝 (∫ t : ℝ, f t ∂(criticalTraceMeasure (G.data E.principalIndex)))) := by
  have h := P.reconstruction f
  rw [E.principalZeroStatistic_eq f, E.principalMeasure_eq] at h
  simpa only [E.principalPrime_eq] using h

theorem AHVRPNT_FAMILY_RECONSTRUCTION
    {ι : Type} {Z : ι → ℂ → Prop} {G : GlobalPLSIAdapter Z}
    {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G A P) (i : ι) (f : TestFunction) :
    Tendsto (fun X : ℕ => E.primeStatistic i X f) atTop
      (𝓝 (∫ t : ℝ, f t ∂(criticalTraceMeasure (G.data i)))) := by
  classical
  by_cases hi : i = E.principalIndex
  · subst i
    exact AHVRPNT_PRINCIPAL_RECONSTRUCTION E f
  · exact E.otherReconstruction i hi f

/-- Two ordered limits, not an unjustified interchange of limits. -/
structure WeightedArithmeticReadout {ι : Type} {Z : ι → ℂ → Prop}
    {G : GlobalPLSIAdapter Z} {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G A P) where
  anchor : ι → ℝ
  decomposition : ∀ i, ResolventDecomposition (G.data i) (anchor i)
  cutoff : ι → ℕ → TestFunction
  primeReadout : ι → ℕ → ℝ
  prime_limit : ∀ i N,
    Tendsto (fun X : ℕ => E.primeStatistic i X (cutoff i N))
      atTop (𝓝 (primeReadout i N))
  cutoff_integral_limit : ∀ i,
    Tendsto (fun N : ℕ =>
      ∫ t : ℝ, cutoff i N t ∂(criticalTraceMeasure (G.data i)))
      atTop (𝓝 (criticalResolvent (G.data i) (anchor i)))
  arithmeticLimit : ι → ℝ
  arithmetic_limit : ∀ i, Tendsto (primeReadout i) atTop (𝓝 (arithmeticLimit i))

theorem AHVRPNT_WEIGHTED_READOUT_EXACT
    {ι : Type} {Z : ι → ℂ → Prop} {G : GlobalPLSIAdapter Z}
    {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    {E : AHVRPNTFamilyExtension G A P} (W : WeightedArithmeticReadout E)
    (i : ι) : W.arithmeticLimit i = criticalResolvent (G.data i) (W.anchor i) := by
  have hf : W.primeReadout i = fun N : ℕ =>
      ∫ t : ℝ, W.cutoff i N t ∂(criticalTraceMeasure (G.data i)) := by
    funext N
    exact tendsto_nhds_unique (W.prime_limit i N)
      (AHVRPNT_FAMILY_RECONSTRUCTION E i (W.cutoff i N))
  have ht := W.cutoff_integral_limit i
  rw [← hf] at ht
  exact tendsto_nhds_unique (W.arithmetic_limit i) ht

/-- Open ARE inequality stated in terms of the reconstructed arithmetic limit. -/
def AHVRPNTUniversalResolventExhaustion
    {ι : Type} {Z : ι → ℂ → Prop} {G : GlobalPLSIAdapter Z}
    {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    {E : AHVRPNTFamilyExtension G A P} (W : WeightedArithmeticReadout E) : Prop :=
  ∀ i, fullResolvent (G.data i) (W.anchor i) ≤ W.arithmeticLimit i

theorem AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI
    {ι : Type} {Z : ι → ℂ → Prop} {G : GlobalPLSIAdapter Z}
    {A : PrincipalAHVR} {P : PrincipalAHVRPNT}
    {E : AHVRPNTFamilyExtension G A P} (W : WeightedArithmeticReadout E) :
    AHVRPNTUniversalResolventExhaustion W ↔ GlobalConservation G := by
  constructor
  · intro h i
    apply (AHVR_RESOLVENT_EXHAUSTION_IFF_PLSI_CONSERVATION
      (G.data i) (G.analytic i) (W.anchor i) (W.decomposition i)).mp
    simpa only [AHVRPNT_WEIGHTED_READOUT_EXACT W i] using h i
  · intro h i
    rw [AHVRPNT_WEIGHTED_READOUT_EXACT W i]
    exact (AHVR_RESOLVENT_EXHAUSTION_IFF_PLSI_CONSERVATION
      (G.data i) (G.analytic i) (W.anchor i) (W.decomposition i)).mpr (h i)

end LanglandsAssembly.PLSIAxiomatic
