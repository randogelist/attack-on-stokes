import MasterPackage.LanglandsDiagonalOperator_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace MasterPackage.LanglandsDiagonalResolvent

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsDiagonalOperator LanglandsSpectralMeasure

/-! SOURCE PREPARED / UNCOMPILED.
Actual bounded inverses of the maximal diagonal graph. The spectrum is
defined via those inverses, not assigned to equal the zeros. This is a
zero-derived model, not an identification with the historical AHVR operator. -/

variable {ι : Type}

def multiplierVector (b : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) (x : Hilbert ι) : Hilbert ι :=
  ⟨fun i => b i * x i, (lp.memℓp ((C : ℂ) • x)).mono' (fun i => by
    change ‖b i * x i‖ ≤ ‖(C : ℂ) * x i‖
    simp only [norm_mul, Complex.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))⟩

theorem multiplierVector_norm (b : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) (x : Hilbert ι) :
    ‖multiplierVector b C hC hb x‖ ≤ C * ‖x‖ := by
  calc
    _ ≤ ‖(C : ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖b i * x i‖ ≤ ‖(C : ℂ) * x i‖
      simp only [norm_mul, Complex.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Complex.norm_of_nonneg hC]

def multiplierLinear (b : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) : Hilbert ι →ₗ[ℂ] Hilbert ι where
  toFun := multiplierVector b C hC hb
  map_add' := by
    intro x y
    apply lp.ext
    funext i
    change b i * (x i + y i) = b i * x i + b i * y i
    exact mul_add _ _ _
  map_smul' := by
    intro c x
    apply lp.ext
    funext i
    change b i * (c * x i) = c * (b i * x i)
    ring

def boundedMultiplier (b : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) : Hilbert ι →L[ℂ] Hilbert ι :=
  (multiplierLinear b C hC hb).mkContinuous C
    (multiplierVector_norm b C hC hb)

theorem boundedMultiplier_norm (b : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i, ‖b i‖ ≤ C) :
    ‖boundedMultiplier b C hC hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (multiplierVector_norm b C hC hb)

/-- Graph of T-zI, on exactly the original maximal domain. -/
def ShiftGraph (a : ι → ℝ) (z : ℂ) (x y : Hilbert ι) : Prop :=
  Graph a x (y + z • x)

theorem shiftGraph_iff (a : ι → ℝ) (z : ℂ) (x y : Hilbert ι) :
    ShiftGraph a z x y ↔ ∀ i, y i = ((a i : ℂ) - z) * x i := by
  constructor
  · intro h i
    have hi := h i
    change y i + z * x i = (a i : ℂ) * x i at hi
    rw [sub_mul, ← hi]
    ring
  · intro h i
    change y i + z * x i = (a i : ℂ) * x i
    rw [h i, sub_mul]
    ring

def ResolventInverse (a : ι → ℝ) (z : ℂ)
    (R : Hilbert ι →L[ℂ] Hilbert ι) : Prop :=
  ∀ x y, ShiftGraph a z x y ↔ x = R y

def ResolventAt (a : ι → ℝ) (z : ℂ) : Prop :=
  ∃ R : Hilbert ι →L[ℂ] Hilbert ι, ResolventInverse a z R

def Separated (a : ι → ℝ) (z : ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ‖(a i : ℂ) - z‖

theorem gap_ne_zero (a : ι → ℝ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖(a i : ℂ) - z‖) (i : ι) :
    (a i : ℂ) - z ≠ 0 := by
  intro h
  have hh := hd i
  rw [h, norm_zero] at hh
  exact (not_le_of_gt hδ) hh

theorem inverse_coefficient_bound (a : ι → ℝ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖(a i : ℂ) - z‖) (i : ι) :
    ‖((a i : ℂ) - z)⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ (hd i)

def resolventOfGap (a : ι → ℝ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖(a i : ℂ) - z‖) :
    Hilbert ι →L[ℂ] Hilbert ι :=
  boundedMultiplier (fun i => ((a i : ℂ) - z)⁻¹) δ⁻¹
    (inv_nonneg.mpr hδ.le) (inverse_coefficient_bound a z δ hδ hd)

theorem resolventOfGap_apply (a : ι → ℝ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖(a i : ℂ) - z‖)
    (y : Hilbert ι) (i : ι) :
    resolventOfGap a z δ hδ hd y i = ((a i : ℂ) - z)⁻¹ * y i := rfl

theorem resolventOfGap_norm (a : ι → ℝ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖(a i : ℂ) - z‖) :
    ‖resolventOfGap a z δ hδ hd‖ ≤ δ⁻¹ :=
  boundedMultiplier_norm _ _ _ _

/-- Two-sided inverse on the maximal domain, not just coordinate division. -/
theorem resolventOfGap_inverse (a : ι → ℝ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖(a i : ℂ) - z‖) :
    ResolventInverse a z (resolventOfGap a z δ hδ hd) := by
  intro x y
  rw [shiftGraph_iff]
  constructor
  · intro h
    apply lp.ext
    funext i
    change x i = resolventOfGap a z δ hδ hd y i
    rw [resolventOfGap_apply, h i, ← mul_assoc,
      inv_mul_cancel₀ (gap_ne_zero a z δ hδ hd i), one_mul]
  · intro h i
    rw [h, resolventOfGap_apply, ← mul_assoc,
      mul_inv_cancel₀ (gap_ne_zero a z δ hδ hd i), one_mul]

theorem separated_of_inverse (a : ι → ℝ) (z : ℂ)
    (R : Hilbert ι →L[ℂ] Hilbert ι) (hR : ResolventInverse a z R) :
    Separated a z := by
  classical
  have hC : 0 < ‖R‖ + 1 := by positivity
  refine ⟨1 / (‖R‖ + 1), one_div_pos.mpr hC, ?_⟩
  intro i
  let e : Hilbert ι := lp.single 2 i (1 : ℂ)
  let w : Hilbert ι := lp.single 2 i ((a i : ℂ) - z)
  have hew : ShiftGraph a z e w := by
    apply (shiftGraph_iff a z e w).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [e, w, lp.single_apply_self, mul_one]
    · simp [e, w, lp.single_apply_ne 2 i _ hj]
  have he : e = R w := (hR e w).mp hew
  have h := R.le_opNorm w
  rw [← he] at h
  have hen : ‖e‖ = 1 := by
    dsimp [e]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hwn : ‖w‖ = ‖(a i : ℂ) - z‖ := by
    dsimp [w]
    exact lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) i _
  rw [hen, hwn] at h
  apply (div_le_iff₀ hC).mpr
  nlinarith [norm_nonneg ((a i : ℂ) - z)]

theorem RESOLVENT_IFF_SEPARATED (a : ι → ℝ) (z : ℂ) :
    ResolventAt a z ↔ Separated a z := by
  constructor
  · rintro ⟨R, hR⟩
    exact separated_of_inverse a z R hR
  · rintro ⟨δ, hδ, hd⟩
    exact ⟨resolventOfGap a z δ hδ hd, resolventOfGap_inverse a z δ hδ hd⟩

theorem inverse_readout (a : ι → ℝ) (z : ℂ)
    (R : Hilbert ι →L[ℂ] Hilbert ι) (hR : ResolventInverse a z R)
    (y : Hilbert ι) (i : ι) :
    R y i = ((a i : ℂ) - z)⁻¹ * y i := by
  obtain ⟨δ, hδ, hd⟩ := separated_of_inverse a z R hR
  have he := (shiftGraph_iff a z (R y) y).mp ((hR (R y) y).mpr rfl) i
  rw [he, ← mul_assoc, inv_mul_cancel₀ (gap_ne_zero a z δ hδ hd i), one_mul]

theorem resolvent_unique (a : ι → ℝ) (z : ℂ)
    (R S : Hilbert ι →L[ℂ] Hilbert ι)
    (hR : ResolventInverse a z R) (hS : ResolventInverse a z S) :
    R = S := by
  apply ContinuousLinearMap.ext
  intro y
  exact (hS (R y) y).mp ((hR (R y) y).mpr rfl)

theorem resolvent_identity (a : ι → ℝ) (z w : ℂ)
    (R S : Hilbert ι →L[ℂ] Hilbert ι)
    (hR : ResolventInverse a z R) (hS : ResolventInverse a w S) :
    R - S = (z - w) • (R.comp S) := by
  obtain ⟨δ, hδ, hd⟩ := separated_of_inverse a z R hR
  obtain ⟨ε, hε, he⟩ := separated_of_inverse a w S hS
  apply ContinuousLinearMap.ext
  intro y
  apply lp.ext
  funext i
  change R y i - S y i = (z - w) * R (S y) i
  rw [inverse_readout a z R hR y i, inverse_readout a z R hR (S y) i,
    inverse_readout a w S hS y i]
  field_simp [gap_ne_zero a z δ hδ hd i, gap_ne_zero a w ε hε he i] <;> ring

theorem nonreal_resolvent (a : ι → ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ∃ R : Hilbert ι →L[ℂ] Hilbert ι,
      ResolventInverse a z R ∧ ‖R‖ ≤ |z.im|⁻¹ := by
  have hp : 0 < |z.im| := abs_pos.mpr hz
  have hd (i : ι) : |z.im| ≤ ‖(a i : ℂ) - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm ((a i : ℂ) - z)
  exact ⟨resolventOfGap a z |z.im| hp hd,
    resolventOfGap_inverse a z |z.im| hp hd,
    resolventOfGap_norm a z |z.im| hp hd⟩

/-- Spectrum via the complement of the bounded resolvent set. -/
def graphSpectrum (a : ι → ℝ) : Set ℂ := {z | ¬ ResolventAt a z}

theorem GRAPH_SPECTRUM_EQ_CLOSURE (a : ι → ℝ) :
    graphSpectrum a = closure (Set.range fun i => (a i : ℂ)) := by
  classical
  ext z
  change (¬ ResolventAt a z) ↔ z ∈ closure (Set.range fun i => (a i : ℂ))
  rw [RESOLVENT_IFF_SEPARATED, Metric.mem_closure_range_iff]
  constructor
  · intro h ε hε
    by_contra hn
    apply h
    refine ⟨ε, hε, ?_⟩
    intro i
    apply le_of_not_gt
    intro hi
    exact hn ⟨i, by simpa [dist_eq_norm, norm_sub_rev] using hi⟩
  · intro h hs
    obtain ⟨δ, hδ, hd⟩ := hs
    obtain ⟨i, hi⟩ := h δ hδ
    exact (not_lt_of_ge (hd i)) (by simpa [dist_eq_norm, norm_sub_rev] using hi)

def criticalOrdinateSet (D : PoissonLelong.Datum) : Set ℂ :=
  {z | z.im = 0 ∧ D.F (z * Complex.I) = 0}

theorem criticalOrdinateSet_closed (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) :
    IsClosed (criticalOrdinateSet D) := by
  have hc : Continuous (fun z : ℂ => D.F (z * Complex.I)) :=
    A.entire.continuous.comp (continuous_id.mul continuous_const)
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_eq hc continuous_const)

theorem ordinateRange_eq_criticalOrdinateSet
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    Set.range (fun i : ZeroCopy D => (ordinate D i : ℂ)) = criticalOrdinateSet D := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    change ((i.1 : ℂ).im = 0) ∧ D.F ((i.1 : ℂ) * Complex.I) = 0
    have hm : 0 < D.multiplicity (Complex.mk 0 i.1) :=
      lt_of_le_of_lt (Nat.zero_le _) i.2.isLt
    have hf := (A.multiplicity_exact _).mpr hm
    have hI : (i.1 : ℂ) * Complex.I = Complex.mk 0 i.1 := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    exact ⟨by simp, by rw [hI]; exact hf⟩
  · rintro ⟨him, hf⟩
    have hI : z * Complex.I = Complex.mk 0 z.re := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, him]
    have hm : 0 < D.multiplicity (Complex.mk 0 z.re) :=
      (A.multiplicity_exact _).mp (by simpa only [hI] using hf)
    refine ⟨⟨z.re, ⟨0, hm⟩⟩, ?_⟩
    change (z.re : ℂ) = z
    apply Complex.ext <;> simp [him]

theorem ZERO_GRAPH_SPECTRUM_EQ_CRITICAL_ORDINATES
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    graphSpectrum (ordinate D) = criticalOrdinateSet D := by
  rw [GRAPH_SPECTRUM_EQ_CLOSURE, ordinateRange_eq_criticalOrdinateSet D A,
    (criticalOrdinateSet_closed D A).closure_eq]

theorem ZERO_GRAPH_SPECTRUM_IFF_COMPLETED_ZERO
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) (z : ℂ) :
    z ∈ graphSpectrum (ordinate D) ↔ D.F (z * Complex.I) = 0 := by
  rw [ZERO_GRAPH_SPECTRUM_EQ_CRITICAL_ORDINATES D A]
  constructor
  · intro hz
    exact hz.2
  · intro hz
    have hl := (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D A).mp h
      (z * Complex.I) hz
    have him : z.im = 0 := by
      simp [Complex.mul_re] at hl
    exact ⟨him, hz⟩

end MasterPackage.LanglandsDiagonalResolvent

#print axioms MasterPackage.LanglandsDiagonalResolvent.resolventOfGap_inverse
#print axioms MasterPackage.LanglandsDiagonalResolvent.RESOLVENT_IFF_SEPARATED
#print axioms MasterPackage.LanglandsDiagonalResolvent.resolvent_identity
#print axioms MasterPackage.LanglandsDiagonalResolvent.nonreal_resolvent
#print axioms MasterPackage.LanglandsDiagonalResolvent.GRAPH_SPECTRUM_EQ_CLOSURE
#print axioms MasterPackage.LanglandsDiagonalResolvent.ZERO_GRAPH_SPECTRUM_IFF_COMPLETED_ZERO
