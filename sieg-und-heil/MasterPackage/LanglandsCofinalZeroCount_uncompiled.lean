import MasterPackage.LanglandsHilbertSchmidtSaturation_uncompiled
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace MasterPackage.LanglandsCofinalZeroCount

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsDiagonalOperator LanglandsDiagonalResolvent
open LanglandsResolventArithmetic LanglandsHilbertSchmidtSaturation
open IndependentLanglandsClosure LanglandsIntegration

/-!
SOURCE PREPARED / UNCOMPILED.

A cofinal family of exact positive Hadamard decompositions detects the
total off-axis zero multiplicity. Finite off-axis sets yield a finite
integer limit; infinite off-axis sets yield divergence to +infinity.
Reflection supplies a gap of at least two for every nonzero finite count.

The cofinal decomposition is an explicit additional analytic provider,
not a consequence of the single-anchor decomposition or of the master.
-/

def offAxisZeros (D : PoissonLelong.Datum) : Set PoissonLelong.Plane :=
  {p | p.1 ≠ 0 ∧ D.F (Complex.mk p.1 p.2) = 0}

def planeMultiplicity (D : PoissonLelong.Datum) (p : PoissonLelong.Plane) : ℕ :=
  D.multiplicity (Complex.mk p.1 p.2)

def finiteMass (D : PoissonLelong.Datum) (S : Finset PoissonLelong.Plane) : ℝ :=
  ∑ p ∈ S, (planeMultiplicity D p : ℝ)

def finiteKernelSum (D : PoissonLelong.Datum)
    (S : Finset PoissonLelong.Plane) (B : ℝ) : ℝ :=
  ∑ p ∈ S, (planeMultiplicity D p : ℝ) * (B * offAxisWeight B p)

def scaledDefect (D : PoissonLelong.Datum) (B : ℝ) : ℝ :=
  B * resolventExhaustionDefect D B

structure CofinalAnchors (D : PoissonLelong.Datum) where
  anchor : ℕ → ℝ
  cofinal : Tendsto anchor atTop atTop
  decomposition : ∀ n, ResolventDecomposition D (anchor n)

theorem scaledDefect_nonneg (D : PoissonLelong.Datum) (B : ℝ)
    (H : ResolventDecomposition D B) : 0 ≤ scaledDefect D B :=
  mul_nonneg H.anchor_pos.le (AHVR_RESOLVENT_DEFECT_NONNEG D B H)

theorem planeMultiplicity_pos (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) {p : PoissonLelong.Plane}
    (hp : p ∈ offAxisZeros D) : 0 < planeMultiplicity D p :=
  (A.multiplicity_exact _).mp hp.2

theorem finiteMass_ge_card (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (S : Finset PoissonLelong.Plane)
    (hS : (S : Set PoissonLelong.Plane) ⊆ offAxisZeros D) :
    (S.card : ℝ) ≤ finiteMass D S := by
  calc
    (S.card : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by simp
    _ ≤ finiteMass D S := by
      unfold finiteMass
      apply Finset.sum_le_sum
      intro p hp
      exact_mod_cast (Nat.succ_le_of_lt (planeMultiplicity_pos D A (hS hp)))

theorem finiteMass_natCast (D : PoissonLelong.Datum)
    (S : Finset PoissonLelong.Plane) :
    finiteMass D S = ((∑ p ∈ S, planeMultiplicity D p : ℕ) : ℝ) := by
  simp [finiteMass]

/-- Every fixed off-axis atom has unit normalized kernel in the large-anchor
limit. There is no uniform approximation over the unbounded zero set. -/
theorem NORMALIZED_OFF_AXIS_KERNEL_TENDSTO_ONE
    (p : PoissonLelong.Plane) (hp : p.1 ≠ 0) :
    Tendsto (fun B : ℝ => B * offAxisWeight B p) atTop (𝓝 1) := by
  have hb : Tendsto (fun B : ℝ => p.1 / B) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.1) atTop (𝓝 p.1)).div_atTop tendsto_id
  have ht : Tendsto (fun B : ℝ => p.2 / B) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.2) atTop (𝓝 p.2)).div_atTop tendsto_id
  have hn : Tendsto (fun B : ℝ => 1 - p.1 / B) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub hb
  have hd : Tendsto (fun B : ℝ => (1 - p.1 / B)^2 + (p.2 / B)^2)
      atTop (𝓝 1) := by
    simpa using (hn.pow 2).add (ht.pow 2)
  have hfrac : Tendsto (fun B : ℝ =>
      (1 - p.1 / B) / ((1 - p.1 / B)^2 + (p.2 / B)^2)) atTop (𝓝 1) := by
    simpa using hn.div hd (by norm_num : (1 : ℝ) ≠ 0)
  apply hfrac.congr'
  filter_upwards [eventually_gt_atTop (max 0 p.1)] with B hB
  have hpos : 0 < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hleft : p.1 < B := lt_of_le_of_lt (le_max_right _ _) hB
  have hd1 : 0 < (B - p.1)^2 + p.2^2 := by positivity
  have hnum : 1 - p.1 / B = (B - p.1) / B := by
    field_simp [ne_of_gt hpos] <;> ring
  have hd2 : 0 < (1 - p.1 / B)^2 + (p.2 / B)^2 := by
    rw [hnum]
    positivity
  rw [offAxisWeight, if_pos ⟨hp, hleft⟩]
  field_simp [ne_of_gt hpos, ne_of_gt hd1, ne_of_gt hd2] <;> ring

theorem FINITE_KERNEL_SUM_TENDSTO_MASS (D : PoissonLelong.Datum)
    (S : Finset PoissonLelong.Plane)
    (hS : (S : Set PoissonLelong.Plane) ⊆ offAxisZeros D) :
    Tendsto (finiteKernelSum D S) atTop (𝓝 (finiteMass D S)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [finiteKernelSum, finiteMass] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  | @insert p S hp ih =>
      have hpz : p ∈ offAxisZeros D := hS (Finset.mem_insert_self _ _)
      have hs : (S : Set PoissonLelong.Plane) ⊆ offAxisZeros D :=
        fun q hq => hS (Finset.mem_insert_of_mem hq)
      have ht := (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => (planeMultiplicity D p : ℝ)) atTop
            (𝓝 (planeMultiplicity D p : ℝ))).mul
        (NORMALIZED_OFF_AXIS_KERNEL_TENDSTO_ONE p hpz.1)
      simpa [finiteKernelSum, finiteMass, Finset.sum_insert hp] using ht.add (ih hs)

theorem atomMassReal (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (p : PoissonLelong.Plane) :
    D.divisor.real {p} = (planeMultiplicity D p : ℝ) := by
  rcases p with ⟨b,t⟩
  have h := A.atom_multiplicity (Complex.mk b t)
  change D.divisor {(b,t)} = (D.multiplicity (Complex.mk b t) : ℝ≥0∞) at h
  simp only [measureReal_def, h, ENNReal.toReal_natCast, planeMultiplicity]

theorem finiteKernelSum_eq_restricted_integral (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (B : ℝ)
    (H : ResolventDecomposition D B) (S : Finset PoissonLelong.Plane) :
    finiteKernelSum D S B =
      B * (∫ p in (S : Set PoissonLelong.Plane), offAxisWeight B p ∂D.divisor) := by
  rw [setIntegral_finset S H.off_axis_integrable.integrableOn]
  simp only [atomMassReal D A, smul_eq_mul, finiteKernelSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Finite subcollections give genuine lower bounds on the full deficit. -/
theorem FINITE_KERNEL_SUM_LE_SCALED_DEFECT (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (B : ℝ)
    (H : ResolventDecomposition D B) (S : Finset PoissonLelong.Plane) :
    finiteKernelSum D S B ≤ scaledDefect D B := by
  rw [finiteKernelSum_eq_restricted_integral D A B H S, scaledDefect, H.hadamard]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (offAxisWeight_nonneg B)) H.off_axis_integrable)
    H.anchor_pos.le

/-- If the finite collection contains every off-axis zero, the lower bound
is exact. Off-zero measure is null and on-axis kernel is zero. -/
theorem FINITE_EXHAUSTION_EQ_SCALED_DEFECT (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (B : ℝ)
    (H : ResolventDecomposition D B) (S : Finset PoissonLelong.Plane)
    (hS : (S : Set PoissonLelong.Plane) = offAxisZeros D) :
    finiteKernelSum D S B = scaledDefect D B := by
  classical
  have hz : ∀ᵐ p ∂D.divisor, D.F (Complex.mk p.1 p.2) = 0 := by
    rw [ae_iff]
    exact A.offzero_null
  have he : offAxisWeight B =ᵐ[D.divisor]
      (S : Set PoissonLelong.Plane).indicator (offAxisWeight B) := by
    filter_upwards [hz] with p hp
    by_cases hm : p ∈ (S : Set PoissonLelong.Plane)
    · simp [Set.indicator, hm]
    · have haxis : p.1 = 0 := by
        by_contra hn
        apply hm
        rw [hS]
        exact ⟨hn, hp⟩
      simp [Set.indicator, hm, offAxisWeight, haxis]
  have hi : (∫ p, offAxisWeight B p ∂D.divisor) =
      ∫ p in (S : Set PoissonLelong.Plane), offAxisWeight B p ∂D.divisor := by
    rw [← integral_indicator S.measurableSet]
    exact integral_congr_ae he
  rw [finiteKernelSum_eq_restricted_integral D A B H S, scaledDefect, H.hadamard, hi]

theorem eventual_gt_of_finite_mass (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (E : CofinalAnchors D)
    (S : Finset PoissonLelong.Plane)
    (hS : (S : Set PoissonLelong.Plane) ⊆ offAxisZeros D)
    (c : ℝ) (hc : c < finiteMass D S) :
    ∀ᶠ n in atTop, c < scaledDefect D (E.anchor n) := by
  have ht := (FINITE_KERNEL_SUM_TENDSTO_MASS D S hS).comp E.cofinal
  have he := ht.eventually (Ioi_mem_nhds hc)
  filter_upwards [he] with n hn
  exact lt_of_lt_of_le hn
    (FINITE_KERNEL_SUM_LE_SCALED_DEFECT D A _ (E.decomposition n) S)

/-- Exact finite multiplicity count, including the zero-count case. -/
theorem COFINAL_FINITE_ZERO_COUNT (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (E : CofinalAnchors D)
    (S : Finset PoissonLelong.Plane)
    (hS : (S : Set PoissonLelong.Plane) = offAxisZeros D) :
    Tendsto (fun n => scaledDefect D (E.anchor n)) atTop (𝓝 (finiteMass D S)) := by
  have ht := (FINITE_KERNEL_SUM_TENDSTO_MASS D S hS.le).comp E.cofinal
  apply ht.congr'
  exact Eventually.of_forall fun n =>
    FINITE_EXHAUSTION_EQ_SCALED_DEFECT D A _ (E.decomposition n) S hS

/-- For infinitely many off-axis zeros, arbitrarily large finite subcollections
force the normalized deficit to tend to +infinity, not just be unbounded. -/
theorem COFINAL_INFINITE_ZERO_COUNT (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (E : CofinalAnchors D)
    (hInf : (offAxisZeros D).Infinite) :
    Tendsto (fun n => scaledDefect D (E.anchor n)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro c
  obtain ⟨k, hk⟩ := exists_nat_gt c
  obtain ⟨S, hS, hcard⟩ := hInf.exists_subset_card_eq k
  have hc : c < finiteMass D S := by
    apply lt_of_lt_of_le hk
    simpa only [hcard] using finiteMass_ge_card D A S hS
  have hev := eventual_gt_of_finite_mass D A E S hS c hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun n hn => (hN n hn).le⟩

/-- Reflection makes the first possible nonzero off-axis count at least two. -/
theorem offAxis_reflected_pair (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (rho : ℂ)
    (hz : D.F rho = 0) (hoff : rho.re ≠ 0) :
    ∃ S : Finset PoissonLelong.Plane,
      (S : Set PoissonLelong.Plane) ⊆ offAxisZeros D ∧ S.card = 2 := by
  classical
  let p : PoissonLelong.Plane := (rho.re, rho.im)
  let q : PoissonLelong.Plane := (-rho.re, rho.im)
  have hp : p ∈ offAxisZeros D := by
    refine ⟨hoff, ?_⟩
    change D.F (Complex.mk rho.re rho.im) = 0
    simpa using hz
  have hq : q ∈ offAxisZeros D :=
    ⟨neg_ne_zero.mpr hoff, A.reflected_zero rho hz⟩
  have hneq : p ≠ q := by
    intro he
    have hh := congrArg Prod.fst he
    change rho.re = -rho.re at hh
    exact hoff (by linarith)
  refine ⟨{p,q}, ?_, by simp [hneq]⟩
  intro x hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact hp
  · exact hq

/-- A fixed margin strictly below two, visited cofinally. Merely requiring
infinitely many values < 2 without a fixed margin would be insufficient. -/
def CofinalSmallness (D : PoissonLelong.Datum) (E : CofinalAnchors D) : Prop :=
  ∃ c : ℝ, c < 2 ∧ ∃ᶠ n in atTop, scaledDefect D (E.anchor n) ≤ c

theorem COFINAL_SMALLNESS_IFF_CONSERVATION (D : PoissonLelong.Datum)
    (A : PoissonLelong.AnalyticProviders D) (E : CofinalAnchors D) :
    CofinalSmallness D E ↔ PoissonLelong.SpectralConservation D := by
  constructor
  · rintro ⟨c, hc, hfreq⟩
    apply (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D A).mpr
    intro rho hz
    by_contra hoff
    obtain ⟨S, hS, hcard⟩ := offAxis_reflected_pair D A rho hz hoff
    have hm : (2 : ℝ) ≤ finiteMass D S := by
      simpa [hcard] using finiteMass_ge_card D A S hS
    have hev := eventual_gt_of_finite_mass D A E S hS c (hc.trans_le hm)
    exact hfreq (hev.mono fun _ hn => not_le.mpr hn)
  · intro h
    have hz (n : ℕ) : resolventExhaustionDefect D (E.anchor n) = 0 :=
      (AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE D A _ (E.decomposition n)).mpr
        ((PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D A).mp h)
    refine ⟨0, by norm_num, ?_⟩
    exact (Eventually.of_forall fun n : ℕ => show scaledDefect D (E.anchor n) ≤ 0 by
      simp [scaledDefect, hz n]).frequently

theorem SCALED_DEFECT_EQ_HS_GAP
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    scaledDefect D B = B * (fullResolvent D B - B * columnEnergy D R) := by
  rw [ANCHOR_ENERGY_EQ_CRITICAL D A B H R hR, scaledDefect, resolventExhaustionDefect]

/-- Same exact global family as the strict Langlands master. -/
def FamilyCofinalSmallness (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : ∀ i : C.langlandsFamily.Datum, CofinalAnchors (M.globalAdapter.data i)) : Prop :=
  ∀ i, CofinalSmallness (M.globalAdapter.data i) (E i)

theorem FAMILY_COFINAL_SMALLNESS_IFF_GLOBAL_PLSI
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : ∀ i : C.langlandsFamily.Datum, CofinalAnchors (M.globalAdapter.data i)) :
    FamilyCofinalSmallness C M E ↔ GlobalConservation M.globalAdapter := by
  constructor
  · intro h i
    exact (COFINAL_SMALLNESS_IFF_CONSERVATION _ (M.globalAdapter.analytic i) (E i)).mp (h i)
  · intro h i
    exact (COFINAL_SMALLNESS_IFF_CONSERVATION _ (M.globalAdapter.analytic i) (E i)).mpr (h i)

theorem ROOT_IFF_COFINAL_SMALLNESS_AND_ARITHMETIC
    (P : Providers)
    (E : ∀ i : P.context.langlandsFamily.Datum, CofinalAnchors (P.langlands.globalAdapter.data i)) :
    Root P ↔ FamilyCofinalSmallness P.context P.langlands E ∧ arithmeticCoordinates P := by
  have he := (UNIVERSAL_PLSI_IFF_GRAND_RH P.context P.langlands P.grandEmbedding).trans
    ((PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH P.context.langlandsFamily
      P.langlands.globalAdapter).symm.trans
      (FAMILY_COFINAL_SMALLNESS_IFF_GLOBAL_PLSI P.context P.langlands E).symm)
  exact ⟨fun h => ⟨he.mp h.1, h.2⟩, fun h => ⟨he.mpr h.1, h.2⟩⟩

end MasterPackage.LanglandsCofinalZeroCount

#print axioms MasterPackage.LanglandsCofinalZeroCount.NORMALIZED_OFF_AXIS_KERNEL_TENDSTO_ONE
#print axioms MasterPackage.LanglandsCofinalZeroCount.COFINAL_FINITE_ZERO_COUNT
#print axioms MasterPackage.LanglandsCofinalZeroCount.COFINAL_INFINITE_ZERO_COUNT
#print axioms MasterPackage.LanglandsCofinalZeroCount.COFINAL_SMALLNESS_IFF_CONSERVATION
#print axioms MasterPackage.LanglandsCofinalZeroCount.ROOT_IFF_COFINAL_SMALLNESS_AND_ARITHMETIC
