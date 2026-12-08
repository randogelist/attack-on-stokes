import MasterPackage.ScalarGPDefect_uncompiled
import MasterPackage.CofinalLiteralEdges_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.CofinalScalarChallengers_uncompiled

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open ZeroLineSectorGPRib
open AffineCorrelationSectorGPRib
open GoldbachSectorGPRib
open CofinalLiteralEdges
open ScalarGPDefect_uncompiled
open NativeCayleyMinimalAX
open AffineSingularSeriesConvergenceV34

/-! UNCOMPILED. Arbitrarily small defects at arbitrarily late cutoffs
are sufficient for the four qualitative challengers. This is weaker than
full scalar convergence and does not assert sharp AHVRPNT or full HL. -/

def ArbitrarilySmall (f : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, R ≤ n ∧ f n < ε

theorem ARBITRARILY_SMALL_IFF_COFINAL_ZERO (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ArbitrarilySmall f ↔
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        Tendsto (fun j => f (φ j)) atTop (𝓝 0) := by
  constructor
  · intro h
    let φ : ℕ → ℕ := fun j => Classical.choose (h j (budget j) (budget_pos j))
    have hφ (j : ℕ) : j ≤ φ j ∧ f (φ j) < budget j :=
      Classical.choose_spec (h j (budget j) (budget_pos j))
    refine ⟨φ, ?_, ?_⟩
    · apply tendsto_atTop.2
      intro b
      exact eventually_atTop.2 ⟨b, fun j hj => hj.trans (hφ j).1⟩
    · have hb : Tendsto budget atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_zero_of_nonneg_le (fun j => hf (φ j))
        (fun j => (hφ j).2.le) hb
  · rintro ⟨φ, hφ, hlim⟩ R ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    let j := max J K
    have hd := hK j (le_max_right J K)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf (φ j))] at hd
    exact ⟨φ j, hJ j (le_max_left J K), hd⟩

def tripleDefect (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U) (r : ℕ) : ℝ :=
  sectorDefect (zeroLineTraceData AX.AX_CAYLEY_STRUCTURAL U P) .zeroLine r +
    sectorDefect affineCorrelationTraceData .affineCorrelation r +
    sectorDefect goldbachPrefixTraceData .goldbachReflection r

theorem tripleDefect_nonneg (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U) (r : ℕ) : 0 ≤ tripleDefect U AX P r := by
  unfold tripleDefect
  exact add_nonneg (add_nonneg (sectorDefect_nonneg _ _ _)
    (sectorDefect_nonneg _ _ _)) (sectorDefect_nonneg _ _ _)

theorem COFINAL_SCALAR_ZERO_TO_COFINAL_THREE_TRACES
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (h : ArbitrarilySmall (tripleDefect U AX P)) :
    COFINAL_THREE_LITERAL_TRACE_ROOT U AX P := by
  obtain ⟨φ, hφ, hlim⟩ :=
    (ARBITRARILY_SMALL_IFF_COFINAL_ZERO _ (tripleDefect_nonneg U AX P)).mp h
  let Z := zeroLineTraceData AX.AX_CAYLEY_STRUCTURAL U P
  have hz (r : ℕ) := sectorDefect_nonneg Z .zeroLine r
  have ha (r : ℕ) := sectorDefect_nonneg affineCorrelationTraceData .affineCorrelation r
  have hg (r : ℕ) := sectorDefect_nonneg goldbachPrefixTraceData .goldbachReflection r
  have hZ : Tendsto (fun j => sectorDefect Z .zeroLine (φ j)) atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_le (fun j => hz (φ j)) _ hlim
    intro j
    change sectorDefect Z .zeroLine (φ j) ≤ tripleDefect U AX P (φ j)
    unfold tripleDefect
    change sectorDefect Z .zeroLine (φ j) ≤
      sectorDefect Z .zeroLine (φ j) +
      sectorDefect affineCorrelationTraceData .affineCorrelation (φ j) +
      sectorDefect goldbachPrefixTraceData .goldbachReflection (φ j)
    linarith [ha (φ j), hg (φ j)]
  have hA : Tendsto (fun j => sectorDefect affineCorrelationTraceData
      .affineCorrelation (φ j)) atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_le (fun j => ha (φ j)) _ hlim
    intro j
    unfold tripleDefect
    change _ ≤ sectorDefect Z .zeroLine (φ j) +
      sectorDefect affineCorrelationTraceData .affineCorrelation (φ j) +
      sectorDefect goldbachPrefixTraceData .goldbachReflection (φ j)
    linarith [hz (φ j), hg (φ j)]
  have hG : Tendsto (fun j => sectorDefect goldbachPrefixTraceData
      .goldbachReflection (φ j)) atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_le (fun j => hg (φ j)) _ hlim
    intro j
    unfold tripleDefect
    change _ ≤ sectorDefect Z .zeroLine (φ j) +
      sectorDefect affineCorrelationTraceData .affineCorrelation (φ j) +
      sectorDefect goldbachPrefixTraceData .goldbachReflection (φ j)
    linarith [hz (φ j), ha (φ j)]
  exact ⟨φ, hφ, (COFINAL_GP_IFF_SCALAR_ZERO Z .zeroLine φ hφ).mpr hZ,
    (COFINAL_GP_IFF_SCALAR_ZERO affineCorrelationTraceData .affineCorrelation φ hφ).mpr hA,
    (COFINAL_GP_IFF_SCALAR_ZERO goldbachPrefixTraceData .goldbachReflection φ hφ).mpr hG⟩

theorem COFINAL_THREE_TRACES_TO_ARBITRARILY_SMALL_SCALAR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (h : COFINAL_THREE_LITERAL_TRACE_ROOT U AX P) :
    ArbitrarilySmall (tripleDefect U AX P) := by
  obtain ⟨φ, hφ, hz, ha, hg⟩ := h
  apply (ARBITRARILY_SMALL_IFF_COFINAL_ZERO _ (tripleDefect_nonneg U AX P)).mpr
  refine ⟨φ, hφ, ?_⟩
  have hZ := (COFINAL_GP_IFF_SCALAR_ZERO
    (zeroLineTraceData AX.AX_CAYLEY_STRUCTURAL U P) .zeroLine φ hφ).mp hz
  have hA := (COFINAL_GP_IFF_SCALAR_ZERO
    affineCorrelationTraceData .affineCorrelation φ hφ).mp ha
  have hG := (COFINAL_GP_IFF_SCALAR_ZERO
    goldbachPrefixTraceData .goldbachReflection φ hφ).mp hg
  simpa [tripleDefect] using (hZ.add hA).add hG

theorem COFINAL_SCALAR_IFF_THREE_TRACES
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U) :
    ArbitrarilySmall (tripleDefect U AX P) ↔
      COFINAL_THREE_LITERAL_TRACE_ROOT U AX P :=
  ⟨COFINAL_SCALAR_ZERO_TO_COFINAL_THREE_TRACES U AX P,
    COFINAL_THREE_TRACES_TO_ARBITRARILY_SMALL_SCALAR U AX P⟩

theorem COFINAL_SCALAR_TO_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ZeroLineTaskPresentation U)
    (h : ArbitrarilySmall (tripleDefect U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH :=
  NATIVE_CAYLEY_COFINAL_THREE_TRACES_TO_FOUR_CHALLENGERS U P
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
    (COFINAL_SCALAR_ZERO_TO_COFINAL_THREE_TRACES
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P h)

end MasterPackage.CofinalScalarChallengers_uncompiled
