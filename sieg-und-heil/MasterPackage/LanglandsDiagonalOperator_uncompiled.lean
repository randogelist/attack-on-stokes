import MasterPackage.LanglandsSpectralMeasure_uncompiled
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace MasterPackage.LanglandsDiagonalOperator

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsAHVRCompletion LanglandsSpectralMeasure

/-!
SOURCE PREPARED / UNCOMPILED.

A genuine zero-derived diagonal Hilbert-space graph, with unrestricted real
eigenvalues, rather than an abstract selfAdjointPredicate. It is not the
historical prime-side AHVR operator. We use the standard adjoint-graph
definition (inner product conjugate-linear in its first argument).
The zero-copy multiplicity is not encoded by weighting a single eigenvector.
-/

abbrev Hilbert (ι : Type) := lp (fun _ : ι => ℂ) 2

def Graph {ι : Type} (a : ι → ℝ) (x y : Hilbert ι) : Prop :=
  ∀ i, y i = (a i : ℂ) * x i

def Domain {ι : Type} (a : ι → ℝ) : Set (Hilbert ι) :=
  {x | ∃ y : Hilbert ι, Graph a x y}

def AdjointGraph {ι : Type} (a : ι → ℝ) (u v : Hilbert ι) : Prop :=
  ∀ x y : Hilbert ι, Graph a x y → inner ℂ y u = inner ℂ x v

theorem graph_functional {ι : Type} (a : ι → ℝ)
    {x y z : Hilbert ι} (hy : Graph a x y) (hz : Graph a x z) : y = z := by
  apply lp.ext
  funext i
  exact (hy i).trans (hz i).symm

theorem graph_zero {ι : Type} (a : ι → ℝ) :
    Graph a (0 : Hilbert ι) 0 := by
  intro i
  change (0 : ℂ) = (a i : ℂ) * 0
  simp

theorem graph_add {ι : Type} (a : ι → ℝ)
    {x y u v : Hilbert ι} (h : Graph a x y) (g : Graph a u v) :
    Graph a (x + u) (y + v) := by
  intro i
  change y i + v i = (a i : ℂ) * (x i + u i)
  rw [h i, g i, mul_add]

theorem graph_smul {ι : Type} (a : ι → ℝ) (c : ℂ)
    {x y : Hilbert ι} (h : Graph a x y) : Graph a (c • x) (c • y) := by
  intro i
  change c * y i = (a i : ℂ) * (c * x i)
  rw [h i]
  ring

theorem graph_single {ι : Type} [DecidableEq ι] (a : ι → ℝ)
    (i : ι) (z : ℂ) :
    Graph a (lp.single 2 i z) (lp.single 2 i ((a i : ℂ) * z)) := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self]
  · simp [lp.single_apply_ne 2 i _ h]

/-- Every finite-coordinate truncation belongs to the maximal multiplication
domain. This domain is dense by the actual Hilbert-space sum of singles. -/
theorem graph_domain_dense {ι : Type} (a : ι → ℝ) : Dense (Domain a) := by
  classical
  intro x
  have hs : HasSum (fun i : ι => lp.single 2 i (x i)) x :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  apply mem_closure_of_tendsto hs
  apply Eventually.of_forall
  intro s
  refine ⟨∑ i ∈ s, lp.single 2 i ((a i : ℂ) * x i), ?_⟩
  intro j
  rw [lp.coeFn_sum, lp.coeFn_sum]
  simp only [Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact graph_single a i (x i) j

/-- Each coordinate graph is closed, hence their full intersection is closed. -/
theorem graph_closed {ι : Type} (a : ι → ℝ) :
    IsClosed {p : Hilbert ι × Hilbert ι | Graph a p.1 p.2} := by
  have he : {p : Hilbert ι × Hilbert ι | Graph a p.1 p.2} =
      ⋂ i : ι, {p : Hilbert ι × Hilbert ι | p.2 i = (a i : ℂ) * p.1 i} := by
    ext p
    simp [Graph]
  rw [he]
  apply isClosed_iInter
  intro i
  have hc : Continuous (fun x : Hilbert ι => x i) :=
    (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i).continuous
  exact isClosed_eq (hc.comp continuous_snd)
    (continuous_const.mul (hc.comp continuous_fst))

/-- Exact equality with the adjoint graph. The reverse implication tests
against every coordinate vector, so it proves maximality, not just symmetry. -/
theorem graph_iff_adjoint {ι : Type} (a : ι → ℝ) (u v : Hilbert ι) :
    Graph a u v ↔ AdjointGraph a u v := by
  constructor
  · intro h x y g
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [g i, h i, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, RCLike.conj_ofReal]
    ring
  · intro h i
    classical
    have he := h _ _ (graph_single a i (1 : ℂ))
    rw [lp.inner_single_left, lp.inner_single_left] at he
    simpa [RCLike.inner_apply, mul_comm] using he.symm

/-- The actual closed linear graph of the maximal real diagonal operator.
Density and equality with its Hilbert adjoint are theoremic. -/
def diagonalSubmodule {ι : Type} (a : ι → ℝ) :
    Submodule ℂ (Hilbert ι × Hilbert ι) where
  carrier := {p | Graph a p.1 p.2}
  zero_mem' := graph_zero a
  add_mem' := fun hx hy => graph_add a hx hy
  smul_mem' := fun c _ hx => graph_smul a c hx

abbrev ZeroCopy (D : PoissonLelong.Datum) :=
  Σ t : ℝ, Fin (D.multiplicity (Complex.mk 0 t))

abbrev ZeroHilbert (D : PoissonLelong.Datum) := Hilbert (ZeroCopy D)

def ordinate (D : PoissonLelong.Datum) (i : ZeroCopy D) : ℝ := i.1

def zeroGraph (D : PoissonLelong.Datum) :
    Submodule ℂ (ZeroHilbert D × ZeroHilbert D) :=
  diagonalSubmodule (ordinate D)

/-- The eigenspace at t consists exactly of vectors supported on the
multiplicity copies of that ordinate. -/
def ordinateEigenspace (D : PoissonLelong.Datum) (t : ℝ) :
    Submodule ℂ (ZeroHilbert D) where
  carrier := {x | ∀ i : ZeroCopy D, i.1 ≠ t → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    change c * x i = 0
    rw [hx i hi, mul_zero]

theorem mem_eigenspace_iff_graph (D : PoissonLelong.Datum)
    (t : ℝ) (x : ZeroHilbert D) :
    x ∈ ordinateEigenspace D t ↔ Graph (ordinate D) x ((t : ℂ) • x) := by
  constructor
  · intro h i
    change (t : ℂ) * x i = (i.1 : ℂ) * x i
    by_cases he : i.1 = t
    · rw [he]
    · rw [h i he, mul_zero, mul_zero]
  · intro h i hi
    have he := h i
    change (t : ℂ) * x i = (i.1 : ℂ) * x i at he
    have hn : (i.1 : ℂ) - (t : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hi)
    have hz : ((i.1 : ℂ) - (t : ℂ)) * x i = 0 := by
      rw [sub_mul, ← he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left hn

def extendFiber (D : PoissonLelong.Datum) (t : ℝ)
    (v : Fin (D.multiplicity (Complex.mk 0 t)) → ℂ) : ZeroHilbert D := by
  classical
  exact ∑ k, lp.single 2 (Sigma.mk t k : ZeroCopy D) (v k)

theorem extendFiber_same (D : PoissonLelong.Datum) (t : ℝ)
    (v : Fin (D.multiplicity (Complex.mk 0 t)) → ℂ)
    (k : Fin (D.multiplicity (Complex.mk 0 t))) :
    extendFiber D t v (Sigma.mk t k) = v k := by
  classical
  unfold extendFiber
  rw [lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · exact lp.single_apply_self 2 _ _
  · intro j _ hj
    apply lp.single_apply_ne
    intro he
    exact hj (by simpa using he.symm)
  · intro hk
    exact False.elim (hk (Finset.mem_univ _))

theorem extendFiber_other (D : PoissonLelong.Datum) (t : ℝ)
    (v : Fin (D.multiplicity (Complex.mk 0 t)) → ℂ)
    (i : ZeroCopy D) (hi : i.1 ≠ t) :
    extendFiber D t v i = 0 := by
  classical
  unfold extendFiber
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply lp.single_apply_ne
  intro he
  exact hi (congrArg Sigma.fst he)

/-- Actual linear isomorphism with one independent coordinate per zero copy.
This gives eigenspace dimension, rather than a scalar spectral atom weight. -/
def eigenspaceEquiv (D : PoissonLelong.Datum) (t : ℝ) :
    ordinateEigenspace D t ≃ₗ[ℂ] (Fin (D.multiplicity (Complex.mk 0 t)) → ℂ) where
  toFun x k := (x : ZeroHilbert D) (Sigma.mk t k)
  invFun v := ⟨extendFiber D t v, extendFiber_other D t v⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply lp.ext
    funext i
    rcases i with ⟨s, k⟩
    by_cases h : s = t
    · subst s
      exact extendFiber_same D t _ k
    · exact (extendFiber_other D t _ ⟨s,k⟩ h).trans (x.property ⟨s,k⟩ h).symm
  right_inv := by
    intro v
    funext k
    exact extendFiber_same D t v k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem eigenspace_finrank (D : PoissonLelong.Datum) (t : ℝ) :
    Module.finrank ℂ (ordinateEigenspace D t) = D.multiplicity (Complex.mk 0 t) := by
  rw [(eigenspaceEquiv D t).finrank_eq]
  exact Module.finrank_fin_fun

theorem eigenspace_positive_iff_zero
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) (t : ℝ) :
    0 < Module.finrank ℂ (ordinateEigenspace D t) ↔ D.F (Complex.mk 0 t) = 0 := by
  rw [eigenspace_finrank]
  exact (A.multiplicity_exact _).symm

theorem eigenspace_dimension_eq_atom
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) (t : ℝ) :
    (Module.finrank ℂ (ordinateEigenspace D t) : ℝ≥0∞) = criticalTraceMeasure D {t} := by
  rw [eigenspace_finrank, criticalTrace_singleton_multiplicity D A t]

/-- Exact abstract-operator-free diagonal receiving packet. The supplied
analytic divisor and its zero multiplicities remain the input. -/
structure DiagonalCertificate (D : PoissonLelong.Datum) : Prop where
  dense : Dense (Domain (ordinate D))
  closed : IsClosed {p : ZeroHilbert D × ZeroHilbert D | Graph (ordinate D) p.1 p.2}
  functional : ∀ x y z, Graph (ordinate D) x y → Graph (ordinate D) x z → y = z
  selfAdjoint : ∀ u v, Graph (ordinate D) u v ↔ AdjointGraph (ordinate D) u v
  exactEigenspaces : ∀ t x,
    x ∈ ordinateEigenspace D t ↔ Graph (ordinate D) x ((t : ℂ) • x)
  atomDimensions : ∀ t,
    (Module.finrank ℂ (ordinateEigenspace D t) : ℝ≥0∞) = fullOrdinateMeasure D {t}

theorem diagonalCertificateOfConservation
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) : DiagonalCertificate D where
  dense := graph_domain_dense _
  closed := graph_closed _
  functional := fun _ _ _ => graph_functional _
  selfAdjoint := graph_iff_adjoint _
  exactEigenspaces := mem_eigenspace_iff_graph D
  atomDimensions := by
    intro t
    rw [← criticalTrace_eq_fullOrdinate_of_conservation D A h]
    exact eigenspace_dimension_eq_atom D A t

/-- Prime statistics already aligned with the AHVRPNT family reconstruct
the full ordinate counting measure under the common spectral coordinate.
No nonprincipal PrincipalAHVR object is required for this zero-derived model. -/
theorem root_prime_reconstruction
    (P : IndependentLanglandsClosure.Providers)
    (A : CompletionStatisticAlignment P.context P.langlands)
    (h : IndependentLanglandsClosure.Root P)
    (i : P.context.langlandsFamily.Datum) (f : TestFunction) :
    Tendsto (fun X : ℕ => P.context.langlandsFamily.primeStatistic i X f)
      atTop (𝓝 (∫ t : ℝ, f t ∂(fullOrdinateMeasure (P.langlands.globalAdapter.data i)))) := by
  have hg := (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    P.context.langlandsFamily P.langlands.globalAdapter).mpr
    ((LanglandsIntegration.UNIVERSAL_PLSI_IFF_GRAND_RH
      P.context P.langlands P.grandEmbedding).mp h.1)
  rw [← criticalTrace_eq_fullOrdinate_of_conservation
    (P.langlands.globalAdapter.data i) (P.langlands.globalAdapter.analytic i) (hg i)]
  simpa only [A.prime_eq] using
    (AHVRPNT_FAMILY_RECONSTRUCTION P.langlands.ahvrpntExtension i f)

theorem ROOT_TO_DIAGONAL_CERTIFICATES
    (P : IndependentLanglandsClosure.Providers)
    (h : IndependentLanglandsClosure.Root P) :
    ∀ i, DiagonalCertificate (P.langlands.globalAdapter.data i) := by
  have hg := (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    P.context.langlandsFamily P.langlands.globalAdapter).mpr
    ((LanglandsIntegration.UNIVERSAL_PLSI_IFF_GRAND_RH
      P.context P.langlands P.grandEmbedding).mp h.1)
  intro i
  exact diagonalCertificateOfConservation
    (P.langlands.globalAdapter.data i) (P.langlands.globalAdapter.analytic i) (hg i)

theorem ROOT_IFF_CONSEQUENCES_AND_DIAGONAL_CERTIFICATES
    (P : IndependentLanglandsClosure.Providers) (X : IndependentLanglandsClosure.Coverage P) :
    IndependentLanglandsClosure.Root P ↔
      IndependentLanglandsClosure.Consequences P X ∧
        (∀ i, DiagonalCertificate (P.langlands.globalAdapter.data i)) :=
  ⟨fun h => ⟨IndependentLanglandsClosure.ROOT_TO_CONSEQUENCES P X h,
      ROOT_TO_DIAGONAL_CERTIFICATES P h⟩,
    fun h => (IndependentLanglandsClosure.ROOT_IFF_CONSEQUENCES P X).mpr h.1⟩

end MasterPackage.LanglandsDiagonalOperator

#print axioms MasterPackage.LanglandsDiagonalOperator.graph_closed
#print axioms MasterPackage.LanglandsDiagonalOperator.graph_domain_dense
#print axioms MasterPackage.LanglandsDiagonalOperator.graph_iff_adjoint
#print axioms MasterPackage.LanglandsDiagonalOperator.eigenspace_finrank
#print axioms MasterPackage.LanglandsDiagonalOperator.ROOT_TO_DIAGONAL_CERTIFICATES
#print axioms MasterPackage.LanglandsDiagonalOperator.ROOT_IFF_CONSEQUENCES_AND_DIAGONAL_CERTIFICATES
