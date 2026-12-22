import AHVRPrimeOrderTransfer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCanonical
import TheEndOfRH.LiteratureRH.Descent.ArtinPrimitiveCancellation

/-! Exact signed orders for a meromorphic Artin realization with an
all-level Dirichlet packet. Imprimitive Euler corrections are units.
The central ordinate and repeated and coincident zeros are included. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTOrders
open LanglandsAssembly TheEndOfRH TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open ProviderRH08Dirichlet DirichletAllLevels DirichletPrimitiveOrders ProviderRH08 AHVR.PrimeReconstruction

def ord (D : PrimitiveDirichletFactor) (t : ℝ) : ℕ :=
  letI := D.nonzero
  multiplicity D.character t

theorem primitive (D : PrimitiveDirichletFactor) {s : ℂ} (hs : s.re = (1:ℝ)/2) :
    (meromorphicOrderAt D.value s).untop₀ = (ord D s.im : ℤ) := by
  letI := D.nonzero
  have hi : InCriticalStrip s := by unfold InCriticalStrip; rw [hs]; norm_num
  have ha : AnalyticAt ℂ D.value s := ProviderRH07.analytic ProviderRH10.family D s hi
  have hm : analyticOrderNatAt D.value s = ord D s.im :=
    lFunction_order_eq_multiplicity D.character D.primitive hs
  rw [← hm, ha.meromorphicOrderAt_eq, analyticOrderNatAt]
  cases h : analyticOrderAt D.value s <;> simp

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

def factors (R : NativeArtinOrderReadout F.artin B)
    (P : BrauerGermFactorization allLevels B) (L : F.artin.Object) :
    Fin (P.count (R.embed L)) → PrimitiveDirichletFactor :=
  fun i => prim (P.factors (R.embed L) i)

theorem signed (R : NativeArtinOrderReadout F.artin B)
    (P : BrauerGermFactorization allLevels B) (L : F.artin.Object)
    {s : ℂ} (hs : s.re = (1:ℝ)/2) :
    F.artin.signedOrder L s =
      ∑ i, P.exponent (R.embed L) i * (ord (factors R P L i) s.im : ℤ) := by
  have hi : InCriticalStrip s := by unfold InCriticalStrip; rw [hs]; norm_num
  rw [(ProviderRH07.brauer P R).signed_identity L s hi]
  apply Finset.sum_congr rfl
  intro i _
  let T : Label := P.factors (R.embed L) i
  exact congrArg (fun z : ℤ => P.exponent (R.embed L) i * z)
    ((congrArg (fun w : WithTop ℤ => w.untop₀)
      (DirichletPrimitiveOrders.order T s hi)).trans (primitive (prim T) hs))

/-- Line support needs only the realization and its packet. -/
theorem line (D : Realization F A B) (P : BrauerGermFactorization allLevels B) :
    CX_RH07 F.artin := by
  obtain ⟨L,_⟩ := D.witness
  refine ⟨⟨D.index L⟩, ?_⟩
  intro M s hs hn
  by_contra hoff
  apply hn
  let b := ProviderRH07.brauer P D.readout
  rw [b.signed_identity M s hs]
  apply Finset.sum_eq_zero
  intro i _
  have h0 : b.heckeOrder (b.factor M i) s = 0 := by
    by_contra h
    have hz := b.order_readout (b.factor M i) s hs h
    exact hoff (literal_dirichlet_line (prim (b.factor M i)) s
      (show InCriticalStrip s ∧ (prim (b.factor M i)).value s = 0 from
        ⟨hs,(strip_iff _ s hs).mp hz⟩))
  rw [h0,mul_zero]

theorem regular_iff (D : Realization F A B) (P : BrauerGermFactorization allLevels B) :
    CX_RH08 A ↔ ∀ L, A.irreducibleNontrivial L → ∀ t : ℝ,
      0 ≤ ∑ i, P.exponent (D.readout.embed (D.index L)) i *
        (ord (factors D.readout P (D.index L) i) t : ℤ) := by
  rw [ArtinJoint.line_iff D (line D P)]
  constructor
  · intro h L hL t
    have hr : (AHVR.PrimeReconstruction.criticalPoint t).re = (1:ℝ)/2 := by simp [AHVR.PrimeReconstruction.criticalPoint]
    have hn := h L hL _ hr
    rw [signed D.readout P _ hr, AHVR.PrimeReconstruction.criticalPoint_im] at hn
    exact hn
  · intro h L hL s hs
    rw [signed D.readout P _ hs]
    exact h L hL s.im

#print axioms primitive
#print axioms signed
#print axioms line
#print axioms regular_iff
end Secondgen.Admission.OddURH.AHVRPNTOrders
