import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cyclotomic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Trace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Scope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHecke

/-!
# WX-03. Removing complete Dirichlet levels from the residual family

The literal primitive sector has a containing product without hypotheses.
Transfer a complete level to a selected family using only strip matches.
A separate zero transfer for imprimitive presentations uses no companions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH TheEndOfRH.RHAxioms

namespace Cyclotomic

theorem factor_self (d : PrimitiveDirichletFactor) :
    @factor d.modulus d.nonzero d.character = d := by
  rcases d with ⟨q, hq, χ, prim⟩
  exact factor_of_primitive χ prim

/-- A nonzero point of the total gives a nonzero point of each factor. -/
theorem nonzero (d : PrimitiveDirichletFactor) :
    ∃ s, InCriticalStrip s ∧ d.value s ≠ 0 := by
  let _ : NeZero d.modulus := d.nonzero
  obtain ⟨s, hs, hn⟩ := continuation_nonzero_on_strip (continuation d.modulus)
  refine ⟨s, hs, fun hz => hn ?_⟩
  change (∏ χ : DirichletCharacter ℂ d.modulus, (factor χ).value s) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ d.character)
  rw [factor_self d]
  exact hz

def primitiveSector : StripLFamily where
  Object := PrimitiveDirichletFactor
  value := PrimitiveDirichletFactor.value
  holomorphic := fun d => (regular d).mono fun _ hs => strip_avoids_pole hs
  nonzero := nonzero

/-- A genuine sector instance. The chosen character itself occupies a slot. -/
def primitiveProduct :
    FiniteHeckeDedekindProduct literalDedekindFamily primitiveSector := by
  apply productOfLiteralFactors
  intro L
  change PrimitiveDirichletFactor at L
  let _ : NeZero L.modulus := L.nonzero
  refine ⟨Fintype.card (DirichletCharacter ℂ L.modulus), fun i => factor (listing L.modulus i),
    ⟨(listing L.modulus).symm L.character, ?_⟩, ?_⟩
  · exact (congrArg (@factor L.modulus L.nonzero)
      ((listing L.modulus).apply_symm_apply L.character)).trans (factor_self L)
  · exact ⟨CyclotomicField L.modulus ℚ, inferInstance, inferInstance,
      continuation L.modulus, funext (listed_product L.modulus)⟩

theorem primitiveProduct_value (d : LiteralDedekindValue) :
    primitiveProduct.dedekindValue d = d.val := rfl

theorem primitive_cover :
    ZeroCover literalDirichletFamily (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover primitiveProduct

/-- Finite deletions do not create strip zeros. No companion has to
be identified in the selected family for this implication. -/
theorem omitted_zeros {f : ℂ → ℂ} (D : PrimitiveDirichletFactor)
    (homit : WX01.OmitsFactors f D.value) :
    ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → f s = 0 → d.val s = 0 := by
  refine ⟨primitiveProduct.extension D, fun s hs hz => ?_⟩
  obtain ⟨v, hv⟩ := homit.recover hs
  apply extension_zero primitiveProduct D hs
  change D.value s = 0
  rw [hv, hz, mul_zero]

theorem dirichlet_zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → χ.LFunction s = 0 → d.val s = 0 := by
  obtain ⟨D, _, homit⟩ := WX01.conductor_model χ
  exact omitted_zeros D homit

end Cyclotomic

/-- Membership of L in a complete level. A common multiple of the
individual conductors is allowed. Only other slots need companions. -/
def LevelAt (H : StripLFamily) (L : H.Object) : Prop :=
  ∃ (n : ℕ) (hn : NeZero n) (χ : DirichletCharacter ℂ n),
    StripMatch (H.value L) (@Cyclotomic.factor n hn χ).value ∧
    ∀ ψ : DirichletCharacter ℂ n, ψ ≠ χ →
      ∃ A : H.Object, StripMatch (H.value A) (@Cyclotomic.factor n hn ψ).value

theorem LevelAt.literalList {H : StripLFamily} {L : H.Object} (h : LevelAt H L) :
    LiteralList H L := by
  obtain ⟨n, hn, χ, first, others⟩ := h
  have slots : ∀ ψ : DirichletCharacter ℂ n, ∃ A : H.Object,
      (ψ = χ → A = L) ∧ StripMatch (H.value A) (Cyclotomic.factor ψ).value := by
    intro ψ
    by_cases he : ψ = χ
    · subst ψ
      exact ⟨L, fun _ => rfl, first⟩
    · obtain ⟨A, ha⟩ := others ψ he
      exact ⟨A, fun eq => (he eq).elim, ha⟩
  choose f hf using slots
  let e := Cyclotomic.listing n
  refine ⟨(Cyclotomic.continuation n).toLiteralValue, Fintype.card (DirichletCharacter ℂ n),
    fun i => f (e i), ⟨e.symm χ, (hf _).1 (e.apply_symm_apply χ)⟩, ?_⟩
  intro s hs
  refine (Cyclotomic.listed_product n s).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact ((hf (e i)).2.eq (H.holomorphic (f (e i)))
    (Cyclotomic.regular (Cyclotomic.factor (e i))) hs).symm

/-- Reduce the exact remaining literal obligation by a proven arithmetic
case. Neither cyclic data nor a character table is requested at these levels. -/
def OutsideLevels (H : StripLFamily) : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) → ¬ LevelAt H L → LiteralList H L

theorem residual_iff_outside (H : StripLFamily) : ResidualProducts H ↔ OutsideLevels H := by
  constructor
  · exact fun h L hL _ => h L hL
  · intro h L hL
    by_cases hc : LevelAt H L
    · exact hc.literalList
    · exact h L hL hc

theorem literal_iff_outside (H : StripLFamily) :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ OutsideLevels H :=
  (literalProduct_iff_residual H).trans (residual_iff_outside H)

/-- Use the two earlier criteria only away from complete levels. -/
theorem outside_of_cases {H : StripLFamily}
    (h : ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) → ¬ LevelAt H L →
        CyclicAt H L ∨ TraceAt H L) : OutsideLevels H :=
  fun L hL hN => (h L hL hN).elim CyclicAt.literalList TraceAt.literalList

def remainingProduct (h : OutsideLevels selectedFamilies.finiteHecke) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  Classical.choose ((literal_iff_outside _).mpr h)

theorem remainingProduct_value (h : OutsideLevels selectedFamilies.finiteHecke)
    (d : LiteralDedekindValue) : (remainingProduct h).dedekindValue d = d.val :=
  Classical.choose_spec ((literal_iff_outside _).mpr h) d

theorem remaining_zero_cover (h : OutsideLevels selectedFamilies.finiteHecke) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (remainingProduct h)

end Secondgen.Admission.OddURH.WX03

end
