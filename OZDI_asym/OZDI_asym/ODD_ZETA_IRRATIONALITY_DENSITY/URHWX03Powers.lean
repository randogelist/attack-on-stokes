import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Subfield
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Rational

/-!
# WX-03. A literal list using just the powers of one Dirichlet character

The family need not be labelled. Reserve the actual object for the
generator and choose companions only for the other distinct powers.
No companion is required at an unrelated character of the same level.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH
open scoped Classical

def PowerAt (H : StripLFamily) (L : H.Object) : Prop :=
  ∃ (n : ℕ) (hn : NeZero n) (χ : DirichletCharacter ℂ n),
    StripMatch (H.value L) (@Cyclotomic.factor n hn χ).value ∧
    ∀ ψ ∈ Subgroup.zpowers χ, ψ ≠ χ →
      ∃ A : H.Object, StripMatch (H.value A) (@Cyclotomic.factor n hn ψ).value

def SubgroupList (H : StripLFamily) (L : H.Object) {n : ℕ} [NeZero n]
    (X : Subgroup (DirichletCharacter ℂ n)) (k : ℕ) : Prop :=
  ∃ f : Fin k → H.Object, (∃ i, f i = L) ∧
    ∀ s, InCriticalStrip s → (∏ i, H.value (f i) s) = Abelian.total X s

variable {H : StripLFamily} {L : H.Object} {n k : ℕ} [NeZero n]

theorem SubgroupList.literalList {X : Subgroup (DirichletCharacter ℂ n)}
    (h : SubgroupList H L X k) : LiteralList H L := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨Abelian.literal X, k, f, hf, fun s hs => (he s hs).symm⟩

theorem list_of_powers (χ : DirichletCharacter ℂ n)
    (first : StripMatch (H.value L) (Cyclotomic.factor χ).value)
    (others : ∀ ψ ∈ Subgroup.zpowers χ, ψ ≠ χ →
      ∃ A : H.Object, StripMatch (H.value A) (Cyclotomic.factor ψ).value) :
    SubgroupList H L (Subgroup.zpowers χ) (orderOf χ) := by
  let X := Subgroup.zpowers χ
  let x : X := ⟨χ, Subgroup.mem_zpowers χ⟩
  have slots : ∀ ψ : X, ∃ A : H.Object,
      (ψ = x → A = L) ∧ StripMatch (H.value A) (Cyclotomic.factor ψ.val).value := by
    intro ψ
    by_cases he : ψ = x
    · subst ψ
      exact ⟨L, fun _ => rfl, first⟩
    · obtain ⟨A, ha⟩ := others ψ.val ψ.property (fun e => he (Subtype.ext e))
      exact ⟨A, fun e => (he e).elim, ha⟩
  choose f hf using slots
  let e := Abelian.listing X
  have hk : Fintype.card X = orderOf χ := Fintype.card_zpowers
  rw [← hk]
  refine ⟨fun i => f (e i), ⟨e.symm x, (hf _).1 (e.apply_symm_apply x)⟩, fun s hs => ?_⟩
  refine Eq.trans ?_ (Abelian.listed_product X s).symm
  exact Finset.prod_congr rfl fun i _ =>
    (hf (e i)).2.eq (H.holomorphic (f (e i))) (Cyclotomic.regular _) hs

theorem PowerAt.realize (h : PowerAt H L) :
    ∃ (n : ℕ) (hn : NeZero n) (χ : DirichletCharacter ℂ n),
      @SubgroupList H L n hn (Subgroup.zpowers χ) (orderOf χ) := by
  obtain ⟨n, hn, χ, first, others⟩ := h
  exact ⟨n, hn, χ, list_of_powers χ first others⟩

theorem PowerAt.literalList (h : PowerAt H L) : LiteralList H L := by
  obtain ⟨n, hn, χ, hχ⟩ := h.realize
  exact hχ.literalList

theorem LevelAt.power (h : LevelAt H L) : PowerAt H L := by
  obtain ⟨n, hn, χ, first, others⟩ := h
  exact ⟨n, hn, χ, first, fun ψ _ => others ψ⟩

def OutsidePowers (H : StripLFamily) : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
    ∀ s, InCriticalStrip s → d.val s = H.value L s) → ¬ PowerAt H L → LiteralList H L

theorem powers_iff (H : StripLFamily) : OutsideLevels H ↔ OutsidePowers H := by
  constructor
  · exact fun h L h1 hp => h L h1 (fun hl => hp hl.power)
  · intro h L h1 _
    by_cases hp : PowerAt H L
    · exact hp.literalList
    · exact h L h1 hp

theorem literal_iff_powers (H : StripLFamily) :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ OutsidePowers H :=
  (literal_iff_outside H).trans (powers_iff H)

theorem powers_of_cases
    (h : ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) → ¬ PowerAt H L →
        CyclicAt H L ∨ TraceAt H L) : OutsidePowers H :=
  fun L h1 hp => (h L h1 hp).elim CyclicAt.literalList TraceAt.literalList

end Secondgen.Admission.OddURH.WX03

end
