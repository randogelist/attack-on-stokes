import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Local
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXTrivial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-!
# WX-03 / WX-I03. A literal product from cyclic Euler data

The arithmetic inputs are the prime data, the two sets of Euler limits
and strip matches with selected objects. The local calculation derives
the product identity. No value of a selected object off the strip enters
the construction. Singletons are handled by literalProduct_iff_residual.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open Filter Set LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

/-- Each power has its own continuation and its own local factors. -/
structure CyclicSystem (m : ℕ) where
  Place : Type
  prime : Place → CyclicPrime m
  value : Fin m → ℂ → ℂ
  holomorphic : ∀ j, DifferentiableOn ℂ (value j) ({1}ᶜ : Set ℂ)

namespace CyclicSystem

variable {m : ℕ} (C : CyclicSystem m)

def total (s : ℂ) : ℂ := ∏ j, C.value j s

/-- Separate convergence statements for the powers and for the ideal
series of the proposed extension, grouped by the same base primes. -/
def FactorsAt (Z : ℂ → ℂ) (s : ℂ) : Prop :=
  (∀ j, HasProd (fun p => (C.prime p).hecke j s) (C.value j s)) ∧
  HasProd (fun p => (C.prime p).dedekind s) (Z s)

theorem total_eq {Z : ℂ → ℂ} {s : ℂ} (h : C.FactorsAt Z s) :
    C.total s = Z s :=
  (euler_at C.prime s (A := fun j => C.value j s) h.1 h.2).symm

/-- Full half-plane convergence, or common cofinal odd points in the
character-product case. The number field is fixed before sampling. -/
def Realized : Prop :=
  ∃ (K : Type) (k : Field K) (nf : @NumberField K k),
    (∀ s : ℂ, 1 < s.re → C.FactorsAt (@NumberField.dedekindZeta K k nf) s) ∨
    (CharacterProduct C.total ∧
      ∃ᶠ j : ℕ in atTop, C.FactorsAt (@NumberField.dedekindZeta K k nf) (3 + 2 * (j : ℂ)))

theorem literal (h : C.Realized) : IsDedekindValue C.total := by
  obtain ⟨K, k, nf, hK⟩ := h
  let _ : Field K := k
  let _ : NumberField K := nf
  rcases hK with full | ⟨chars, odd⟩
  · have hol : DifferentiableOn ℂ C.total ({1}ᶜ : Set ℂ) := by
      unfold total
      exact DifferentiableOn.fun_finsetProd (fun j _ => C.holomorphic j)
    let D : DedekindContinuation K :=
      ⟨C.total, hol, fun s hs => C.total_eq (full s hs)⟩
    exact D.toLiteralValue.property
  · exact literal_of_odd_matches (K := K) chars
      (odd.mono fun _ hj => (C.total_eq hj).symm)

end CyclicSystem

/-- An accumulation point in the open strip suffices for each match.
Different powers may use different points. -/
def StripMatch (a b : ℂ → ℂ) : Prop :=
  ∃ z : ℂ, InCriticalStrip z ∧ ∃ᶠ s in 𝓝[≠] z, a s = b s

private theorem strip_open : IsOpen {s : ℂ | InCriticalStrip s} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem match_of_strip {a b : ℂ → ℂ} (h : ∀ s, InCriticalStrip s → a s = b s) :
    StripMatch a b := by
  have hz : InCriticalStrip ((1 : ℂ) / 2) := by norm_num [InCriticalStrip]
  refine ⟨_, hz, Filter.Eventually.frequently ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hz)] with s hs
  exact h s hs

theorem StripMatch.eq {a b : ℂ → ℂ} (h : StripMatch a b)
    (ha : DifferentiableOn ℂ a {s | InCriticalStrip s})
    (hb : DifferentiableOn ℂ b ({1}ᶜ : Set ℂ)) :
    Set.EqOn a b {s | InCriticalStrip s} := by
  obtain ⟨z, hz, he⟩ := h
  have hc : IsPreconnected {s : ℂ | InCriticalStrip s} :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hb' : DifferentiableOn ℂ b {s | InCriticalStrip s} :=
    hb.mono fun _ hs => strip_avoids_pole hs
  exact (ha.analyticOnNhd strip_open).eqOn_of_preconnected_of_frequently_eq
    (hb'.analyticOnNhd strip_open) hc hz he

/-- The conclusion needed for one object in ResidualProducts. -/
def LiteralList (H : StripLFamily) (L : H.Object) : Prop :=
  ∃ d : LiteralDedekindValue, ∃ n : ℕ, ∃ f : Fin n → H.Object,
    (∃ i, f i = L) ∧ ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s

/-- Slot one is reserved for L. Only the other powers require finding
companions. This is the arithmetic condition still needed on the selected H. -/
def CyclicAt (H : StripLFamily) (L : H.Object) : Prop :=
  ∃ (m : ℕ) (hm : 1 < m) (C : CyclicSystem m), C.Realized ∧
    StripMatch (H.value L) (C.value ⟨1, hm⟩) ∧
    ∀ j : Fin m, j ≠ ⟨1, hm⟩ → ∃ A : H.Object, StripMatch (H.value A) (C.value j)

theorem CyclicAt.literalList {H : StripLFamily} {L : H.Object}
    (h : CyclicAt H L) : LiteralList H L := by
  obtain ⟨m, hm, C, hreal, hfirst, others⟩ := h
  let i : Fin m := ⟨1, hm⟩
  have slots : ∀ j : Fin m, ∃ A : H.Object,
      (j = i → A = L) ∧ StripMatch (H.value A) (C.value j) := by
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨L, fun _ => rfl, hfirst⟩
    · obtain ⟨A, hA⟩ := others j hj
      exact ⟨A, fun he => (hj he).elim, hA⟩
  choose f hf using slots
  refine ⟨⟨C.total, C.literal hreal⟩, m, f, ⟨i, (hf i).1 rfl⟩, ?_⟩
  intro s hs
  change (∏ j, C.value j s) = ∏ j, H.value (f j) s
  apply Finset.prod_congr rfl
  intro j _
  exact ((hf j).2.eq (H.holomorphic (f j)) (C.holomorphic j) hs).symm

def ResidualCyclicPowers (H : StripLFamily) : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) → CyclicAt H L

theorem residual_of_cyclic {H : StripLFamily} (supply : ResidualCyclicPowers H) :
    ResidualProducts H :=
  fun L hL => (supply L hL).literalList

/-- The selected H-03 argument, conditional only on the indicated supply. -/
def selectedProduct (supply : ResidualCyclicPowers selectedFamilies.finiteHecke) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  Classical.choose ((literalProduct_iff_residual _).mpr (residual_of_cyclic supply))

theorem selectedProduct_value (supply : ResidualCyclicPowers selectedFamilies.finiteHecke)
    (d : LiteralDedekindValue) : (selectedProduct supply).dedekindValue d = d.val :=
  Classical.choose_spec ((literalProduct_iff_residual _).mpr (residual_of_cyclic supply)) d

theorem selected_zero_cover (supply : ResidualCyclicPowers selectedFamilies.finiteHecke) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (selectedProduct supply)

/-- WX-I01 and WX-I02 are still independent inputs to the image route. -/
def selectedDownward
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (supply : ResidualCyclicPowers selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies :=
  ⟨h1, h2, selectedProduct supply⟩

end Secondgen.Admission.OddURH.WX03

end
