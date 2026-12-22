import TheEndOfRH.LiteratureRH.Descent.ProviderRH04
import DedekindRH.LiteralCoverage

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH05
open LanglandsAssembly CanonicalProviders ProviderRH04

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Only an identity in the half-plane of absolute convergence is requested. -/
def Euler (D : Fin n → PrimitiveDirichletFactor) (k : Type) [Field k] [NumberField k] : Prop :=
  ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta k s = ∏ i, (D i).value s

def continuation (D : Fin n → PrimitiveDirichletFactor) (e : Euler D K) :
    DedekindContinuation K := by
  letI : ∀ i, NeZero (D i).modulus := fun i => (D i).nonzero
  exact ofCharacters (fun i => (D i).modulus) (fun i => (D i).character) e

theorem strip_product (D : Fin n → PrimitiveDirichletFactor) (e : Euler D K)
    (f : DedekindContinuation K) (s : ℂ) (hs : InCriticalStrip s) :
    f.value s = ∏ i, (D i).value s :=
  f.eq_of_strip (continuation D e) hs

theorem support (D : Fin n → PrimitiveDirichletFactor) (e : Euler D K)
    (f : DedekindContinuation K) (s : ℂ) (hs : InCriticalStrip s)
    (hz : f.value s = 0) : ∃ i, (D i).value s = 0 := by
  rw [strip_product D e f s hs] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨i, hi⟩

def abelian {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : Fin n → PrimitiveDirichletFactor) (e : Euler D K)
    (inc : ∃ i, (D i).value = DirichletCharacter.LFunction χ) :
    AbelianDirichletProduct χ K where
  continuation := continuation D e
  count := n
  factors := D
  contains := inc
  product_identity := strip_product D e (continuation D e)

#print axioms continuation
#print axioms support
#print axioms abelian
end TheEndOfRH.LiteratureRH.Descent.ProviderRH05
