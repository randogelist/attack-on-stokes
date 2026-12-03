import ProductTransfer
import PublishedProductCut
import CompactBaseline

namespace SemiNativeGRH

/-- Compact arithmetic supplies the class-one product estimate at every integer cutoff. -/
theorem factorialProductLower (j : ℕ) (hj : 3 ≤ j) :
    NativeGRHCyclotomic.ProductLower j.factorial ((1 / 2 : ℝ) + 1 / (2 * (j : ℝ))) :=
  PublishedProductCut.factorialProductLower (@NativeGRHAmend.primitiveLineFromCompact) j hj

theorem dirichletGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  NativeGRHAmend.nativeGRH_of_cofinalProductLower (fun b =>
    ⟨max b 3, le_max_left b 3, le_max_right b 3,
      factorialProductLower (max b 3) (le_max_right b 3)⟩)

/-- Every open-strip zero of every Dirichlet character at a positive modulus lies on the line. -/
theorem zeros_on_line (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1 / 2 :=
  dirichletGRH q χ s ⟨hz, h0, h1⟩

end SemiNativeGRH

#print axioms SemiNativeGRH.factorialProductLower
#print axioms SemiNativeGRH.dirichletGRH
#print axioms SemiNativeGRH.zeros_on_line
