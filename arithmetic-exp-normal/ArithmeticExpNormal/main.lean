import ArithmeticExpNormal.Spine.Assembly
import ArithmeticExpNormal.Spine.Rows
import ArithmeticExpNormal.Spine.Interior

/-! ArithmeticExpNormal BX01–BX11, revision 1. Source prepared for Lean 4.33.0. -/
namespace ArithmeticExpNormal
open Filter Topology
set_option autoImplicit false

/-- Canonical digits of exp(a/b), independently of the matrix classification. -/
theorem scalar_main (a : ℤ) (b : ℕ) (hb : 0 < b) :
    Binary.Correct (Real.exp ((a : ℝ) / b)) (Scalar.scalarPrefix a b hb) :=
  Scalar.canonical a b hb

/-- Signed digits of every entry need a single prescribed cutoff per precision. -/
theorem signed_main {d : ℕ} (A : Series.ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b) :
    (∀ n, Series.signedDigit A b i j n = -1 ∨ Series.signedDigit A b i j n = 0 ∨
      Series.signedDigit A b i j n = 1) ∧
    (∀ n, Binary.run (Series.signed A b i j 0) (Series.signedDigit A b i j) n =
      Series.signed A b i j n) ∧
    Tendsto (fun n : ℕ => (Series.signed A b i j n : ℝ) / 2^n)
      atTop (𝓝 (Series.target A b i j)) :=
  ⟨Series.BX05 A b i j hb, Binary.run_bit (Series.signed A b i j),
    Series.signed_limit A b i j hb⟩

/-- Canonical modular-inverse digits for every signed phase, before normality. -/
theorem prefix_main (s : ℤ) :
    Binary.Correct (Normal.value s) (Normal.«prefix» s) ∧
    Binary.bit (Normal.«prefix» s) = Normal.emitted s :=
  ⟨normal_prefix s, bit_eq_emitted s⟩

/-- The combined statement. The two remaining interfaces are explicit arguments. -/
theorem main (hs : SpectralInputs) (hn : Normal.InteriorEstimate) : Statement :=
  BX11 hs (Normal.stages hn)

end ArithmeticExpNormal
