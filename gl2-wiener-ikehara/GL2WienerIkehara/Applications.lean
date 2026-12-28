import GL2WienerIkehara.Smoothing
import TheEndOfRH.GL2PairingData.main

/-! BX04f. Remove the Tauberian parameters from the existing constructors.
Euler factors and agreement are still required. -/

set_option autoImplicit false
noncomputable section

namespace GL2WienerIkehara
open GL2Improvement GL2PairingData Filter
open scoped Classical

section
variable {V : Type*} {A : Type*} {B : Type*} {d : ℕ} {R : Places V} {S : Signs V d}
  {x y : V × ℕ → ℝ} {s : Prop} {L : Lifts A B}

theorem orthogonal {f g : V × ℕ → ℝ} (D : DistinctFactors R f g) :
    Moment R.mean (fun i => f i * g i) 0 :=
  D.orthogonal GL2WienerIkehara.BX04

theorem pairing_and_gram (P : Products R x y s)
    (agree : s → ∀ i, fourth (x i) = fourth (y i)) :
    PD R x y s ∧ GramAt R.mean x y s :=
  GL2PairingData.BX05 smoothingInput P agree

/-- Fill the existing record from its three remaining arithmetic fields. -/
def eulerInputs
    (quadratic : ∀ c : Finset (Fin d), c.Nonempty →
      DistinctFactors R (fun _ => 1) (S.twist c))
    (base : L.Eligible → Products R x y L.Same)
    (twists : L.Eligible → ∀ c : Finset (Fin d), c.Nonempty → ∀ i j : Label,
      DistinctFactors R (row x y i) (fun a => S.twist c a * row x y j a)) :
    EulerInputs R S x y L where
  smoothing := smoothingInput
  quadratic := quadratic
  base := base
  twists := twists
end

open GL2Improvement.Native
universe u
variable {K : Type u} [Field K] [NumberField K] (D : GL2Mismatch.Pair K) {s : Prop}

theorem native_pairing (P : Products (places D) (x D) (y D) s)
    (matching : s → ∀ i, fourth (x D i) = fourth (y D i)) :
    NativePD D s :=
  GL2_NATIVE_PAIRING_BUILD D smoothingInput P matching

theorem native_natural (P : Products (places D) (x D) (y D) s)
    (matching : s → ∀ i, fourth (x D i) = fourth (y D i))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    Conclusion atTop s
      ((places D).proportion k a b (disagreement D))
      ((places D).proportion k a b (direction D.left D.right D.S))
      ((places D).proportion k a b (direction D.right D.left D.S)) :=
  GL2_NATIVE_NATURAL D smoothingInput P matching ha hab k

end GL2WienerIkehara
end
