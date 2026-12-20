import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import ArtinRH.NativeMeromorphicDescent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
For a Galois upper field the multiplicity in its regular representation
is the degree. For an intermediate field it is the dimension of a fixed
subspace. The two Artin factorizations are data. The quotient exponents
and the cancellation-free product equality are consequences.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open NumberField TheEndOfRH

theorem fixed_le_degree {d : ℕ} (W : Submodule ℂ (Fin d → ℂ)) :
    Module.finrank ℂ W ≤ d := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using W.finrank_le

theorem product_difference {r : ℕ} (z : Fin r → ℂ) (d m : Fin r → ℕ)
    (h : ∀ i, m i ≤ d i) :
    (∏ i : Fin r, z i ^ d i) =
      (∏ i : Fin r, z i ^ m i) * ∏ i : Fin r, z i ^ (d i - m i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [← pow_add, Nat.add_sub_of_le (h i)]

/-- Artin formalism for a pair of fields with a common trivial factor.
The arithmetic supplier must identify each W with its fixed vectors. -/
structure Multiplicities (A : NativeArtinMeromorphicFamily) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] where
  r : ℕ
  label : Fin r → A.Object
  d : Fin r → ℕ
  W : ∀ i, Submodule ℂ (Fin (d i) → ℂ)
  upper : ∀ s : ℂ, 1 < s.re →
    dedekindZeta L s = riemannZeta s * ∏ i : Fin r, A.value (label i) s ^ d i
  lower : ∀ s : ℂ, 1 < s.re →
    dedekindZeta K s = riemannZeta s *
      ∏ i : Fin r, A.value (label i) s ^ Module.finrank ℂ (W i)

variable {A : NativeArtinMeromorphicFamily} {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L]

def Multiplicities.loss (p : Multiplicities A K L) (i : Fin p.r) : ℕ :=
  p.d i - Module.finrank ℂ (p.W i)

theorem Multiplicities.loss_spec (p : Multiplicities A K L) (i : Fin p.r) :
    Module.finrank ℂ (p.W i) + p.loss i = p.d i :=
  Nat.add_sub_of_le (fixed_le_degree (p.W i))

theorem Multiplicities.right (p : Multiplicities A K L) (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta L s = dedekindZeta K s *
      ∏ i : Fin p.r, A.value (p.label i) s ^ p.loss i := by
  rw [p.upper s hs, p.lower s hs, mul_assoc]
  exact congrArg (fun z : ℂ => riemannZeta s * z)
    (product_difference (fun i => A.value (p.label i) s) p.d
      (fun i => Module.finrank ℂ (p.W i)) (fun i => fixed_le_degree (p.W i)))

#print axioms fixed_le_degree
#print axioms product_difference
#print axioms Multiplicities.loss_spec
#print axioms Multiplicities.right

end Secondgen.Admission.OddURH.O01

end
