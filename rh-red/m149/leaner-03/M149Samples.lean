import Main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT.main

/-!
Static draft for the OZDI_asym environment with the compact GRH Main.
No build of this file has been run. The two inputs are kept separate.
The proof of samples_of_grh uses only the supplied GRH hypothesis.
-/
set_option autoImplicit false
noncomputable section

namespace M149Samples
open TheEndOfRH UniversalRR
open Secondgen.Admission.OddURH.GrandReadout
open scoped Classical

def producer (d : PrimitiveDirichletFactor) (a : ℝ) : ℝ :=
  let A := Primitive.object d 0
  let s : ℂ := 1/2 + (a : ℂ)
  (deriv A.factor s / A.factor s - LSeries (LSeries.logMul A.coeff) s).re

theorem primitive_of_all (h : DirichletLZerosOnLine) : DIRICHLET_GRH :=
  fun q _ χ _ => h q χ

/-- All shifts have the same index set and analytic multiplicities. -/
theorem samples_of_grh (h : DirichletLZerosOnLine)
    (d : PrimitiveDirichletFactor) (a : ℝ) (ha : 1/2 < a) :
    HasSum ((centeredData d).rrLine a) (producer d a) := by
  have hd := (UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT a ha).mp (primitive_of_all h) d
  unfold UniversalRR.defect at hd
  rw [← full_eq_xi d a] at hd
  have hfull : (centeredData d).rrFull a = producer d a :=
    (Primitive.object d 0).rr_prime_eq a ha
  rw [← hfull, sub_eq_zero.mp hd]
  exact (critical_summable d a ha).hasSum

theorem samples (d : PrimitiveDirichletFactor) (a : ℝ) (ha : 1/2 < a) :
    HasSum ((centeredData d).rrLine a) (producer d a) :=
  samples_of_grh _root_.LFunction_eq_zero_re d a ha

def inducing {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    PrimitiveDirichletFactor :=
  ⟨χ.conductor, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩

/-- Weight at a centered root. The indicator keeps precisely the line part. -/
def copies (d : PrimitiveDirichletFactor) (i : (centeredData d).Root) : ℝ :=
  if i.val.re = 0 then ((centeredData d).mass i : ℝ) else 0

def kernel (s t : ℝ) : ℝ := (s - 1/2) / ((s - 1/2)^2 + t^2)

theorem weighted (h : DirichletLZerosOnLine)
    (d : PrimitiveDirichletFactor) {s : ℝ} (hs : 1 < s) :
    HasSum (fun i : (centeredData d).Root => copies d i * kernel s i.val.im)
      (producer d (s - 1/2)) := by
  have eq : (fun i : (centeredData d).Root => copies d i * kernel s i.val.im) =
      (centeredData d).rrLine (s - 1/2) := by
    funext i
    by_cases hi : i.val.re = 0 <;> simp [copies, kernel, Completion.rrLine, hi]
  rw [eq]
  exact samples_of_grh h d _ (by linarith)

def level (q : ℕ) [NeZero q] (s : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, ∑' i : (centeredData (inducing χ)).Root,
    copies (inducing χ) i * kernel s i.val.im

theorem level_eq (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q]
    {s : ℝ} (hs : 1 < s) :
    level q s = ∑ χ : DirichletCharacter ℂ q, producer (inducing χ) (s - 1/2) := by
  unfold level
  exact Finset.sum_congr rfl fun χ _ => (weighted h (inducing χ) hs).tsum_eq

theorem even_samples (q : ℕ) [NeZero q] (k : ℕ) :
    level q (2 * (k : ℝ) + 2) =
      ∑ χ : DirichletCharacter ℂ q, producer (inducing χ) (2 * (k : ℝ) + 2 - 1/2) :=
  level_eq _root_.LFunction_eq_zero_re q (by linarith [Nat.cast_nonneg (α := ℝ) k])

#print axioms samples_of_grh
#print axioms samples
#print axioms even_samples
end M149Samples
end
