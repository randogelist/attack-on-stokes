import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# A9 — Resolvent derivative and trace-class hierarchy

The general algebra-valued resolvent jet is separated from the
normal-discrete-spectrum trace-class specialization. The resolvent
identity is only used on an open subset of the resolvent set.
-/

namespace Secondgen.Foundations.A9

def resolventPower (m : ℕ) : ℕ := m + 1
def resolventFactor (m : ℕ) : ℕ := Nat.factorial m

def IsResolventFamily
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (op : A) (R : ℂ → A) : Prop :=
  IsOpen U ∧
  ∀ z ∈ U, R z * (z • (1 : A) - op) = 1 ∧
           (z • (1 : A) - op) * R z = 1

def FirstResolventDerivativeLaw
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (R : ℂ → A) : Prop :=
  ∀ z ∈ U, HasDerivAt R (-(R z * R z)) z

def ResolventJetLaw
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (R : ℂ → A) : Prop :=
  ∀ m z, z ∈ U →
    iteratedDeriv m R z =
      (((-1 : ℂ) ^ m) * (Nat.factorial m : ℂ)) •
        (R z) ^ (m + 1)

structure SpectralPowerSummability (eigenvalue : ℕ → ℂ) (q : ℕ) where
  q_ge_two : 2 ≤ q
  majorant : ∀ K : Set ℂ, IsCompact K →
    (∀ z ∈ K, ∀ n, z ≠ eigenvalue n) →
    ∃ b : ℕ → ℝ,
      Summable b ∧
      ∀ z ∈ K, ∀ n,
        ‖(z - eigenvalue n)⁻¹‖ ^ q ≤ b n

theorem resolvent_difference
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    {U : Set ℂ} {op : A} {R : ℂ → A}
    (h : IsResolventFamily U op R) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    R z - R w = (w - z) • (R z * R w) := by
  calc
    R z - R w =
        R z * ((w • (1 : A) - op) * R w) -
        (R z * (z • (1 : A) - op)) * R w := by
          rw [(h.2 w hw).2, (h.2 z hz).1, mul_one, one_mul]
    _ = R z * ((w • (1 : A) - op) - (z • (1 : A) - op)) * R w := by
          rw [← mul_assoc (R z) (w • (1 : A) - op), ← sub_mul, ← mul_sub]
    _ = _ := by
          rw [sub_sub_sub_cancel_right, ← sub_smul, mul_smul_comm, mul_one, smul_mul_assoc]

end Secondgen.Foundations.A9
