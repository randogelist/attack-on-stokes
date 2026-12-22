import New.Selmer.FitTwistsExist

/-!
Project inputs from a single fit family. The projection sum uses the B₀
bound from IsFitFamily. It does not assert the finer rowBudget asymptotic.
-/

set_option autoImplicit false

namespace GPArithmetic
open Finset
noncomputable section

variable {Q : Parameters} {D : Data Q} {θ : PrimePadicIso → D.MFoldTwist}

/-- A finite list of occurrences can repeat a pair, a sign or a lift index. -/
structure RamifiedUse (D : Data Q) where
  j : D.LiftIndex
  pair : D.Pair
  sign : ℤˣ
  ramified : pair.IsRamified
  weight : ℕ

variable {J : Type*}

def inverseProduct (θ : PrimePadicIso → D.MFoldTwist) (t : Finset J)
    (u : J → RamifiedUse D) : PrimePadicIso → ℂ :=
  ∏ k ∈ t, (fun i : PrimePadicIso =>
    ((u k).pair.ratio ((θ i).powTwist (u k).j) (u k).sign)⁻¹) ^ (u k).weight

def inverseCost (t : Finset J) (u : J → RamifiedUse D) : ℝ :=
  ∑ k ∈ t, ((u k).weight : ℝ) * D.x ^ 999

theorem inverseProduct_height (o : D.IsFitFamily θ) (t : Finset J)
    (u : J → RamifiedUse D) :
    HeightLe (inverseCost t u) (inverseProduct θ t u) := by
  unfold inverseCost inverseProduct
  apply HeightLe.prod
  intro k _
  exact (o.height_le (u k).j (u k).pair (u k).sign (u k).ramified).pow (u k).weight

/-- Choose the same witnesses that bound both kinds of projections. -/
def projectionCost (o : D.IsFitFamily θ) (A : Finset D.LiftIndex) (d : ℝ) (p : ℕ) : ℝ :=
  d * ∑ j ∈ A, (o.denominator_le j).choose p

theorem projection_sum_le (o : D.IsFitFamily θ) (A : Finset D.LiftIndex)
    {d : ℝ} (hd : 0 ≤ d) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, projectionCost o A d p) ≤ d * ((A.card : ℝ) * D.B₀) := by
  unfold projectionCost
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hd
  calc
    _ ≤ ∑ _j ∈ A, D.B₀ := sum_le_sum fun j _ =>
      (o.denominator_le j).choose_spec.1 S hS
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Supply both estimates for one common family of twists. -/
theorem common_fit_bounds (D : Data Q) (t : Finset J) (u : J → RamifiedUse D)
    (A : Finset D.LiftIndex) {d : ℝ} (hd : 0 ≤ d) :
    ∃ (θ : PrimePadicIso → D.MFoldTwist) (o : D.IsFitFamily θ),
      HeightLe (inverseCost t u) (inverseProduct θ t u) ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        (∑ p ∈ S, projectionCost o A d p) ≤ d * ((A.card : ℝ) * D.B₀) := by
  obtain ⟨θ, o⟩ := exists_isFitFamily D
  exact ⟨θ, o, inverseProduct_height o t u, fun _ hS => projection_sum_le o A hd hS⟩

end
end GPArithmetic
