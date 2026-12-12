import KTheta6N.Spine.HighPoleGrouping
import KTheta6N.Spine.HighProductSquare

/-!
# Conditional valuation transfer for grouped complementary minors

The selected-square theorem gives two alternant gains for a fixed list of
actual poles and arbitrary selected rows and columns. This module shows how
those gains pass through a finite sum multiplied by integral complementary
background minors, and how to apply that result to one complete pole-set
group. The equality identifying the group with that sum is an explicit
hypothesis: no Cauchy--Binet expansion or high-prime budget is asserted.
Candidate for external native Lean compilation and theorem-level axiom audit.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.HighComplementMinor
noncomputable section

/-- A signed or unsigned complementary factor contributes its supplied
depth to the selected-square depth. It can have negative depth, as in
quotient-corner estimates. Row and column maps need not be injective. -/
theorem background_mul_selected_square_depth (n p m t : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (rows cols : Fin m → Fin (6*n))
    (rwgt : Fin m → ℚ) (background : ℚ[X]) (b : ℚ)
    (hbackground : Apery.GV p background b)
    (hweights : ∀ k, Apery.GV p (HighRankOne.poleWeight n (a k)) (rwgt k))
    (hproduct : (p : ℤ)^t ∣ HighMonicVandermonde.actualDifferenceProduct m a) :
    Apery.GV p (background * (HighDetBridge.actualPoleSquare n m a rows cols).det)
      (b + (((t : ℚ) + ∑ k, rwgt k) + t)) := by
  have hsquare := HighProductSquare.actualPoleSquare_depth_of_product n p m t a
    rows cols rwgt hweights hproduct
  exact hbackground.mul hsquare

/-- An arbitrary finite sum of such terms inherits the common depth. The
actual equality of a determinant group to such a sum is a separate claim. -/
theorem sum_background_selected_square_depth {ι : Type*} [DecidableEq ι]
    (n p m t : ℕ) [Fact p.Prime] (a : Fin m → ℕ) (rwgt : Fin m → ℚ)
    (s : Finset ι) (background : ι → ℚ[X]) (b : ℚ)
    (rows cols : ι → Fin m → Fin (6*n))
    (hbackground : ∀ z ∈ s, Apery.GV p (background z) b)
    (hweights : ∀ k, Apery.GV p (HighRankOne.poleWeight n (a k)) (rwgt k))
    (hproduct : (p : ℤ)^t ∣ HighMonicVandermonde.actualDifferenceProduct m a) :
    Apery.GV p (∑ z ∈ s, background z *
      (HighDetBridge.actualPoleSquare n m a (rows z) (cols z)).det)
      (b + (((t : ℚ) + ∑ k, rwgt k) + t)) := by
  apply Apery.GV.sum
  intro z hz
  exact background_mul_selected_square_depth n p m t a (rows z) (cols z)
    rwgt (background z) b (hbackground z hz) hweights hproduct

/-- Apply the selected-square depth to one *whole* actual-pole group,
provided an explicit mixed-minor identity has already been established for
that group. The identity and all valuations are visible hypotheses. -/
theorem actual_pole_group_depth_of_minor_identity {ι : Type*} [DecidableEq ι]
    (n p m t : ℕ) [Fact p.Prime] (S T : Finset ℕ)
    (a : Fin m → ℕ) (rwgt : Fin m → ℚ) (s : Finset ι)
    (background : ι → ℚ[X]) (b : ℚ) (rows cols : ι → Fin m → Fin (6*n))
    (hidentity : (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S T,
      (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
        (HighRankOne.poleWeight n)
        (fun b i => HighRankOne.poleVector b i)
        (fun b i => HighRankOne.poleVector b i) f).det) =
      ∑ z ∈ s, background z *
        (HighDetBridge.actualPoleSquare n m a (rows z) (cols z)).det)
    (hbackground : ∀ z ∈ s, Apery.GV p (background z) b)
    (hweights : ∀ k, Apery.GV p (HighRankOne.poleWeight n (a k)) (rwgt k))
    (hproduct : (p : ℤ)^t ∣ HighMonicVandermonde.actualDifferenceProduct m a) :
    Apery.GV p (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S T,
      (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
        (HighRankOne.poleWeight n)
        (fun b i => HighRankOne.poleVector b i)
        (fun b i => HighRankOne.poleVector b i) f).det)
      (b + (((t : ℚ) + ∑ k, rwgt k) + t)) := by
  rw [hidentity]
  exact sum_background_selected_square_depth n p m t a rwgt s background b
    rows cols hbackground hweights hproduct


/-- The group with no selected pole labels consists of the unique
all-background choice, regardless of the available pole set. -/
theorem poleChoices_empty (m : ℕ) (S : Finset ℕ) :
    HighPoleGrouping.poleChoices m S ∅ = {fun _ : Fin m => none} := by
  classical
  ext f
  simp only [HighPoleGrouping.poleChoices, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hgood, hselected⟩
    have hvalid : f ∈ Fintype.piFinset (fun _ : Fin m => DetRankExpansion.labels S) := by
      exact (Finset.mem_filter.mp (show f ∈ HighPoleGrouping.goodChoices m S from hgood)).1
    have hlabels : ∀ i, f i ∈ DetRankExpansion.labels S := by
      simpa only [Fintype.mem_piFinset] using hvalid
    funext i
    cases hfi : f i with
    | none => rfl
    | some a =>
        have haS : a ∈ S := by
          have ha := hlabels i
          rw [hfi] at ha
          simpa [DetRankExpansion.labels] using ha
        have haSelected : a ∈ HighPoleGrouping.selected m S f := by
          change a ∈ S.filter (fun a => ∃ i, f i = some a)
          exact Finset.mem_filter.mpr ⟨haS, ⟨i, hfi⟩⟩
        rw [hselected] at haSelected
        exact (Finset.notMem_empty a haSelected).elim
  · intro hf
    subst f
    constructor
    · simp [HighPoleGrouping.goodChoices, DetRankExpansion.labels]
    · simp [HighPoleGrouping.selected]

/-- Exact empty-group complementary-minor identity for an arbitrary
background. Its complementary minor is the entire background determinant. -/
theorem empty_group_eq_background_det (m : ℕ) (B : Matrix (Fin m) (Fin m) ℚ[X])
    (S : Finset ℕ) (w : ℕ → ℚ[X]) (u v : ℕ → Fin m → ℚ[X]) :
    (∑ f ∈ HighPoleGrouping.poleChoices m S ∅,
      (DetRankExpansion.chosenMatrix m B w u v f).det) = B.det := by
  rw [poleChoices_empty]
  simp only [Finset.sum_singleton]
  have heq : DetRankExpansion.chosenMatrix m B w u v (fun _ => none) = B := by
    apply Matrix.ext
    intro i j
    rfl
  rw [heq]

/-- Empty-pole contribution for the actual frozen pencil: no hypothetical
mixed-minor identity is needed in this case. -/
theorem actual_empty_group_eq_residual_det (n : ℕ) (S : Finset ℕ) :
    (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S ∅,
      (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
        (HighRankOne.poleWeight n)
        (fun b i => HighRankOne.poleVector b i)
        (fun b i => HighRankOne.poleVector b i) f).det) =
      (DetRankExpansion.actualResidual n S).det := by
  exact empty_group_eq_background_det (6*n) (DetRankExpansion.actualResidual n S) S
    (HighRankOne.poleWeight n)
    (fun b i => HighRankOne.poleVector b i)
    (fun b i => HighRankOne.poleVector b i)

end
end KTheta.HighComplementMinor
