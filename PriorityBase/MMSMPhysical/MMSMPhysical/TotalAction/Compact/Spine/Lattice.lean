import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Count
import MMSMPhysical.TotalAction.Compact.Spine.Fixed

/-! BX47, (116). Count the nonzero lattice modes of a closed angular
ball by encoding each coordinate with an integer shifted by the floor
of the cycle radius. This works at the first positive frequency too. -/
noncomputable section
open Set MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Fixed

variable {d : ℕ}

private theorem lattice_sq_coord (k : Mode d) (i : Fin d) :
    (k i) ^ 2 ≤ latticeSq k := by
  unfold latticeSq
  exact Finset.single_le_sum (f := fun j => (k j) ^ 2)
    (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)

theorem lattice_gap (k : Mode d) (hk : k ≠ 0) :
    1 ≤ Real.sqrt (latticeSq k : ℝ) := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    apply hk
    funext j
    change k j = 0
    exact not_ne_iff.mp (fun hj => h ⟨j,hj⟩)
  have hn := sq_nonneg (k i)
  have hp := pow_ne_zero 2 hi
  have hs : (1 : ℤ) ≤ latticeSq k :=
    (show (1 : ℤ) ≤ (k i) ^ 2 by omega).trans (lattice_sq_coord k i)
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hs)

theorem lattice_pos (k : Mode d) (hk : k ≠ 0) : 0 < |(lattice d).ω k| := by
  change 0 < |2 * Real.pi * Real.sqrt (latticeSq k : ℝ)|
  exact abs_pos.mpr (mul_pos (by positivity : 0 < 2 * Real.pi)
    (zero_lt_one.trans_le (lattice_gap k hk))).ne'

private def latticeBox (d N : ℕ) : Finset (Mode d) := by
  classical
  exact Finset.univ.image (fun (q : Fin d → Fin (2 * N + 1)) i =>
    ((q i).val : ℤ) - (N : ℤ))

private theorem latticeBox_card (d N : ℕ) :
    (latticeBox d N).card ≤ (2 * N + 1) ^ d := by
  classical
  unfold latticeBox
  calc
    _ ≤ (Finset.univ : Finset (Fin d → Fin (2 * N + 1))).card := Finset.card_image_le
    _ = (2 * N + 1) ^ d := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Every lattice point of Euclidean radius ≤ r has a code in the box.
The floor is taken before counting the points in each coordinate. -/
private theorem mem_latticeBox (k : Mode d) (r : ℝ)
    (hk : Real.sqrt (latticeSq k : ℝ) ≤ r) :
    k ∈ latticeBox d ⌊r⌋₊ := by
  classical
  let N := ⌊r⌋₊
  have coord (i : Fin d) : -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
    have hsq : (k i : ℝ) ^ 2 ≤ (latticeSq k : ℝ) := by
      exact_mod_cast lattice_sq_coord k i
    have hb : |(k i : ℝ)| < (N : ℝ) + 1 :=
      ((Real.abs_le_sqrt hsq).trans hk).trans_lt (Nat.lt_floor_add_one r)
    have h₁ : k i < (N : ℤ) + 1 := by
      exact_mod_cast (le_abs_self (k i : ℝ)).trans_lt hb
    have h₂ : -(k i) < (N : ℤ) + 1 := by
      exact_mod_cast (neg_le_abs (k i : ℝ)).trans_lt hb
    omega
  let q : Fin d → Fin (2 * N + 1) := fun i =>
    ⟨(k i + (N : ℤ)).toNat, by
      have h := coord i
      omega⟩
  unfold latticeBox
  refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,?_⟩
  funext i
  change ((k i + (N : ℤ)).toNat : ℤ) - (N : ℤ) = k i
  have h := coord i
  omega

theorem lattice_cube (d : ℕ) {s : ℝ} (hs : 0 < s) :
    let S := {k : Mode d | 0 < |(lattice d).ω k| ∧ |(lattice d).ω k| ≤ s}
    (lattice d).σ S < ⊤ ∧ FrequencyCube d s (((lattice d).σ S).toReal) := by
  let S := {k : Mode d | 0 < |(lattice d).ω k| ∧ |(lattice d).ω k| ≤ s}
  let r := s / (2 * Real.pi)
  change Measure.count S < ⊤ ∧ FrequencyCube d s (Measure.count S).toReal
  have hmem (k : Mode d) (h : k ∈ S) : 1 ≤ r ∧ k ∈ latticeBox d ⌊r⌋₊ := by
    have hn : k ≠ 0 := by
      intro he
      have hp := h.1
      rw [he] at hp
      simp [lattice,latticeSq] at hp
    have hr : Real.sqrt (latticeSq k : ℝ) ≤ r := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      rw [mul_comm]
      exact (le_abs_self _).trans h.2
    exact ⟨(lattice_gap k hn).trans hr,mem_latticeBox k r hr⟩
  have hsub : S ⊆ (↑(latticeBox d ⌊r⌋₊) : Set (Mode d)) :=
    fun k hk => (hmem k hk).2
  have hc : Measure.count S ≤ ((latticeBox d ⌊r⌋₊).card : ℝ≥0∞) :=
    calc
      _ ≤ Measure.count (↑(latticeBox d ⌊r⌋₊) : Set (Mode d)) := measure_mono hsub
      _ = _ := Measure.count_apply_finset _
  refine ⟨hc.trans_lt (ENNReal.natCast_lt_top _), Or.inr ?_⟩
  rcases le_or_gt 1 r with h | h
  · right
    refine ⟨h,?_⟩
    have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hc
    rw [ENNReal.toReal_natCast] at hreal
    refine hreal.trans ?_
    change ((latticeBox d ⌊r⌋₊).card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ d
    exact_mod_cast latticeBox_card d ⌊r⌋₊
  · left
    have he : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun k hk => h.not_ge (hmem k hk).1)
    rw [he,measure_empty,ENNReal.toReal_zero]

/-- The real angular embedding uses the same coordinates as the
divergence constraint in the lattice carrier. -/
private def angularLattice (x : Mode d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((lattice d).κ x)

private theorem angularLattice_norm (x : Mode d) :
    ‖angularLattice x‖ = |(lattice d).ω x| := by
  have hsq : (∑ j, ‖(2 * Real.pi) * (x j : ℝ)‖ ^ 2) =
      (2 * Real.pi) ^ 2 * (latticeSq x : ℝ) := by
    simp only [latticeSq,Int.cast_sum,Int.cast_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.norm_eq_abs,sq_abs,mul_pow]
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ j, ‖(2 * Real.pi) * (x j : ℝ)‖ ^ 2) =
    |2 * Real.pi * Real.sqrt (latticeSq x : ℝ)|
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),hsq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem lattice_triangle (d : ℕ) (x y : Mode d) :
    |(lattice d).ω (x + y)| ≤ |(lattice d).ω x| + |(lattice d).ω y| := by
  have hadd : angularLattice (x + y) = angularLattice x + angularLattice y := by
    ext j
    change (2 * Real.pi) * ((x j + y j : ℤ) : ℝ) =
      (2 * Real.pi) * (x j : ℝ) + (2 * Real.pi) * (y j : ℝ)
    rw [Int.cast_add,mul_add]
  rw [← angularLattice_norm (x + y),← angularLattice_norm x,
    ← angularLattice_norm y,hadd]
  exact norm_add_le _ _

theorem lattice_vector (d : ℕ) (x : Mode d) :
    ‖(WithLp.toLp 2 (fun j => (((lattice d).κ x j) : ℂ)) : Components d)‖ =
      |(lattice d).ω x| := by
  rw [← angularLattice_norm x,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  change Real.sqrt (∑ j, ‖((lattice d).κ x j : ℂ)‖ ^ 2) =
    Real.sqrt (∑ j, ‖(lattice d).κ x j‖ ^ 2)
  simp only [Complex.norm_real]

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
