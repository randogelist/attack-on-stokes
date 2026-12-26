import Spine.BandContinuity
import Spine.GridSecants
import Spine.MatrixWitness

/-! A criterion for concavity of the genuine variational profile using
only finite real vectors and sine entries at rational mesh points.
There is no assertion here that every grid satisfies the criterion. -/

namespace SteklovOdd

open Filter Set

theorem matrixProfile_le_recip (N : ℕ) {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    matrixProfile N α ≤ oddCosRecip α := by
  rw [← bandProfile_eq_matrixProfile N ha]
  exact bandProfile_le_oddCosRecip N ha

theorem matrixProfile_error {N : ℕ} (hN : 0 < N)
    {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    2 * (oddCosRecip α - matrixProfile N α) < 1 / (N : ℝ) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht : 2 * (1 / (2 * (N : ℝ) + 1)) < 1 / (N : ℝ) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (add_pos (mul_pos zero_lt_two hp) one_pos) hp]
    linarith
  rw [← bandProfile_eq_matrixProfile N ha]
  linarith only [ht, oddCosRecip_le_bandProfile hN ha]

/-- At fixed dimension, an exact midpoint inequality supplies one middle
vector that works simultaneously for every pair of exterior vectors. -/
theorem midpoint_matrix_witness {N : ℕ} (hN : 0 < N) {x y z : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : oddCosRecip x + oddCosRecip z ≤ 2 * oddCosRecip y) :
    ∃ u : Fin N → ℝ, ∀ v w : Fin N → ℝ,
      matrixRatio x v + matrixRatio z w < 2 * matrixRatio y u + 1 / (N : ℝ) := by
  apply matrixWitness_uniform_of_lt hx hy hz
  linarith only [matrixProfile_le_recip N hx, matrixProfile_le_recip N hz,
    matrixProfile_error hN hy, h]

theorem midpoint_of_matrix_witness {N : ℕ} (hN : 0 < N) {x y z : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : MatrixWitness N x y z (1 / (N : ℝ))) :
    oddCosRecip x + oddCosRecip z ≤ 2 * oddCosRecip y + 2 / (N : ℝ) := by
  have he : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by rw [← mul_div_assoc, mul_one]
  rw [he]
  linarith only [h.le hx hy hz, matrixProfile_le_recip N hy,
    matrixProfile_error hN hx, matrixProfile_error hN hz]

/-- The witness can depend on both exterior vectors. Each fixed n uses
finitely many triples, dimension n³, and tolerance n⁻³. -/
def GridPass (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i + 2 < n →
    MatrixWitness (n ^ 3) (meshPoint n i) (meshPoint n (i + 1))
      (meshPoint n (i + 2)) (1 / (n : ℝ) ^ 3)

/-- A single middle vector per triple suffices and follows from concavity. -/
def UniformGridPass (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i + 2 < n →
    ∃ u : Fin (n ^ 3) → ℝ, ∀ v w : Fin (n ^ 3) → ℝ,
      matrixRatio (meshPoint n i) v + matrixRatio (meshPoint n (i + 2)) w <
        2 * matrixRatio (meshPoint n (i + 1)) u + 1 / (n : ℝ) ^ 3

theorem uniformGridPass_of_concave (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip) (n : ℕ) :
    UniformGridPass n := by
  intro i hi hin
  have hn : 0 < n := by omega
  have hx := meshPoint_interior hi (by omega : i < n)
  have hy := meshPoint_interior (Nat.succ_pos i) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) hin
  have h := midpoint_matrix_witness (pow_pos hn 3) hx hy hz
    (mesh_midpoint_of_concave hc hi hin)
  rw [Nat.cast_pow] at h
  exact h

theorem UniformGridPass.gridPass {n : ℕ} (h : UniformGridPass n) : GridPass n := by
  intro i hi hin
  obtain ⟨u, hu⟩ := h i hi hin
  exact fun v w => ⟨u, hu v w⟩

theorem GridPass.midpoint {n : ℕ} (h : GridPass n) {i : ℕ} (hi : 0 < i) (hin : i + 2 < n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) ≤
      2 * oddCosRecip (meshPoint n (i + 1)) + 2 / (n : ℝ) ^ 3 := by
  have hn : 0 < n := by omega
  have hx := meshPoint_interior hi (by omega : i < n)
  have hy := meshPoint_interior (Nat.succ_pos i) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) hin
  have hw := h i hi hin
  rw [← Nat.cast_pow] at hw
  have hm := midpoint_of_matrix_witness (pow_pos hn 3) hx hy hz hw
  rw [Nat.cast_pow] at hm
  exact hm

/-- Arbitrarily large passing grids suffice. A bad chord would survive
at every sufficiently fine scale, even after the quadratic correction. -/
theorem oddCosRecip_concave_iff_cofinal_grid :
    ConcaveOn ℝ (Ioo 0 1) oddCosRecip ↔ ∀ M : ℕ, ∃ n ≥ M, GridPass n := by
  constructor
  · exact fun hc M => ⟨M, le_rfl, (uniformGridPass_of_concave hc M).gridPass⟩
  · intro h
    apply concaveOn_of_mesh_error oddCosRecip_continuousOn_interior
    intro M
    obtain ⟨n, hMn, hn⟩ := h M
    exact ⟨n, hMn, fun _ hi hin => hn.midpoint hi hin⟩

/-- It is enough to solve the vector tests for all sufficiently large n.
No endpoints, derivatives, limits of eigenvectors or maximizers appear
in the finite tests. -/
theorem oddCosRecip_concave_iff_eventual_grid :
    ConcaveOn ℝ (Ioo 0 1) oddCosRecip ↔ ∀ᶠ n : ℕ in atTop, GridPass n := by
  constructor
  · intro hc
    exact Eventually.of_forall (fun n => (uniformGridPass_of_concave hc n).gridPass)
  · intro h
    apply oddCosRecip_concave_iff_cofinal_grid.mpr
    intro M
    obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop M).and h).exists
    exact ⟨n, hn, hp⟩

theorem oddCosRecip_concave_iff_grid :
    ConcaveOn ℝ (Ioo 0 1) oddCosRecip ↔ ∀ n : ℕ, GridPass n :=
  ⟨fun hc n => (uniformGridPass_of_concave hc n).gridPass,
    fun h => oddCosRecip_concave_iff_eventual_grid.mpr (Eventually.of_forall h)⟩

theorem oddCosRecip_concave_iff_uniform_grid :
    ConcaveOn ℝ (Ioo 0 1) oddCosRecip ↔ ∀ n : ℕ, UniformGridPass n :=
  ⟨uniformGridPass_of_concave, fun h =>
    oddCosRecip_concave_iff_grid.mpr (fun n => (h n).gridPass)⟩

/-- A failure of concavity would have a finite-dimensional obstruction
on every large enough mesh. The two exterior vectors defeat every
middle vector at the specified tolerance. -/
theorem grid_obstructions_of_not_concave (h : ¬ ConcaveOn ℝ (Ioo 0 1) oddCosRecip) :
    ∃ M : ℕ, ∀ n ≥ M, ∃ i : ℕ, 0 < i ∧ i + 2 < n ∧
      ∃ v w : Fin (n ^ 3) → ℝ, ∀ u : Fin (n ^ 3) → ℝ,
        2 * matrixRatio (meshPoint n (i + 1)) u + 1 / (n : ℝ) ^ 3 ≤
          matrixRatio (meshPoint n i) v + matrixRatio (meshPoint n (i + 2)) w := by
  have hf := mt oddCosRecip_concave_iff_cofinal_grid.mpr h
  obtain ⟨M, hM⟩ := not_forall.mp hf
  refine ⟨M, ?_⟩
  intro n hn
  have hfail : ¬ GridPass n := fun hp => hM ⟨n, hn, hp⟩
  obtain ⟨i, hi⟩ := not_forall.mp hfail
  obtain ⟨hi₀, hi⟩ := Classical.not_imp.mp hi
  obtain ⟨hin, hbad⟩ := Classical.not_imp.mp hi
  obtain ⟨v, hv⟩ := not_forall.mp hbad
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨i, hi₀, hin, v, w, fun u => le_of_not_gt (fun hu => hw ⟨u, hu⟩)⟩

end SteklovOdd
