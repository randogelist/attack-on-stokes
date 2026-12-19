import OZDI_asym.DensityOne.Blocks
import OZDI_asym.DensityOne.Mass
import Mathlib.Tactic.Linarith

/-!
# From offset rows to normalized block estimates

Index n denotes the integer n + 1. The factor below is precisely the
decay used in (8). No coefficient estimate about a later frequency is
needed once the total mass of the basis is bounded.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def decay (K R : ℕ) : ℝ := ((K : ℝ) / (K + 1 : ℝ)) ^ (2 * R)

theorem decay_nonneg (K R : ℕ) : 0 ≤ decay K R := by
  unfold decay
  positivity

theorem scale_point (B n : ℕ) : scale B n * point n ^ B = 1 := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold scale point
  rw [div_pow, one_pow, ← pow_mul, mul_one_div, div_self (pow_ne_zero _ h)]

/-- Every omitted term has the same upper bound, uniformly in n < K. -/
theorem scale_next_le {n K R B r : ℕ} (hn : n < K) (hR : R ≤ B) (hr : B ≤ r) :
    scale B n * point (n + 1) ^ r ≤ decay K R := by
  have hn' : (n : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast (show n + 1 ≤ K from hn)
  have hratio : ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) ≤ (K : ℝ) / (K + 1 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  calc
    _ ≤ scale B n * point (n + 1) ^ B :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (point_mem _).1 (point_mem _).2 hr) (scale_nonneg B n)
    _ = (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) ^ (2 * B) := by
      unfold scale point
      rw [Nat.cast_add, Nat.cast_one, div_pow, one_pow, ← pow_mul, mul_one_div, div_pow]
    _ ≤ ((K : ℝ) / (K + 1 : ℝ)) ^ (2 * B) := pow_le_pow_left₀ (by positivity) hratio _
    _ ≤ decay K R := pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity : 0 < (K : ℝ) + 1)).mpr (by linarith))
      (Nat.mul_le_mul_left 2 hR)

theorem scale_error {n K R B r : ℕ} {x H y : ℝ} (hn : n < K)
    (hR : R ≤ B) (hr : B ≤ r) (hx : x ≤ H) (hH : 0 ≤ H)
    (hy : 0 ≤ y) (hy' : y ≤ point (n + 1)) :
    scale B n * (x * y ^ r) ≤ H * decay K R := by
  calc
    _ ≤ scale B n * (H * point (n + 1) ^ r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hx (pow_le_pow_left₀ hy hy' r) (pow_nonneg hy _) hH)
        (scale_nonneg B n)
    _ = H * (scale B n * point (n + 1) ^ r) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_next_le hn hR hr) hH

/-- The row identity from (7) alone, prior to translation by B. -/
theorem translate_row {u B n l j : ℕ} {A : Finset ℕ}
    {a : ℕ → ℕ → ℂ} {z : ℕ → ℂ} {w : ℂ}
    (hr : ∀ i ∈ A, B ≤ site u i)
    (h : (∑ i ∈ A, z i * ((point l : ℂ) ^ (site u i - B) * a i j)) =
      if l = n then w else 0) :
    (∑ i ∈ A, z i * atomRow u B n a i l j) = if l = n then w else 0 := by
  calc
    _ = ((scale B n : ℂ) * (point l : ℂ) ^ B) *
        (∑ i ∈ A, z i * ((point l : ℂ) ^ (site u i - B) * a i j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have he : (point l : ℂ) ^ site u i =
          (point l : ℂ) ^ B * (point l : ℂ) ^ (site u i - B) := by
        rw [← pow_add, Nat.add_sub_of_le (hr i hi)]
      unfold atomRow
      rw [he]
      ring
    _ = _ := by
      rw [h]
      by_cases hl : l = n
      · subst l
        have hid : (scale B n : ℂ) * (point n : ℂ) ^ B = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, scale_point, Complex.ofReal_one]
        rw [hid, one_mul]
      · rw [if_neg hl, mul_zero]

/-- Sufficient data for a block, with a single basis mass M and height H.
The offset rows are unscaled. No input bounds a count of exceptions. -/
structure OffsetRows (b : Box) (u : ℕ) (A : Finset ℕ) (P : ℕ → IntTest) where
  frame : CoefficientFrame
  B : ℕ
  R : ℕ
  H : ℝ
  M : ℝ
  W : ℝ
  a : ℕ → ℕ → ℂ
  w : ℕ → ℂ
  z : ℕ → ℕ → ℂ
  start : R ≤ B
  late : ∀ i ∈ A, B ≤ site u i
  height_nonneg : 0 ≤ H
  mass_nonneg : 0 ≤ M
  repr_coeff : ∀ i ∈ A, ∀ l : ℕ,
    coefficients (liftTest (P i)) (l + 1) =
      ∑ j ∈ frame.cols, a i j * coefficients (frame.basis j) (l + 1)
  basis_mass : (∑ j ∈ frame.cols, ∑' l : ℕ, ‖coefficients (frame.basis j) (l + 1)‖) ≤ M
  entries : ∀ i ∈ A, ∀ j ∈ frame.cols, ‖a i j‖ ≤ H
  height : ∀ i ∈ A, complexHeight (liftTest (P i)) ≤ H
  base : ∀ i ∈ A, b.base (site u i) ∈ Set.Icc (0 : ℝ) (point frame.K)
  unit_entry : ∃ j ∈ frame.cols, ‖w j‖ = 1
  rows : ∀ n < frame.K, ∀ l ∈ Finset.range (n + 1), ∀ j ∈ frame.cols,
    (∑ i ∈ A, z n i * ((point l : ℂ) ^ (site u i - B) * a i j)) =
      if l = n then w j else 0
  weights : ∀ n < frame.K, (∑ i ∈ A, ‖z n i‖) ≤ W
  gap : W * H * (1 + M) * decay frame.K R < frame.separation

/-- Derive the two scale-dependent bounds and normalized extraction in (8). -/
def OffsetRows.estimates {b : Box} {u : ℕ} {A : Finset ℕ} {P : ℕ → IntTest}
    (s : OffsetRows b u A P) : BlockEstimates b u A P where
  frame := s.frame
  B := s.B
  a := s.a
  w := s.w
  z := s.z
  weightCap := s.W
  evalCap := s.H * decay s.frame.K s.R
  tailCap := s.H * s.M * decay s.frame.K s.R
  repr_coeff := s.repr_coeff
  unit_entry := s.unit_entry
  extract := fun n hn l hl j hj => translate_row s.late (s.rows n hn l hl j hj)
  weight_bound := s.weights
  margin_bound := by
    intro n hn i hi
    exact scale_error hn s.start (s.late i hi) (s.height i hi) s.height_nonneg
      (s.base i hi).1 ((s.base i hi).2.trans (point_strictAnti.antitone hn))
  mass_bound := by
    intro n hn i hi
    have hm := row_mass_bound s.height_nonneg (s.repr_coeff i hi) (s.entries i hi) s.basis_mass
    exact scale_error hn s.start (s.late i hi) hm (mul_nonneg s.height_nonneg s.mass_nonneg)
      (point_mem (n + 1)).1 le_rfl
  eval_nonneg := mul_nonneg s.height_nonneg (decay_nonneg _ _)
  tail_nonneg := mul_nonneg (mul_nonneg s.height_nonneg s.mass_nonneg) (decay_nonneg _ _)
  gap := by
    apply lt_of_eq_of_lt _ s.gap
    ring

theorem HasBlocks.of_offsetRows {b : Box} {u N cost : ℕ} (L : BlockLayout u N cost)
    (supply : ∀ i ∈ L.labels, ∀ A : Finset ℕ, A ⊆ L.block i →
      A.card = L.cap i + 1 → ∀ P : ℕ → IntTest,
        (∀ j ∈ A, Admissible b (site u j) (P j)) → Nonempty (OffsetRows b u A P)) :
    HasBlocks b u N cost := by
  refine ⟨L, ?_⟩
  intro i hi A hA hc P hp
  obtain ⟨s⟩ := supply i hi A hA hc P hp
  exact ⟨s.estimates⟩

/-- An initial shell can pay its entire length without any matrix data. -/
theorem HasBlocks.of_length (b : Box) (u N : ℕ) : HasBlocks b u N N := by
  let L : BlockLayout u N N :=
    { labels := {0}
      block := fun _ => Finset.range N
      cap := fun _ => N
      cover := fun j hj => ⟨0, Finset.mem_singleton_self _, Finset.mem_range.mpr hj⟩
      cost := by simp }
  refine ⟨L, ?_⟩
  intro i _ A hA hc
  have hle : A.card ≤ N := (Finset.card_le_card hA).trans (Finset.card_range N).le
  change A.card = N + 1 at hc
  omega

end Secondgen.Admission.OZDIAsym.DensityOne

end
