import OldroydBConcentration.Spine.RowT
import OldroydBConcentration.Spine.RowS
import OldroydBConcentration.Spine.RowP
import OldroydBConcentration.Spine.Support
import OldroydBConcentration.Spine.SmallShifts
import OldroydBConcentration.Spine.Sparse
import OldroydBConcentration.Spine.Separation

/-!
Quantitative concentration for Peng's cubic convolution problem (arXiv:2606.27606).
The statements use the three finite sums from the public problem. The
common-shift consequence follows from T alone, without importing a proof
of that consequence or assuming the unrestricted sharp inequality.
-/

namespace OldroydBConcentration
open Finset

/-- Two simultaneous bounds on the cubic convolution of every finite input. -/
theorem main (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (1986/1000) * A N x * E3 N x + (27/1000) * X N x 18 20 (19/20) ∧
    C N x ≤ (19998/10000) * A N x * E3 N x + (117/10000) * X N x 26 29 (97/100) :=
  ⟨concentration_T RowT.allocation RowT.bounds.1 RowT.bounds.2 N x hx cut,
   concentration_S RowS.allocation RowS.bounds.1 RowS.bounds.2 N x hx cut⟩

/-- Neither implication assumes that a violating sequence exists. -/
theorem concentration_required (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (bad : 2 * A N x * E3 N x < C N x) :
    (14/27) * A N x * E3 N x < X N x 18 20 (19/20) ∧
    (2/117) * A N x * E3 N x < X N x 26 29 (97/100) :=
  ⟨necessary_T N x (main N x hx cut).1 bad, necessary_S N x (main N x hx cut).2 bad⟩

/-- The sharp upper bound on the region covered by either test. -/
theorem sharp_of_low_concentration (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (small : X N x 18 20 (19/20) ≤ (14/27) * A N x * E3 N x ∨
      X N x 26 29 (97/100) ≤ (2/117) * A N x * E3 N x) :
    C N x ≤ 2 * A N x * E3 N x := by
  apply le_of_not_gt
  intro bad
  obtain ⟨ht, hs⟩ := concentration_required N x hx cut bad
  exact small.elim (not_le_of_gt ht) (not_le_of_gt hs)

/-- Specialization to the statement of R2.H2.R1.common_shift. -/
theorem common_shift (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ k, N < k → x k = 0) (bad : 2 * A N x * E3 N x < C N x) :
    let u := fun i : ℕ => (i:ℝ) * Real.sqrt i * x i
    ∃ n ∈ Icc 1 N, 0 < x n ∧ (19/20:ℝ) * E3 N x < (∑ i ∈ Icc 1 N, u i * u (i+n)) ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < x (i+k*n) := by
  exact common_shift_of_T N x hx hs (main N x hx hs).1 bad

/-- Both normalized functional statements, for a nonzero mass-energy product. -/
theorem normalized (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (pos : 0 < A N x * E3 N x) :
    C N x / (A N x * E3 N x) ≤ 1986/1000 + (27/1000) * share N x 18 20 (19/20) ∧
    C N x / (A N x * E3 N x) ≤ 19998/10000 + (117/10000) * share N x 26 29 (97/100) := by
  obtain ⟨ht, hs⟩ := main N x hx cut
  rw [mul_assoc (1986/1000 : ℝ)] at ht
  rw [mul_assoc (19998/10000 : ℝ)] at hs
  exact ⟨normalized_bound pos ht, normalized_bound pos hs⟩

/-- Inclusion of the two sets of witnesses in the common normalization.
The inequalities also give positive published mass by transitivity. -/
theorem specialization (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (pos : 0 < A N x * E3 N x)
    (bad : 2 * A N x * E3 N x < C N x) :
    14/27 < share N x 18 20 (19/20) ∧
    share N x 18 20 (19/20) ≤ publishedMass N x / (A N x * E3 N x) ∧
    2/117 < share N x 26 29 (97/100) := by
  obtain ⟨ht, hs⟩ := concentration_required N x hx cut bad
  unfold share
  refine ⟨(lt_div_iff₀ pos).mpr ?_, div_le_div_of_nonneg_right
    (included_T N x hx) pos.le, (lt_div_iff₀ pos).mpr ?_⟩
  · rwa [← mul_assoc]
  · rwa [← mul_assoc]

/-- The third estimate only tests run length and final index. -/
theorem concentration_P (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (199967/100000) * A N x * E3 N x +
      (957/100000) * longMass N x 29 34 := by
  have h := concentration_zero RowP.allocation RowP.bounds.1 RowP.bounds.2 N x hx cut
  linarith only [h]

/-- Every finite nonnegative input, including the zero sequence. -/
theorem universal (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200924/100000) * A N x * E3 N x := by
  linarith only [concentration_P N x hx cut, longMass_le N x hx 29 34]

/-- More than 1/29 of the mass-energy product must lie on qualifying runs. -/
theorem necessary_P (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (bad : 2 * A N x * E3 N x < C N x) :
    (1/29) * A N x * E3 N x < longMass N x 29 34 := by
  linarith only [concentration_P N x hx cut, bad]

theorem sharp_of_small_P (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (small : longMass N x 29 34 ≤ (1/29) * A N x * E3 N x) :
    C N x ≤ 2 * A N x * E3 N x :=
  le_of_not_gt fun bad => (not_le_of_gt (necessary_P N x hx cut bad)) small

/-- An active step and 29 positive terms, all strictly beyond six steps.
The hypothesis is weaker than a strict violation of the conjecture. -/
theorem progression_of_excess (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (excess : (199967/100000) * A N x * E3 N x < C N x) :
    ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 6*n < a ∧
      (∀ k < 29, 0 < x (a+k*n)) ∧ 34*n < a+28*n ∧ a+28*n ≤ N := by
  have hp : 0 < longMass N x 29 34 := by
    linarith only [excess, concentration_P N x hx cut]
  obtain ⟨n, a, hn, hnN, hxn, _, hpos, hfar, hlast⟩ :=
    longMass_progression hx cut (by decide : 0 < 29) hp
  exact ⟨n, a, hn, hnN, hxn, by omega, hpos, hfar, hlast⟩

/-- Every positive-index support contained in [m,M] with M ≤ 34m. -/
theorem support_width (N m M : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (supp : ∀ i, 0 < i → x i ≠ 0 → m ≤ i ∧ i ≤ M) (hwidth : M ≤ 34*m) :
    C N x ≤ (199967/100000) * A N x * E3 N x := by
  have h := concentration_P N x hx cut
  rw [longMass_eq_zero_of_support cut supp hwidth, mul_zero, add_zero] at h
  exact h

/-- The public witness can occur even inside the region with bound 1.986. -/
theorem sample_bound : C 20 sample ≤ (1986/1000) * A 20 sample * E3 20 sample := by
  have h := (main 20 sample sample_nonneg sample_cut).1
  rw [separation.2, mul_zero, add_zero] at h
  exact h

open scoped Classical

/-- A cardinality restriction independent of the width of the support. -/
theorem sparse_support (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (hcard : ((Icc 1 N).filter (fun i => x i ≠ 0)).card ≤ 29) :
    C N x ≤ (199967/100000) * A N x * E3 N x := by
  apply le_of_not_gt
  intro excess
  have hc := support_card_of_progression (progression_of_excess N x hx cut excess)
  exact (by decide : ¬ (30 : ℕ) ≤ 29) (hc.trans hcard)

/-- A criterion using only the ordinary sum of x over small shifts. -/
theorem half_mass (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (hm : (∑ n ∈ Icc 1 N, if 20*n < N then x n else 0) ≤ A N x / 2) :
    C N x ≤ (19995/10000) * A N x * E3 N x :=
  T_of_half_mass N x hx cut (main N x hx cut).1 hm

/-- The remaining class is specified entirely by the input sequence.
It does not use C or assume the failure of any upper bound. -/
def Residual (N : ℕ) (x : ℕ → ℝ) : Prop :=
  (14/27) * A N x * E3 N x < X N x 18 20 (19/20) ∧
  (2/117) * A N x * E3 N x < X N x 26 29 (97/100) ∧
  (1/29) * A N x * E3 N x < longMass N x 29 34 ∧
  (14/27) * A N x < (∑ n ∈ Icc 1 N, if 20*n < N then x n else 0) ∧
  30 ≤ ((Icc 1 N).filter (fun i => x i ≠ 0)).card ∧
  ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 6*n < a ∧
    (∀ k < 29, 0 < x (a+k*n)) ∧ 34*n < a+28*n ∧ a+28*n ≤ N

theorem residual_of_violation (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (bad : 2 * A N x * E3 N x < C N x) :
    Residual N x := by
  obtain ⟨ht, hs⟩ := concentration_required N x hx cut bad
  have ha : 0 ≤ A N x := by
    unfold A
    exact sum_nonneg fun i _ => hx i
  have he : 0 ≤ E3 N x := by
    rw [← energy_eq N x]
    unfold energy
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hp := progression_of_excess N x hx cut (by linarith only [bad, mul_nonneg ha he])
  exact ⟨ht, hs, necessary_P N x hx cut bad,
    small_mass_necessary_T N x hx cut (main N x hx cut).1 bad,
    support_card_of_progression hp, hp⟩

/-- Exact reduction of the unrestricted sharp inequality to Residual. -/
theorem sharp_iff_residual :
    (∀ (N : ℕ) (x : ℕ → ℝ), (∀ n, 0 ≤ x n) → (∀ n, N < n → x n = 0) →
      C N x ≤ 2 * A N x * E3 N x) ↔
    (∀ (N : ℕ) (x : ℕ → ℝ), (∀ n, 0 ≤ x n) → (∀ n, N < n → x n = 0) →
      Residual N x → C N x ≤ 2 * A N x * E3 N x) := by
  constructor
  · exact fun h N x hx cut _ => h N x hx cut
  · intro h N x hx cut
    exact le_of_not_gt fun bad =>
      (not_le_of_gt bad) (h N x hx cut (residual_of_violation N x hx cut bad))

end OldroydBConcentration
