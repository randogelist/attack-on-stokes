import Ramps

/-!
# Finite quantile pieces

A source cell j carries constant density g j. The target cell i carries
constant density p i. In cumulative mass coordinates the two cells are
intervals. Cutting the source at the target breakpoints and conversely
therefore gives two descriptions of the same mass.
-/

noncomputable section
namespace Peng.Ramps
open Finset

/-- Mass strictly before index n. -/
def cum (g : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, g j

def clamp01 (t : ℝ) := min 1 (max 0 t)

/-- Source coordinate of the i-th target breakpoint, clipped to cell j. -/
def X (g p : ℕ → ℝ) (j i : ℕ) : ℝ :=
  j + clamp01 ((cum p i - cum g j) / g j)

/-- Target coordinate of the j-th source breakpoint, clipped to cell i.
All endpoint and monotonicity results for X apply with g and p exchanged. -/
abbrev Y (g p : ℕ → ℝ) (i j : ℕ) := X p g i j

variable {g p : ℕ → ℝ} {N M j k i h : ℕ}

@[simp] theorem cum_zero (g : ℕ → ℝ) : cum g 0 = 0 := by simp [cum]

theorem cum_succ (g : ℕ → ℝ) (j : ℕ) : cum g (j+1) = cum g j + g j :=
  sum_range_succ _ _

theorem cum_mono (hg : ∀ r < N, 0 < g r) (hjk : j ≤ k) (hk : k ≤ N) :
    cum g j ≤ cum g k :=
  sum_le_sum_of_subset_of_nonneg (range_mono hjk)
    fun r hr _ => (hg r ((mem_range.mp hr).trans_le hk)).le

theorem clamp01_monotone : Monotone clamp01 :=
  fun _ _ hab => min_le_min le_rfl (max_le_max le_rfl hab)

private theorem clamp01_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  rw [clamp01, max_eq_left ht, min_eq_right zero_le_one]

private theorem clamp01_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 :=
  min_eq_left (ht.trans (le_max_right _ _))

theorem X_bounds (g p : ℕ → ℝ) (j i : ℕ) :
    (j : ℝ) ≤ X g p j i ∧ X g p j i ≤ (j : ℝ) + 1 := by
  unfold X clamp01
  exact ⟨le_add_of_nonneg_right (le_min zero_le_one (le_max_left _ _)),
    add_le_add_right (min_le_left _ _) _⟩

private theorem X_of_le (hj : 0 < g j) (hle : cum p i ≤ cum g j) :
    X g p j i = (j : ℝ) := by
  rw [X, clamp01_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hj.le), add_zero]

private theorem X_of_ge (hj : 0 < g j) (hge : cum g (j+1) ≤ cum p i) :
    X g p j i = (j : ℝ) + 1 := by
  rw [cum_succ] at hge
  rw [X, clamp01_one ((le_div_iff₀ hj).mpr (by linarith))]

/-- The first cut is the left endpoint of the cell. -/
theorem X_zero (p : ℕ → ℝ) (hg : ∀ r < N, 0 < g r) (hj : j < N) :
    X g p j 0 = (j : ℝ) := by
  apply X_of_le (hg j hj)
  rw [cum_zero, ← cum_zero g]
  exact cum_mono hg (Nat.zero_le _) hj.le

/-- Equal total masses suffice to put the last cut at the right endpoint. -/
theorem X_last (hg : ∀ r < N, 0 < g r) (hj : j < N)
    (htotal : cum g N = cum p M) : X g p j M = (j : ℝ) + 1 :=
  X_of_ge (hg j hj) ((cum_mono hg (Nat.succ_le_of_lt hj) le_rfl).trans_eq htotal)

theorem X_end (hg : ∀ r < N, 0 < g r) (hj : j < N)
    (hg₁ : ∑ r ∈ range N, g r = 1) (hp₁ : ∑ r ∈ range M, p r = 1) :
    X g p j M = (j : ℝ) + 1 :=
  X_last hg hj (hg₁.trans hp₁.symm)

/-- Cuts are ordered up to and including the last target breakpoint. -/
theorem X_mono (hj : 0 < g j) (hp : ∀ r < M, 0 < p r) (hih : i ≤ h) (hh : h ≤ M) :
    X g p j i ≤ X g p j h := by
  unfold X
  exact add_le_add le_rfl (clamp01_monotone (div_le_div_of_nonneg_right
    (sub_le_sub (cum_mono hp hih hh) le_rfl) hj.le))

/-- For globally nonnegative target masses, monotonicity also holds outside
the chosen finite range. -/
theorem X_monotone (hj : 0 < g j) (hp : ∀ r, 0 ≤ p r) : Monotone (X g p j) := by
  intro i h hih
  have hcum : cum p i ≤ cum p h :=
    sum_le_sum_of_subset_of_nonneg (range_mono hih) (fun r _ _ => hp r)
  exact add_le_add le_rfl (clamp01_monotone (div_le_div_of_nonneg_right
    (sub_le_sub hcum le_rfl) hj.le))

/-- The mass cut off before t is the difference of two clipped prefixes. -/
private theorem clamp01_mass (s t d : ℝ) (hd : 0 < d) :
    d * clamp01 ((t-s)/d) = min (s+d) t - min s t := by
  rcases le_total t s with h | h
  · rw [clamp01_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le),
      min_eq_right (by linarith : t ≤ s+d), min_eq_right h]
    ring
  rw [min_eq_left h]
  rcases le_total (s+d) t with h' | h'
  · rw [clamp01_one ((le_div_iff₀ hd).mpr (by linarith)), min_eq_left h']
    ring
  · have h₀ : 0 ≤ (t-s)/d := div_nonneg (sub_nonneg.mpr h) hd.le
    have h₁ : (t-s)/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    rw [clamp01, max_eq_right h₀, min_eq_right h₁, min_eq_right h']
    field_simp

theorem X_mass (hj : 0 < g j) (p : ℕ → ℝ) (i : ℕ) :
    g j * (X g p j i - j) =
      min (cum g (j+1)) (cum p i) - min (cum g j) (cum p i) := by
  rw [X, add_sub_cancel_left, cum_succ]
  exact clamp01_mass _ _ _ hj

/-- The two corresponding pieces have identical mass, including empty pieces. -/
theorem quantile_mass (hj : 0 < g j) (hi : 0 < p i) :
    g j * (X g p j (i+1) - X g p j i) =
      p i * (Y g p i (j+1) - Y g p i j) := by
  calc
    _ = g j * (X g p j (i+1) - j) - g j * (X g p j i - j) := by ring
    _ = p i * (Y g p i (j+1) - i) - p i * (Y g p i j - i) := by
      unfold Y
      rw [X_mass hj, X_mass hj, X_mass hi, X_mass hi]
      simp only [min_comm]
      ring
    _ = _ := by ring

theorem quantile_nonempty_iff (hj : 0 < g j) (hi : 0 < p i) :
    X g p j i < X g p j (i+1) ↔ Y g p i j < Y g p i (j+1) := by
  rw [← sub_pos, ← sub_pos (a := Y g p i (j+1)),
    ← mul_pos_iff_of_pos_left hj, quantile_mass hj hi, mul_pos_iff_of_pos_left hi]

/-- Intercept for the affine map with slope g j / p i. -/
def quantileOffset (g p : ℕ → ℝ) (j i : ℕ) :=
  Y g p i j - g j / p i * X g p j i

theorem quantile_affine (hj : 0 < g j) (hi : 0 < p i) :
    affine (g j / p i) (quantileOffset g p j i) (X g p j i) = Y g p i j ∧
    affine (g j / p i) (quantileOffset g p j i) (X g p j (i+1)) = Y g p i (j+1) := by
  have he : g j / p i * (X g p j (i+1) - X g p j i) = Y g p i (j+1) - Y g p i j := by
    rw [div_mul_eq_mul_div, div_eq_iff hi.ne', quantile_mass hj hi, mul_comm]
  unfold affine quantileOffset
  constructor
  · ring
  · linarith only [he]

/-- A nonempty piece belongs to cells with overlapping mass intervals. -/
theorem quantile_overlap (hj : 0 < g j) (hne : X g p j i < X g p j (i+1)) :
    cum p i < cum g (j+1) ∧ cum g j < cum p (i+1) := by
  constructor
  · by_contra! h
    rw [X_of_ge hj h] at hne
    exact hne.not_ge (X_bounds _ _ _ _).2
  · by_contra! h
    rw [X_of_le hj h] at hne
    exact hne.not_ge (X_bounds _ _ _ _).1

private theorem X_cells_le (g p : ℕ → ℝ) (hjk : j < k) (i h : ℕ) :
    X g p j i ≤ X g p k h := by
  have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hjk)
  exact (X_bounds _ _ _ _).2.trans (hcast.trans (X_bounds _ _ _ _).1)

/-- Nonempty source pieces in left-to-right order have images in that same order. -/
theorem Y_ordered (hg : ∀ r < N, 0 < g r) (hp : ∀ r < M, 0 < p r)
    (hj : j < N) (hk : k < N) (hi : i < M) (hh : h < M)
    (hne : X g p j i < X g p j (i+1)) (hne' : X g p k h < X g p k (h+1))
    (hord : X g p j (i+1) ≤ X g p k h) :
    Y g p i (j+1) ≤ Y g p h k := by
  have hjk : j ≤ k := by
    by_contra! hkj
    exact (hne.trans_le hord).not_ge (X_cells_le _ _ hkj _ _)
  rcases hjk.eq_or_lt with he | hlt
  · subst k
    have hih : i < h := by
      by_contra! hhi
      exact (hne.trans_le hord).not_ge (X_mono (hg j hj) hp hhi hi.le)
    exact X_cells_le _ _ hih _ _
  have hih : i ≤ h := by
    by_contra! hhi
    have h₁ := cum_mono hp (Nat.succ_le_of_lt hhi) hi.le
    have h₂ := (quantile_overlap (hg j hj) hne).1
    have h₃ := cum_mono hg (Nat.succ_le_of_lt hlt) hk.le
    have h₄ := (quantile_overlap (hg k hk) hne').2
    exact (h₁.trans_lt (h₂.trans_le h₃)).not_ge h₄.le
  rcases hih.eq_or_lt with he | hlt'
  · subst h
    exact X_mono (hp i hi) hg (Nat.succ_le_of_lt hlt) hk.le
  · exact X_cells_le _ _ hlt' _ _

/-- Distinct nonempty pieces have disjoint interiors on both axes, with the
same choice of order. Adjacent endpoints may coincide. -/
theorem quantile_disjoint (hg : ∀ r < N, 0 < g r) (hp : ∀ r < M, 0 < p r)
    (hj : j < N) (hk : k < N) (hi : i < M) (hh : h < M)
    (hne : X g p j i < X g p j (i+1)) (hne' : X g p k h < X g p k (h+1))
    (hd : (j,i) ≠ (k,h)) :
    (X g p j (i+1) ≤ X g p k h ∧ Y g p i (j+1) ≤ Y g p h k) ∨
    (X g p k (h+1) ≤ X g p j i ∧ Y g p h (k+1) ≤ Y g p i j) := by
  have ho : X g p j (i+1) ≤ X g p k h ∨ X g p k (h+1) ≤ X g p j i := by
    rcases lt_trichotomy j k with hlt | he | hgt
    · exact Or.inl (X_cells_le _ _ hlt _ _)
    · subst k
      rcases lt_trichotomy i h with hlt | he | hgt
      · exact Or.inl (X_mono (hg j hj) hp (Nat.succ_le_of_lt hlt) hh.le)
      · exact (hd (by rw [he])).elim
      · exact Or.inr (X_mono (hg j hj) hp (Nat.succ_le_of_lt hgt) hi.le)
    · exact Or.inr (X_cells_le _ _ hgt _ _)
  rcases ho with h₁ | h₂
  · exact Or.inl ⟨h₁, Y_ordered hg hp hj hk hi hh hne hne' h₁⟩
  · exact Or.inr ⟨h₂, Y_ordered hg hp hk hj hh hi hne' hne h₂⟩

end Peng.Ramps
