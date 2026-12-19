import OZDI_NONFULL_DENSITY_EQUIVALENCE.Spine.Bounds

/-!
# Odd-zeta jets at positive shifts

The positive lower density statement uses integer denominators and the
sample test uses unbounded total degrees after fixing each prefix.
No density bound is assumed in the equivalence.
-/

namespace Secondgen.Admission

open Nonfull

/-- Each prefix has one degree threshold valid for every sample size. -/
theorem OZDI_NONFULL_STABILIZATION (I : Finset Index) (N : ℕ) :
    ∃ D₀ : ℕ, ∀ b D : ℕ, D₀ ≤ D →
      H (jets I N) b D = (badSites (jets I N)).card ^ b :=
  stabilize (jets I N)

/-- On a fixed prefix, testing cofinally in degree is enough. -/
theorem OZDI_NONFULL_DEGREE_TEST (I : Finset Index) (N b : ℕ) :
    (∀ K : ℕ, ∃ D ≥ K, 2 * H (jets I N) b D ≤ N ^ b) ↔
      ∀ D : ℕ, 2 * H (jets I N) b D ≤ N ^ b :=
  (cofinal_iff (jets I N) b).trans (all_degrees_iff (jets I N) b).symm

/-- A finite-prefix estimate with no division, valid for each sample size. -/
theorem OZDI_NONFULL_COUNT (I : Finset Index) (N b : ℕ)
    (htest : ∀ K : ℕ, ∃ D ≥ K, 2 * H (jets I N) b D ≤ N ^ b) :
    N ≤ 2 * b * goodCount (jets I N) :=
  lower_of_half (counts (jets I N)) b ((cofinal_iff (jets I N) b).mp htest)

/-- Positive lower density of individually independent shifts is equivalent
to one fixed sample size passing the common-relation half-count test. -/
theorem OZDI_NONFULL_DENSITY_EQUIVALENCE (I : Finset Index) :
    (∃ c : ℕ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, N ≤ c * goodCount (jets I N)) ↔
    (∃ b : ℕ, 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ K : ℕ,
      ∃ D ≥ K, 2 * H (jets I N) b D ≤ N ^ b) := by
  constructor
  · rintro ⟨c, hc, N₀, h⟩
    refine ⟨c, hc, N₀ + 1, ?_⟩
    intro N hN
    apply (cofinal_iff (jets I N) c).mpr
    exact half_of_lower (counts (jets I N)) c (by omega) (h N (by omega))
  · rintro ⟨b, hb, N₀, h⟩
    refine ⟨2 * b, by omega, N₀, ?_⟩
    intro N hN
    exact OZDI_NONFULL_COUNT I N b (h N hN)

/-- The input at the ceiling square root allows zero natural density.
The arithmetic half-count premise is explicit. -/
theorem OZDI_NONFULL_SQRT (I : Finset Index) (N : ℕ) (hn : 0 < N)
    (htest : ∀ K : ℕ, ∃ D ≥ K, 2 * H (jets I N) (rootSize N) D ≤ N ^ rootSize N) :
    N ≤ 2 * rootSize N * goodCount (jets I N) ∧
      rootSize N ≤ 2 * goodCount (jets I N) + 1 := by
  have h := OZDI_NONFULL_COUNT I N (rootSize N) htest
  exact ⟨h, root_lower hn h⟩

end Secondgen.Admission
