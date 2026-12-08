import MasterPackage.UniversalCayleyDefectSupremum
import MasterPackage.GoldbachSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.DiagonalDefectEdges

/-!
SOURCE ONLY — UNCOMPILED.
A generic finite-prefix scalar defect characterizes common cofinal
coordinate convergence. The prefix length and physical cutoff are separate:
the witness cutoff may be arbitrarily large compared with the prefix.
No rate of convergence, interchange of limits, or uniform-in-coordinate
convergence is assumed.
-/

def diagonalDefect (c : ℝ) (g : ℕ → ℝ) (b : ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (k X : ℕ) : ℝ :=
  c + dist (g X) b + ∑ m ∈ Finset.range k, dist (a m X) (t m)

def DiagonalSmallness (c : ℝ) (g : ℕ → ℝ) (b : ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, k ≤ X ∧
    diagonalDefect c g b a t k X < 1 / ((k : ℝ) + 1)

theorem constant_le_diagonalDefect
    (c : ℝ) (g : ℕ → ℝ) (b : ℝ) (a : ℕ → ℕ → ℝ)
    (t : ℕ → ℝ) (k X : ℕ) :
    c ≤ diagonalDefect c g b a t k X := by
  unfold diagonalDefect
  have hs : 0 ≤ ∑ m ∈ Finset.range k, dist (a m X) (t m) :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  linarith [dist_nonneg (x := g X) (y := b)]

theorem global_dist_le_diagonalDefect
    (c : ℝ) (hc : 0 ≤ c) (g : ℕ → ℝ) (b : ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (k X : ℕ) :
    dist (g X) b ≤ diagonalDefect c g b a t k X := by
  unfold diagonalDefect
  have hs : 0 ≤ ∑ m ∈ Finset.range k, dist (a m X) (t m) :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  linarith

theorem coordinate_dist_le_diagonalDefect
    (c : ℝ) (hc : 0 ≤ c) (g : ℕ → ℝ) (b : ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (k X m : ℕ) (hm : m < k) :
    dist (a m X) (t m) ≤ diagonalDefect c g b a t k X := by
  unfold diagonalDefect
  have hs : dist (a m X) (t m) ≤
      ∑ j ∈ Finset.range k, dist (a j X) (t j) :=
    Finset.single_le_sum (fun j _ => dist_nonneg)
      (Finset.mem_range.mpr hm)
  linarith [dist_nonneg (x := g X) (y := b)]

theorem reciprocal_nat_eventually_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 1 / ((k : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro k hk
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h₁ := (div_lt_iff₀ hε).mp hN
  have h₂ := mul_le_mul_of_nonneg_right hNk hε.le
  apply (div_lt_iff₀ (show 0 < (k : ℝ) + 1 by positivity)).mpr
  nlinarith only [h₁, h₂, hε]

/-- Diagonal finite-prefix accuracy gives one simultaneous cofinal sequence. -/
theorem DIAGONAL_SMALLNESS_TO_COFINAL
    (c : ℝ) (hc : 0 ≤ c) (g : ℕ → ℝ) (b : ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (h : DiagonalSmallness c g b a t) :
    c = 0 ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun j : ℕ => g (φ j)) atTop (𝓝 b) ∧
      ∀ m : ℕ, Tendsto (fun j : ℕ => a m (φ j)) atTop (𝓝 (t m)) := by
  classical
  unfold DiagonalSmallness at h
  choose φ hφ hSmall using h
  have hc0 : c = 0 := by
    by_contra hn
    have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hn)
    obtain ⟨N, hN⟩ := reciprocal_nat_eventually_lt c hp
    have hle := constant_le_diagonalDefect c g b a t N (φ N)
    linarith [hSmall N, hN N le_rfl]
  refine ⟨hc0, φ, ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro N
    exact eventually_atTop.2 ⟨N, fun k hk => hk.trans (hφ k)⟩
  · apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := reciprocal_nat_eventually_lt ε hε
    refine ⟨N, ?_⟩
    intro k hk
    exact (global_dist_le_diagonalDefect c hc g b a t k (φ k)).trans_lt
      ((hSmall k).trans (hN k hk))
  · intro m
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := reciprocal_nat_eventually_lt ε hε
    refine ⟨max N (m + 1), ?_⟩
    intro k hk
    have hm : m < k := lt_of_lt_of_le (Nat.lt_succ_self m)
      ((le_max_right N (m + 1)).trans hk)
    exact (coordinate_dist_le_diagonalDefect c hc g b a t k (φ k) m hm).trans_lt
      ((hSmall k).trans (hN k ((le_max_left N (m + 1)).trans hk)))

/-- The converse uses only finite-sum continuity at each fixed prefix. -/
theorem DIAGONAL_SMALLNESS_OF_COFINAL
    (g : ℕ → ℝ) (b : ℝ) (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hg : Tendsto (fun j : ℕ => g (φ j)) atTop (𝓝 b))
    (ha : ∀ m : ℕ, Tendsto (fun j : ℕ => a m (φ j)) atTop (𝓝 (t m))) :
    DiagonalSmallness 0 g b a t := by
  intro k
  have hgd : Tendsto (fun j : ℕ => dist (g (φ j)) b) atTop (𝓝 0) := by
    simpa using hg.dist tendsto_const_nhds
  have had (m : ℕ) : Tendsto (fun j : ℕ => dist (a m (φ j)) (t m))
      atTop (𝓝 0) := by
    simpa using (ha m).dist tendsto_const_nhds
  have hs : Tendsto (fun j : ℕ =>
      ∑ m ∈ Finset.range k, dist (a m (φ j)) (t m)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range k) (fun m _ => had m)
  have hd : Tendsto (fun j : ℕ => diagonalDefect 0 g b a t k (φ j))
      atTop (𝓝 0) := by
    simpa [diagonalDefect] using hgd.add hs
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hd)
    (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) k)
  let j := max J K
  refine ⟨φ j, hK j (le_max_right _ _), ?_⟩
  have hh := hJ j (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

theorem DIAGONAL_SMALLNESS_IFF_COFINAL
    (c : ℝ) (hc : 0 ≤ c) (g : ℕ → ℝ) (b : ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    DiagonalSmallness c g b a t ↔
      c = 0 ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        Tendsto (fun j : ℕ => g (φ j)) atTop (𝓝 b) ∧
        ∀ m : ℕ, Tendsto (fun j : ℕ => a m (φ j)) atTop (𝓝 (t m)) := by
  constructor
  · exact DIAGONAL_SMALLNESS_TO_COFINAL c hc g b a t
  · rintro ⟨rfl, φ, hφ, hg, ha⟩
    exact DIAGONAL_SMALLNESS_OF_COFINAL g b a t φ hφ hg ha

#print axioms DIAGONAL_SMALLNESS_IFF_COFINAL

end MasterPackage.DiagonalDefectEdges
