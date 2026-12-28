import Mathlib

/-! BX104–105. The two prime contributions have different Dirichlet indices.
The finite cutoff is taken before cancellation. The prime-distribution
limit for the comparison weights is supplied explicitly. -/

noncomputable section
namespace HilbertXII.Dirichlet

open Filter
open scoped Topology BigOperators

/-- An enumeration of the included prime ideals, with finite norm cuts.
Several indices may have the same norm. -/
structure PrimeIndex where
  Q : ℕ → ℕ
  pos : ∀ p, 0 < Q p
  places : ℕ → Finset ℕ
  spec : ∀ X p, p ∈ places X ↔ Q p ≤ X

namespace PrimeIndex

variable (A : PrimeIndex)

/-- The interval of (175) is open at √X and closed at X. -/
def moving (w : ℕ → ℂ) (X : ℕ) : ℂ :=
  ∑ p ∈ A.places X \ A.places (Nat.sqrt X), w p / (A.Q p : ℂ)

/-- The ordinary cutoff sum at s=1 before normalization. The coefficient
at Q is w, and that at Q² is −Qw. Add all contributions at equal indices. -/
def pairedCut (w : ℕ → ℂ) (X : ℕ) : ℂ :=
  (∑ p ∈ A.places X, w p / (A.Q p : ℂ)) -
  ∑ p ∈ (A.places X).filter (fun p => A.Q p ^ 2 ≤ X),
    (A.Q p : ℂ) * w p / (A.Q p : ℂ) ^ 2

/-- The j-th normalizer weight b j already includes the factor 2^(-j).
Only pairs with total ordinary index at most X are retained. -/
def ordinary (b w : ℕ → ℂ) (X : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (X + 1), b j * A.pairedCut w (X / 2 ^ j)

private theorem sqrt_subset (X : ℕ) : A.places (Nat.sqrt X) ⊆ A.places X := by
  intro p hp
  exact (A.spec X p).mpr (((A.spec _ p).mp hp).trans (Nat.sqrt_le_self X))

theorem moving_eq_sub (w : ℕ → ℂ) (X : ℕ) :
    A.moving w X =
      (∑ p ∈ A.places X, w p / (A.Q p : ℂ)) -
      ∑ p ∈ A.places (Nat.sqrt X), w p / (A.Q p : ℂ) := by
  unfold moving
  rw [Finset.sum_sdiff_eq_sub (A.sqrt_subset X)]

/-- Exact cancellation at every ordinary cutoff, including X=0. -/
theorem pairedCut_eq_moving (w : ℕ → ℂ) (X : ℕ) :
    A.pairedCut w X = A.moving w X := by
  have hs : (A.places X).filter (fun p => A.Q p ^ 2 ≤ X) =
      A.places (Nat.sqrt X) := by
    ext p
    rw [Finset.mem_filter, ← Nat.le_sqrt', ← A.spec]
    exact ⟨And.right, fun h => ⟨A.sqrt_subset X h, h⟩⟩
  rw [A.moving_eq_sub, pairedCut, hs]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p _
  have hn : (A.Q p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (A.pos p).ne'
  rw [sq, mul_div_mul_left _ _ hn]

/-- Every finite set of enumerated places eventually lies in the cutoff. -/
theorem places_exhaust : Tendsto A.places atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro s
  filter_upwards [eventually_ge_atTop (s.sup A.Q)] with X hX
  intro p hp
  exact (A.spec X p).mpr ((Finset.le_sup (f := A.Q) hp).trans hX)

private theorem sqrt_exhaust : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro X
  filter_upwards [eventually_ge_atTop (X * X)] with Y hY
  exact Nat.le_sqrt.mpr hY

/-- The moving interval discards every summable perturbation. -/
theorem moving_limit {w u : ℕ → ℂ} {m : ℂ}
    (hu : Tendsto (A.moving u) atTop (𝓝 m))
    (he : Summable (fun p => (w p - u p) / (A.Q p : ℂ))) :
    Tendsto (A.moving w) atTop (𝓝 m) := by
  let e : ℕ → ℂ := fun p => (w p - u p) / (A.Q p : ℂ)
  let S : ℕ → ℂ := fun X => ∑ p ∈ A.places X, e p
  have hsum : Tendsto (fun s : Finset ℕ => ∑ p ∈ s, e p) atTop (𝓝 (∑' p, e p)) :=
    he.hasSum
  have hs : Tendsto S atTop (𝓝 (∑' p, e p)) := hsum.comp A.places_exhaust
  have ht := hu.add (hs.sub (hs.comp sqrt_exhaust))
  rw [sub_self, add_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall ?_
  intro X
  change A.moving u X + (S X - S (Nat.sqrt X)) = A.moving w X
  have hsub : S X - S (Nat.sqrt X) =
      ∑ p ∈ A.places X \ A.places (Nat.sqrt X), e p := by
    unfold S
    rw [Finset.sum_sdiff_eq_sub (A.sqrt_subset X)]
  rw [hsub]
  unfold moving
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold e
  rw [sub_div]
  abel

theorem ordinary_eq_tsum (b w : ℕ → ℂ) (X : ℕ) :
    A.ordinary b w X = ∑' j : ℕ, b j * A.moving w (X / 2 ^ j) := by
  unfold ordinary
  simp_rw [A.pairedCut_eq_moving]
  symm
  apply tsum_eq_sum
  intro j hj
  have hj' : X < j := by
    rw [Finset.mem_range] at hj
    omega
  have hpow : X < 2 ^ j := hj'.trans Nat.lt_two_pow_self
  rw [Nat.div_eq_of_lt hpow]
  simp [moving]

private theorem dyadic_exhaust (j : ℕ) :
    Tendsto (fun X : ℕ => X / 2 ^ j) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro N
  filter_upwards [eventually_ge_atTop (N * 2 ^ j)] with X hX
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr hX

/-- Convolution with the dyadic normalizer preserves the ordinary limit.
HasSum on ℕ is unconditional, hence the complex normalizer is absolutely
summable. The prime moving sums are only required to converge in X. -/
theorem ordinary_limit {b w u : ℕ → ℂ} {m c : ℂ}
    (hb : HasSum b c) (hu : Tendsto (A.moving u) atTop (𝓝 m))
    (he : Summable (fun p => (w p - u p) / (A.Q p : ℂ))) :
    Tendsto (A.ordinary b w) atTop (𝓝 (c * m)) := by
  have hw := A.moving_limit hu he
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hw).exists_norm_le
  let f : ℕ → ℕ → ℂ := fun X j => b j * A.moving w (X / 2 ^ j)
  have hsum : Summable (fun j => ‖b j‖ * B) := hb.summable.norm.mul_right B
  have hlim : ∀ j, Tendsto (fun X => f X j) atTop (𝓝 (b j * m)) := by
    intro j
    exact (hw.comp (dyadic_exhaust j)).const_mul (b j)
  have hdom : ∀ᶠ X in atTop, ∀ j, ‖f X j‖ ≤ ‖b j‖ * B := by
    refine Eventually.of_forall ?_
    intro X j
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ ⟨X / 2 ^ j, rfl⟩) (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun j => b j * m)
    hsum hlim hdom
  rw [(hb.mul_right m).tsum_eq] at ht
  exact ht.congr' (Eventually.of_forall fun X => (A.ordinary_eq_tsum b w X).symm)

end PrimeIndex
end HilbertXII.Dirichlet
end
