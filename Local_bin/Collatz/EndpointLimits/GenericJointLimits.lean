import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology

namespace EndpointLimitTools

/-- Joint lower limit: the product order requires both natural parameters
 to exceed every fixed cutoff. -/
def jointLiminf (f : ℕ → ℕ → ℝ) : ℝ :=
  Filter.liminf (fun p : ℕ × ℕ => f p.1 p.2) atTop

/-- Arbitrarily small values with both indices arbitrarily large. -/
def CofinalSmall (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X k : ℕ, N ≤ X ∧ N ≤ k ∧ f X k < ε

/-- The concrete admissible subsequence used by the project condition. -/
def NullSubsequence (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ X k : ℕ → ℕ,
    (∀ j, 2 ≤ X j) ∧ (∀ j, 1 ≤ k j) ∧
    Tendsto X atTop atTop ∧ Tendsto k atTop atTop ∧
    Tendsto (fun j => f (X j) (k j)) atTop (𝓝 0)

theorem cofinalSmall_iff_frequently (f : ℕ → ℕ → ℝ) :
    CofinalSmall f ↔ ∀ ε : ℝ, 0 < ε →
      ∃ᶠ p : ℕ × ℕ in atTop, f p.1 p.2 < ε := by
  constructor
  · intro h ε hε
    apply frequently_atTop.mpr
    intro p
    obtain ⟨X, k, hX, hk, hf⟩ := h ε hε (max p.1 p.2)
    exact ⟨(X, k), ⟨(le_max_left _ _).trans hX,
      (le_max_right _ _).trans hk⟩, hf⟩
  · intro h ε hε N
    obtain ⟨p, hp, hf⟩ := frequently_atTop.mp (h ε hε) (N, N)
    exact ⟨p.1, p.2, hp.1, hp.2, hf⟩

theorem cofinalSmall_iff_nullSubsequence (f : ℕ → ℕ → ℝ)
    (hf : ∀ X k, 0 ≤ f X k) : CofinalSmall f ↔ NullSubsequence f := by
  constructor
  · intro h
    have hw : ∀ j : ℕ, ∃ X k : ℕ,
        j + 2 ≤ X ∧ j + 2 ≤ k ∧ f X k < 1 / ((j : ℝ) + 1) := by
      intro j
      exact h _ (by positivity) (j + 2)
    choose X k hX hk he using hw
    have hXt : Tendsto X atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop b] with j hj
      exact hj.trans ((Nat.le_add_right _ _).trans (hX j))
    have hkt : Tendsto k atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop b] with j hj
      exact hj.trans ((Nat.le_add_right _ _).trans (hk j))
    refine ⟨X, k, (fun j => by have := hX j; omega),
      (fun j => by have := hk j; omega), hXt, hkt, ?_⟩
    exact squeeze_zero (fun j => hf _ _) (fun j => (he j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨X, k, _, _, hX, hk, he⟩ ε hε N
    have hs := (tendsto_order.mp he).2 ε hε
    obtain ⟨j, hjX, hjk, hjε⟩ :=
      ((hX.eventually (eventually_ge_atTop N)).and
        ((hk.eventually (eventually_ge_atTop N)).and hs)).exists
    exact ⟨X j, k j, hjX, hjk, hjε⟩

/-- An upper bound is essential here: real liminf is conditionally complete,
so its zero value without coboundedness would not characterize small values. -/
theorem jointLiminf_eq_zero_iff (f : ℕ → ℕ → ℝ)
    (hf : ∀ X k, 0 ≤ f X k)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun p : ℕ × ℕ => f p.1 p.2)) :
    jointLiminf f = 0 ↔ CofinalSmall f := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun p : ℕ × ℕ => f p.1 p.2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun p => hf _ _))
  have hco := hb.isCoboundedUnder_ge
  rw [cofinalSmall_iff_frequently]
  constructor
  · intro h ε hε
    exact frequently_lt_of_liminf_lt hco (by change jointLiminf f < ε; rw [h]; exact hε)
  · intro h
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      simpa only [zero_add, jointLiminf] using
        liminf_le_of_frequently_le ((h ε hε).mono (fun p hp => hp.le)) hlo
    · exact le_liminf_of_le hco (Eventually.of_forall (fun p => hf _ _))

theorem jointLiminf_eq_zero_iff_nullSubsequence (f : ℕ → ℕ → ℝ)
    (hf : ∀ X k, 0 ≤ f X k)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun p : ℕ × ℕ => f p.1 p.2)) :
    jointLiminf f = 0 ↔ NullSubsequence f :=
  (jointLiminf_eq_zero_iff f hf hb).trans (cofinalSmall_iff_nullSubsequence f hf)

/-- Any uniform C/k comparison on a cofinal region has a full joint zero limit. -/
theorem joint_tendsto_zero_of_inv_bound (f : ℕ → ℕ → ℝ)
    (hf : ∀ X k, 0 ≤ f X k)
    (hb : ∃ C : ℝ, ∃ K : ℕ, ∀ X k : ℕ,
      0 < X → K ≤ k → f X k ≤ C / (k : ℝ)) :
    Tendsto (fun p : ℕ × ℕ => f p.1 p.2) atTop (𝓝 0) := by
  obtain ⟨C, K, hb⟩ := hb
  have hk : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact eventually_atTop.mpr ⟨(0, n), fun p hp => hp.2⟩
  have hdiv : Tendsto (fun p : ℕ × ℕ => C / (p.2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hk).const_div_atTop C
  apply squeeze_zero' (Eventually.of_forall (fun p => hf _ _)) _ hdiv
  exact eventually_atTop.mpr ⟨(1, K), fun p hp => hb _ _ (lt_of_lt_of_le Nat.zero_lt_one hp.1) hp.2⟩

end EndpointLimitTools
