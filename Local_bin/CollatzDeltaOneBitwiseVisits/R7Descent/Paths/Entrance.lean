-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Limit

/-! The first visit to a varying level and the entire path leading to it. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology
open scoped Classical
variable {x B t : ℕ} {R ε : ℝ} {f : ℕ → ℝ}

def Via (f : ℕ → ℝ) (ε : ℝ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ t : ℕ, 0 < collatz^[t] x ∧ (collatz^[t] x : ℝ) < f x ∧
    |speed * t - Real.log x| ≤ ε * Real.log x ∧ Follows x t (ε * Real.log x)

def Entry (f : ℕ → ℝ) (ε : ℝ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ t : ℕ, 0 < collatz^[t] x ∧ (collatz^[t] x : ℝ) < f x ∧
    (∀ i < t, f x ≤ collatz^[i] x) ∧
    |speed * t - (Real.log x - Real.log (f x))| ≤ ε * Real.log x + 1 ∧
    Follows x t (ε * Real.log x)

theorem Follows.weaken {u : ℕ} {S : ℝ} (h : Follows x t R) (hu : u ≤ t) (he : R ≤ S) :
    Follows x u S :=
  fun i hi => ⟨(h i (hi.trans hu)).1, (h i (hi.trans hu)).2.trans he⟩

theorem Lands.via (h : Lands x B R) (hx : 0 < x) (hb : (B : ℝ) ≤ f x)
    (he : R ≤ ε * Real.log x) : Via f ε x := by
  obtain ⟨t, hl, ht, hp⟩ := h
  exact ⟨hx, t, (hp t le_rfl).1, (Nat.cast_lt.mpr hl).trans_le hb, ht.trans he,
    hp.weaken le_rfl he⟩

theorem Via.entry (h : Via f ε x) (hf : f x ≤ x) : Entry f ε x := by
  obtain ⟨hx, t, _, hv, _, hp⟩ := h
  have ne : ∃ s : ℕ, (collatz^[s] x : ℝ) < f x := ⟨t, hv⟩
  let s := Nat.find ne
  have hs : s ≤ t := Nat.find_min' ne hv
  have hl : (collatz^[s] x : ℝ) < f x := Nat.find_spec ne
  have hmin : ∀ i < s, f x ≤ collatz^[i] x :=
    fun _ hi => le_of_not_gt (Nat.find_min ne hi)
  obtain ⟨hpos, he⟩ := hp s hs
  refine ⟨hx, s, hpos, hl, hmin, ?_, hp.weaken hs le_rfl⟩
  have hh : f x ≤ 2 * (collatz^[s] x : ℝ) := by
    have h0 : s ≠ 0 := fun hz => by rw [hz, Function.iterate_zero_apply] at hl; linarith
    have hy := hmin (s - 1) (by omega)
    refine hy.trans ?_
    have hi : ∀ y : ℕ, y ≤ 2 * collatz y := by intro y; unfold collatz; split <;> omega
    have hu := hi (collatz^[s - 1] x)
    have eq : collatz^[s] x = collatz (collatz^[s - 1] x) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega), Function.iterate_succ_apply']
    rw [eq]
    exact_mod_cast hu
  have hy : (0 : ℝ) < collatz^[s] x := by positivity
  have ho := Real.log_le_log hy hl.le
  have hh' := Real.log_le_log (hy.trans hl) hh
  rw [Real.log_mul (by norm_num) hy.ne'] at hh'
  rw [abs_le] at he ⊢
  constructor <;> linarith only [ho, hh', he, Real.log_two_lt_d9]

theorem via_density (hf : Tendsto f atTop atTop) (he : 0 < ε) :
    Tendsto (proportion (Via f ε)) atTop (𝓝 1) := by
  apply by_landing
  filter_upwards [radius_small he] with j hj
  filter_upwards [hj, hf.eventually (eventually_ge_atTop ((2 ^ (312 * j) : ℕ) : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with x hx h1 h2
  exact fun h => h.via h2 h1 hx

theorem entry_density (hf : Tendsto f atTop atTop)
    (hu : ∀ᶠ x in atTop, f x ≤ x) (he : 0 < ε) :
    Tendsto (proportion (Entry f ε)) atTop (𝓝 1) := by
  apply by_landing
  filter_upwards [radius_small he] with j hj
  filter_upwards [hj, hf.eventually (eventually_ge_atTop ((2 ^ (312 * j) : ℕ) : ℝ)),
    eventually_gt_atTop (0 : ℕ), hu] with x hx h1 h2 h3
  exact fun h => (h.via h2 h1 hx).entry h3

end CollatzLocal.Power
end
