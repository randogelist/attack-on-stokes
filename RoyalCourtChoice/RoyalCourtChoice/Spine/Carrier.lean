import RoyalCourtChoice.Spine.Weights
import RoyalCourtChoice.Spine.Core

/-!
For the real carrier it suffices to separate the two first-digit intervals.
The offset is ζ(3) plus the sum of all weights. The optional digits add
a second copy of selected weights.
-/
noncomputable section
namespace RoyalCourtChoice
set_option autoImplicit false

theorem weight_bound (n : ℕ) : weight n ≤ (1 / 10 : ℝ) ^ n * weight 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      weight (n + 1) ≤ (1 / 10 : ℝ) * weight n := weight_step n
      _ ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ n * weight 0) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem weight_summable : Summable weight := by
  have hg : Summable (fun n : ℕ => (1 / 10 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (fun n => (weight_pos n).le) weight_bound
    (hg.mul_right (weight 0))

def total : ℝ := ∑' n : ℕ, weight n
def tail : ℝ := ∑' n : ℕ, weight (n + 1)
def lo : ℝ := oddZeta 0 + total
def hi : ℝ := lo + total

theorem total_split : total = weight 0 + tail :=
  weight_summable.tsum_eq_zero_add

theorem tail_small : tail ≤ (1 / 10 : ℝ) * total := by
  have ht := (summable_nat_add_iff (f := weight) 1).mpr weight_summable
  unfold tail total
  exact (Summable.tsum_le_tsum weight_step ht
    (weight_summable.mul_left (1 / 10 : ℝ))).trans_eq
      (weight_summable.tsum_mul_left (1 / 10 : ℝ))

theorem total_pos : 0 < total :=
  weight_summable.tsum_pos (fun n => (weight_pos n).le) 0 (weight_pos 0)

theorem tail_nonneg : 0 ≤ tail :=
  tsum_nonneg (fun n => (weight_pos (n + 1)).le)

theorem gap : 3 * tail < hi - lo := by
  unfold hi
  linarith only [tail_small, total_pos]

def extra (x : ℕ → Bool) (n : ℕ) : ℝ :=
  if x n = true then weight n else 0

def value (x : ℕ → Bool) : ℝ := lo + ∑' n : ℕ, extra x n
def K : Set ℝ := Set.range value
abbrev Point := ↥K

theorem extra_bounds (x : ℕ → Bool) (n : ℕ) :
    0 ≤ extra x n ∧ extra x n ≤ weight n := by
  unfold extra
  split
  · exact ⟨(weight_pos n).le, le_rfl⟩
  · exact ⟨le_rfl, (weight_pos n).le⟩

theorem extra_summable (x : ℕ → Bool) : Summable (extra x) :=
  Summable.of_nonneg_of_le (fun n => (extra_bounds x n).1)
    (fun n => (extra_bounds x n).2) weight_summable

theorem lo_mem : lo ∈ K := by
  refine ⟨fun _ => false, ?_⟩
  simp [value, extra]

theorem hi_mem : hi ∈ K := by
  refine ⟨fun _ => true, ?_⟩
  simp [value, extra, hi, total]

def lower : Point := ⟨lo, lo_mem⟩
def upper : Point := ⟨hi, hi_mem⟩

theorem bounds {r : ℝ} (hr : r ∈ K) : lo ≤ r ∧ r ≤ hi := by
  obtain ⟨x, rfl⟩ := hr
  have hx : 0 ≤ ∑' n : ℕ, extra x n := tsum_nonneg (fun n => (extra_bounds x n).1)
  have hy : (∑' n : ℕ, extra x n) ≤ total :=
    Summable.tsum_le_tsum (fun n => (extra_bounds x n).2) (extra_summable x) weight_summable
  exact ⟨le_add_of_nonneg_right hx, add_le_add le_rfl hy⟩

theorem lo_min : IsLeast K lo := ⟨lo_mem, fun _ h => (bounds h).1⟩
theorem hi_max : IsGreatest K hi := ⟨hi_mem, fun _ h => (bounds h).2⟩

theorem split_K (p : Point) : p.val ≤ lo + tail ∨ hi - tail ≤ p.val := by
  obtain ⟨r, hr⟩ := p
  obtain ⟨x, rfl⟩ := hr
  have hx : 0 ≤ ∑' n : ℕ, extra x (n + 1) :=
    tsum_nonneg (fun n => (extra_bounds x (n + 1)).1)
  have hy : (∑' n : ℕ, extra x (n + 1)) ≤ tail :=
    Summable.tsum_le_tsum (fun n => (extra_bounds x (n + 1)).2)
      ((summable_nat_add_iff (f := extra x) 1).mpr (extra_summable x))
      ((summable_nat_add_iff (f := weight) 1).mpr weight_summable)
  change value x ≤ lo + tail ∨ hi - tail ≤ value x
  unfold value hi
  rw [(extra_summable x).tsum_eq_zero_add]
  cases h : x 0 with
  | false =>
    left
    have hz : extra x 0 = 0 := by simp [extra, h]
    linarith only [hz, hy]
  | true =>
    right
    have hz : extra x 0 = weight 0 := by simp [extra, h]
    linarith only [hz, hx, total_split]

def midpoint : ℝ := (lo + hi) / 2
def bit (x : Point) : Bool := if x.val < midpoint then false else true

theorem side (x : Point) :
    (bit x = false ∧ x.val ≤ lo + tail ∧ x.val < midpoint) ∨
    (bit x = true ∧ hi - tail ≤ x.val ∧ midpoint < x.val) := by
  rcases split_K x with h | h
  · have hs : x.val < midpoint := by
      unfold midpoint
      linarith only [h, gap, tail_nonneg]
    exact Or.inl ⟨if_pos hs, h, hs⟩
  · have hs : midpoint < x.val := by
      unfold midpoint
      linarith only [h, gap, tail_nonneg]
    exact Or.inr ⟨if_neg (not_lt.mpr hs.le), h, hs⟩

theorem continuous_bit : Continuous bit := by
  apply continuous_discrete_rng.mpr
  intro b
  cases b with
  | false =>
    have he : bit ⁻¹' ({false} : Set Bool) = {x : Point | x.val < midpoint} := by
      apply Set.ext
      intro x
      change bit x = false ↔ x.val < midpoint
      by_cases h : x.val < midpoint <;> simp [bit, h]
    rw [he]
    exact isOpen_lt continuous_subtype_val continuous_const
  | true =>
    have he : bit ⁻¹' ({true} : Set Bool) = {x : Point | midpoint < x.val} := by
      apply Set.ext
      intro x
      change bit x = true ↔ midpoint < x.val
      rcases side x with ⟨h, _, hlt⟩ | ⟨h, _, hgt⟩
      · simp [h, not_lt.mpr hlt.le]
      · simp [h, hgt]
    rw [he]
    exact isOpen_lt continuous_const continuous_subtype_val

/-- Literal membership of the triple sum in lo + hi + K. -/
def Test (x y z : Point) : Prop :=
  ∃ t : Point, x.val + y.val + z.val = lo + hi + t.val

theorem bit_separates {x y z : Point} (h : Test x y z) :
    ¬ (bit x = bit y ∧ bit y = bit z) := by
  obtain ⟨t, ht⟩ := h
  intro he
  have hh (p : Point) (hp : bit p = bit z) :
      (bit z = false → p.val ≤ lo + tail) ∧ (bit z = true → hi - tail ≤ p.val) := by
    rcases side p with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩
    · rw [← hp, h₁]
      simp [h₂]
    · rw [← hp, h₁]
      simp [h₂]
  have hx := hh x (he.1.trans he.2)
  have hy := hh y he.2
  have hz := hh z rfl
  cases hb : bit z with
  | false => linarith only [ht, (bounds t.property).1, gap, hx.1 hb, hy.1 hb, hz.1 hb]
  | true => linarith only [ht, (bounds t.property).2, gap, hx.2 hb, hy.2 hb, hz.2 hb]

end RoyalCourtChoice
end
