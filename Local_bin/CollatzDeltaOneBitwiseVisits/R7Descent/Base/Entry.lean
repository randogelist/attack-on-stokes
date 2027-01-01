-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.Words
public import R7Descent.Base.Time
public import R7Descent.Base.PassagePath
public import R7Descent.Base.HeightTight

/-!
# First entries at a prescribed odd integer

A visit first enters the odd interval [1, B] at b. The path reaches b
within the two logarithmic budgets measured from the threshold B for
odd steps and from the actual target b for ordinary steps.
-/

@[expose] public section

namespace CollatzLocal.Gate

open Finset Five Passage CollatzPosDens.Level.FixedTime

/-- The threshold concerns the odd states. -/
def Enters (B b n : ℕ) : Prop :=
  (∃ i : ℕ, collatzAccel^[i] n = b ∧ (∀ j < i, B < collatzAccel^[j] n) ∧
     (i : ℝ) ≤ 3.47606 * Real.log ((n : ℝ) / B)) ∧
  ReachWithin collatz b n ⌊(10.42818 : ℝ) * Real.log ((n : ℝ) / b)⌋₊

variable {N b B t k : ℕ}

theorem enters_of_word {v : BWord} {S : ℝ} (hb : Odd b) (hbB : b ≤ B)
    (ht : Odd t) (ht0 : 1024 ≤ t) (hBt : 4 * B ≤ t)
    (hτ : 3740000000 ≤ Real.logb 2 ((t : ℝ) / B))
    (he : collatzAccel^[5791674] t = b)
    (hg : ∀ i < 5791674, B < collatzAccel^[i] t)
    (ho : collatz^[k] t = b)
    (hk : (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (5791674 : ℝ))
    (hN : 0 < N) (hv : ClockWord N t v) (hY : 0.21 * S + 1 ≤ Yv v)
    (hr : UniformRanges S ((ones v : ℝ) - v.length / 2)) :
    N < 3 * clockSrc t v ∧ clockSrc t v < N ∧ Odd (clockSrc t v) ∧
      Enters B b (clockSrc t v) := by
  have hx := clockSrc_eq ht.pos hv.valid
  have hB := hb.pos.trans_le hbB
  obtain ⟨hn, hx', hhigh, _⟩ := path_high ht ht0 hB hBt hv.last hv.valid hv.offset
  have hθ : (0 : ℝ) ≤ boff v := by exact_mod_cast boff_nonneg v
  have hw : (0 : ℝ) < bwt v := by exact_mod_cast bwt_pos v
  have ha := affine_identity v (t : ℚ)
  rw [hx] at ha
  have h := congrArg (fun x : ℚ => (x : ℝ)) ha
  push_cast at h
  obtain ⟨hl, hu⟩ := hv.weights hN ht.pos
  obtain ⟨h1, h2⟩ := clock_source_band (le_trans (by decide) ht0) hw hθ hv.offset h hl hu
  obtain ⟨hs, ha', hc⟩ := times hb.pos hbB ht ht0 hτ he ho hk hx hn hv.last hv.offset hY hr
  refine ⟨h1, h2, hn, ⟨ones v + 5791674, ?_, ?_, hs⟩, _, Nat.le_floor hc, ha'⟩
  · rw [add_comm, Function.iterate_add_apply, hx', he]
  · intro j hj
    rcases lt_or_ge j (ones v) with hlt | hge
    · exact hhigh j hlt
    rw [← Nat.sub_add_cancel hge, Function.iterate_add_apply, hx']
    exact hg _ (by omega)

/-- Convert inverse weight to a cardinality without rounding:
each target will later be summed before taking the floor. -/
theorem count_scale {m N B t c : ℕ} (ht : 0 < t) (h : t ≤ 2 ^ m * B)
    (hcard : (N : ℝ) / (2 ^ 14 * t) ≤ c) :
    (N : ℝ) ≤ 2 ^ (m + 14) * B * (c : ℝ) := by
  have hden : 0 < (2 : ℝ) ^ 14 * t := by positivity
  have h' := (div_le_iff₀ hden).mp hcard
  have hreal : (t : ℝ) ≤ 2 ^ m * B := by exact_mod_cast h
  calc
    _ ≤ c * ((2 : ℝ)^14 * t) := h'
    _ ≤ c * ((2 : ℝ)^14 * (2 ^ m * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal (by positivity))
        (Nat.cast_nonneg c)
    _ = _ := by rw [pow_add]; ring

theorem large_of_seed {m d : ℕ} (h : t ≤ 2 ^ m * B)
    (hN : 2 ^ (d + m) * B ≤ N) : 2 ^ d * t ≤ N := by
  rw [pow_add, Nat.mul_assoc] at hN
  exact (Nat.mul_le_mul_left _ h).trans hN

private theorem fit {m d a : ℕ} (h : t ≤ 2 ^ m * B)
    (hN : 2 ^ a * B ≤ N) (hda : d + m = a) : 2 ^ d * t ≤ N := by
  subst a
  exact large_of_seed h hN

private theorem positive {m : ℕ} (ht : 0 < t) (h : 2 ^ m * t ≤ N) :
    0 < N := lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos m) ht) h

/-- A uniform lower bound for first entrance. The set depends on b.
For distinct b at a fixed B the sets are disjoint. -/
theorem first_entry (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B)
    (hN : 2 ^ (4269617743 : ℕ) * B ≤ N) :
    ∃ A : Finset ℕ,
      (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ Enters B b n) ∧
      (N : ℝ) ≤ 2 ^ (3746232315 : ℕ) * B * (A.card : ℝ) := by
  obtain ⟨t, k, ht, ht0, hBt, hmax, hτ, hm, ha, he, hg, ho, hk⟩ := tight_seed hb hu hbB
  have hratio := fit (d := 523385442) hmax hN (by decide)
  have hN' : 0 < N := positive ht.pos hratio
  obtain ⟨S, V, hsum, hv⟩ := words ht.pos hm ha hratio
  refine ⟨V.image (clockSrc t), ?_, ?_⟩
  · intro n hn
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    obtain ⟨h, hY, hr⟩ := hv w hw
    exact enters_of_word hb hbB ht ht0 hBt hτ he hg ho hk hN' h hY hr
  have hi : Set.InjOn (clockSrc t) (V : Set BWord) := by
    have hguard : ∀ i < 5791674, b < collatzAccel^[i] t := fun i hi => hbB.trans_lt (hg i hi)
    apply path_injective ht ht0 hb.pos ((Nat.mul_le_mul_left 4 hbB).trans hBt) ⟨5791674, he, hguard⟩
    intro w hw
    have h := (hv w hw).1
    exact ⟨h.last, h.valid, h.offset⟩
  have hc := clock_source_count ht.pos hi hsum (fun w hw => ((hv w hw).1.weights hN' ht.pos).2)
  have hh := count_scale ht.pos hmax hc
  rw [show (3746232301 : ℕ) + 14 = 3746232315 by decide] at hh
  exact hh

end CollatzLocal.Gate
end
