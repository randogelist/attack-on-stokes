import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.CountTail
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.OffsetTail

/-!
The three reasons for removal cost respectively one, four and one
units of exp(-9a/2). No independence of a count and a real offset
is required. The count test is applied to the two blocks together.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

def earlyPairs (r : ℕ) := ⌈320 * Reserve.a (Real.log r)⌉₊

def smallCount {n j : ℕ} (q : ℕ) (u : Word n) (v : Word (2*j)) :=
  5*(wt u + wt v) ≤ 4*q

theorem early_size {r t : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) :
    (earlyPairs r:ℝ) ≤ 320 * Reserve.a (Real.log r) + 1 ∧
    earlyPairs r < middle r t ∧
    1000000 * Reserve.a (Real.log r) ≤ (remaining r t:ℝ) := by
  obtain ⟨_,ha,_,_,hm⟩ := scale_info hr hlt htr
  let a := Reserve.a (Real.log r)
  have hlo : 320 * a ≤ (earlyPairs r:ℝ) := Nat.le_ceil _
  have hhi : (earlyPairs r:ℝ) ≤ 320*a + 1 :=
    (Nat.ceil_lt_add_one (by change 0 ≤ 320 * Reserve.a (Real.log r); linarith)).le
  have hh := hm (earlyPairs r) hhi
  have hq : (middle r t:ℝ) ≤ remaining r t := by
    exact_mod_cast (show middle r t ≤ remaining r t by unfold middle; omega)
  refine ⟨hhi,?_,?_⟩
  · have hl : (earlyPairs r:ℝ) < middle r t := by
      nlinarith only [hh,sq_nonneg (earlyPairs r:ℝ), (Nat.cast_nonneg (earlyPairs r) : (0:ℝ) ≤ _)]
    exact_mod_cast hl
  · have hs : (320*a)^2 ≤ ((earlyPairs r:ℝ)+1)^2 :=
      pow_le_pow_left₀ (by dsimp [a]; linarith) (by linarith only [hlo]) 2
    change 1 ≤ a at ha
    change 1000000*a ≤ _
    nlinarith only [hs,hq,hh,ha,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a by linarith)]

private theorem discard_union {n j : ℕ} (q : ℕ) (a : ℝ)
    (u : Word n) (v : Word (2*j)) :
    lostMass a (smallCount q) u v ≤
      (if 4*q < 5*(wt u + wt v) then (1:ℝ)/2^(n+2*j) else 0) +
      (if Real.exp (9*a/2) < zed v then (1:ℝ)/2^(n+2*j) else 0) +
      (if 1 + zed v < (jointCode u v:ℝ)/2^(n+2*j) then (1:ℝ)/2^(n+2*j) else 0) := by
  have h0 : (0:ℝ) ≤ 1/2^(n+2*j) := by positivity
  unfold lostMass keptMass smallCount zed
  simp only [← not_le]
  split_ifs <;> first | linarith only [h0] | tauto

theorem discarded_fair {r t n : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r)
    (hn : n+2*earlyPairs r = 2*middle r t ∨ n+2*earlyPairs r+1 = 2*middle r t) :
    (∑ u : Word n, ∑ v : Word (2*earlyPairs r),
      lostMass (Reserve.a (Real.log r)) (smallCount (remaining r t)) u v) ≤
      6 * Real.exp (-9*Reserve.a (Real.log r)/2) := by
  have ha := (scale_info hr hlt htr).2.1
  have hq := (early_size hr hlt htr).2.2
  have hl : 100*(n+2*earlyPairs r) ≤ 159*remaining r t := by
    unfold middle at hn
    omega
  have h₁ := count_tail hl hq
  have h₂ := early_tail n (earlyPairs r) (Reserve.a (Real.log r))
  have h₃ := (increment_tail n (earlyPairs r)).trans (increment_budget ha (Nat.le_ceil _))
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    discard_union (remaining r t) (Reserve.a (Real.log r)) u v).trans ?_
  simp only [sum_add_distrib]
  linarith only [h₁,h₂,h₃]

#print axioms discarded_fair
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
