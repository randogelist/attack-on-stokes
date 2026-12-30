import CollatzDeltaOne.Unconditional.Spine.Steps
import CollatzDeltaOne.Spine.Statement

/-!
The finite ternary prefix uses no rank, schedule count or limit theorem.
For every horizon in a bounded interval, construct a representative
of each low ternary residue with an exact number of odd departures.
-/
namespace CollatzDeltaOne.Unconditional
open Finset
open CollatzAP (pivot pivot_center orbit orbit_add)
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Starting the pivot at b allows the odd exponent case to avoid
a negative exponent when the chosen pivot index is zero. -/
private theorem pivot_lift (k b x : ℕ) (hx : x % 3 = 1) :
    ∃ j < 3^k, x ≡ 4^j * (3*b+1) [MOD 3 * 3^k] := by
  obtain ⟨j,hj,hp⟩ := CollatzDensity.bounded_pivot_residue k (x/3) b
  have hm : x/3 ≡ pivot j b [MOD 3^k] := hp.symm
  have hs : 3*(x/3) ≡ 3*pivot j b [MOD 3 * 3^k] := hm.mul_left' 3
  have he : 3*(x/3) + 1 = x := by
    rw [Nat.add_comm]
    simpa only [hx] using Nat.mod_add_div x 3
  have hr := hs.add_right 1
  rw [he, pivot_center] at hr
  exact ⟨j,hj,hr⟩

/-- Every ternary unit is represented in the first 2·3^k powers
of two modulo 3^(k+1). Only bounded_pivot_residue is needed. -/
theorem prefix_power (k x : ℕ) (hx : x % 3 ≠ 0) :
    ∃ r < 2 * 3^k, x ≡ 2^r [MOD 3 * 3^k] := by
  by_cases h : x % 3 = 1
  · obtain ⟨j,hj,hm⟩ := pivot_lift k 0 x h
    refine ⟨2*j, Nat.mul_lt_mul_of_pos_left hj (by decide : 0 < 2), ?_⟩
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
    simpa only [mul_zero, zero_add, mul_one] using hm
  · have hd : (2*x) % 3 = 1 := by
      rw [Nat.mul_mod, other_unit hx h]
    obtain ⟨j,hj,hm⟩ := pivot_lift k 1 (2*x) hd
    have hr : 2*j+1 < 2 * 3^k := by
      have hh := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hh
      exact hh
    refine ⟨2*j+1, hr, ?_⟩
    have hc : Nat.Coprime (3 * 3^k) 2 := by
      rw [← pow_succ' (3:ℕ) k]
      exact (show Nat.Coprime 3 2 by decide).pow_left _
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    have he : 2 * 2^(2*j+1) = (4:ℕ)^j * (3*1+1) := by
      rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by decide, mul_left_comm 2 (4^j) 2,
        show (2:ℕ)*2 = 3*1+1 by decide]
    rw [he]
    exact hm

private theorem unit_after_doubling (t y : ℕ) (hy : y % 3 ≠ 0) :
    (2^t * y) % 3 ≠ 0 := by
  have hc : Nat.Coprime 3 (2^t) := (show Nat.Coprime 3 2 by decide).pow_right _
  intro hz
  have hm : 2^t * y ≡ 2^t * 0 [MOD 3] := by
    rw [mul_zero]
    exact hz
  exact hy (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm)

private theorem one_slot_congruence {k t y : ℕ} (ht : 2 * 3^k ≤ t)
    (hy : y % 3 ≠ 0) (i : Fin (3^k)) :
    ∃ r < t, 2^t*y ≡ 2^r + 3*i.val [MOD 3*3^k] := by
  let x := 2^t*y + 3*(3^k - i.val)
  have hx : x % 3 ≠ 0 := by
    unfold x
    rw [Nat.add_mul_mod_self_left]
    exact unit_after_doubling t y hy
  obtain ⟨r,hr,hm⟩ := prefix_power k x hx
  have he : x + 3*i.val = 2^t*y + 3*3^k := by
    unfold x
    rw [add_assoc, ← mul_add, Nat.sub_add_cancel i.isLt.le]
  have hs := hm.add_right (3*i.val)
  rw [he] at hs
  change (2^t*y + 3*3^k) % (3*3^k) = (2^r + 3*i.val) % (3*3^k) at hs
  rw [Nat.add_mod_right] at hs
  exact ⟨r,hr.trans_le ht,hs⟩

/-- Compatibility with the general list of inverse slots. -/
theorem one_slot_hit {k t y : ℕ} (ht : 2 * 3^k ≤ t)
    (hy : y % 3 ≠ 0) (i : Fin (3^k)) : Hits t (3^k) y i := by
  obtain ⟨r,hr,hm⟩ := one_slot_congruence ht hy i
  refine ⟨[r], ⟨hr, trivial⟩, ?_⟩
  simpa only [translation, mul_zero, add_zero, List.length_cons, List.length_nil,
    zero_add, pow_one] using hm

/-- The one-slot construction keeps the odd count exactly. -/
theorem single_slot {k t y : ℕ} (ht : 2 * 3^k ≤ t)
    (hy : y % 3 ≠ 0) (i : Fin (3^k)) :
    ∃ n, orbit t n = y ∧ n % (3^k) = i.val ∧ Inverse.odds t n = 1 := by
  obtain ⟨r,hr,hm⟩ := one_slot_congruence ht hy i
  obtain ⟨a,b,hb⟩ := scale_balance hm
  obtain ⟨z,_,hz,ho,hn⟩ := odd_window hr (unit_positive hy)
    (mod_three_of_balance hb)
  rw [hz] at hb
  exact ⟨2^r*z, ho, mod_of_balance i (cancel_three_of_balance hb), hn⟩

theorem exact_prefix {s m k : ℕ} (hs : 4*m + 2 * 3^k ≤ s) (i : Fin (3^k)) :
    ∃ n ∈ Inverse.layer s, n % (3^k) = i.val ∧ Inverse.odds s n = m + 1 := by
  let t := s - 4*m
  have ht : 2 * 3^k ≤ t := Nat.le_sub_of_add_le' hs
  have he : 4*m + t = s := Nat.add_sub_of_le ((Nat.le_add_right _ _).trans hs)
  obtain ⟨y,hy,hc,hu⟩ := unit_prefix m
  obtain ⟨n,hn,hi,ho⟩ := single_slot ht hu i
  refine ⟨n,?_,hi,?_⟩
  · rw [Inverse.mem_layer_iff, ← he, orbit_add, hn, hy]
  · rw [← he, Inverse.odds_cut, hn, hc, ho]

/-- Each extra horizon step costs a factor of two. One additional
odd departure per step more than compensates for that denominator. -/
private theorem extended_factor (q l u n : ℕ)
    (h : (2*l)^q * 2^u ≤ (3:ℕ)^(Inverse.odds (2*(q*l)+u) n)) :
    (2 * (l:ℝ))^q / 4^(q*l) ≤ Inverse.factor (2*(q*l)+u) n := by
  have hn : (2*l)^q * 2^(2*(q*l)+u) ≤
      (3:ℕ)^(Inverse.odds (2*(q*l)+u) n) * 4^(q*l) := by
    rw [pow_add (2:ℕ) (2*(q*l)) u, pow_mul (2:ℕ) 2 (q*l),
      show (2:ℕ)^2 = 4 by decide, Nat.mul_comm (4^(q*l)) (2^u), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  rw [Inverse.factor, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hn

private theorem extended_power (q a u : ℕ) :
    (2 * widthAt a)^q * 2^u ≤ (3:ℕ)^(budget q a + u + 1) := by
  calc
    _ ≤ 3^(budget q a) * 3^u :=
      Nat.mul_le_mul (budget_power q a _ le_rfl) (Nat.pow_le_pow_left (by decide) u)
    _ = 3^(budget q a + u) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

private theorem reallocate {b d u s : ℕ} (h : 4*b + d + 3*u ≤ s) :
    4*(b+u) + d ≤ s+u := by
  rw [Nat.mul_add, Nat.add_right_comm (4*b) (4*u) d,
    show 4*u = 3*u + u from Nat.succ_mul 3 u, ← Nat.add_assoc]
  exact Nat.add_le_add_right h u

theorem weighted_prefix_at (q a k u : ℕ)
    (hs : 4 * budget q a + 2 * widthAt k + 3*u ≤ 2 * (q * widthAt a))
    (i : Fin (widthAt k)) :
    ∃ n ∈ Inverse.layer (2 * (q * widthAt a) + u),
      n % widthAt k = i.val ∧
      Inverse.odds (2 * (q * widthAt a) + u) n = budget q a + u + 1 ∧
      (2 * (widthAt a : ℝ))^q / 4^(q * widthAt a) ≤
        Inverse.factor (2 * (q * widthAt a) + u) n := by
  have ht := reallocate hs
  obtain ⟨n,hn,hi,ho⟩ := exact_prefix (k := k) (m := budget q a + u) ht i
  refine ⟨n,hn,hi,ho,extended_factor q (widthAt a) u n ?_⟩
  rw [ho]
  exact extended_power q a u

def prefixDigits : ℕ := 2^34 + 25

-- Separate the variable ternary power before the fixed substitution.
private theorem scale_slots (a j : ℕ) :
    2 * widthAt (a+j) = (2 * 3^j) * widthAt a := by
  unfold widthAt
  rw [Nat.add_comm a j, pow_add, ← Nat.mul_assoc]

-- Identify the width separately, outside products. Comparing the two
-- whole products by conversion would try to evaluate the ternary power.
private theorem width_spec (a : ℕ) : widthAt a = 3^a := rfl

private theorem fixed_width : widthAt (2^34) = L :=
  width_spec (2^34)

private theorem slots_at_width (a k l : ℕ) (hk : k = a + 25) (hl : widthAt a = l) :
    2 * widthAt k = 1694577218886 * l := by
  rw [hk, scale_slots, hl, show (2:ℕ) * 3^25 = 1694577218886 by decide]

-- These are closed natural calculations. The largest power evaluated
-- in these identities is 2^40. In particular L stays symbolic.
private theorem setup_cost : 4 * budget Q (2^34) = 75557863730312369930240 := rfl
private theorem slot_cost : 2 * widthAt prefixDigits = 1694577218886 * L :=
  slots_at_width (2^34) prefixDigits L rfl fixed_width

private theorem width_lower : 847288609443 ≤ L :=
  Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by decide : 25 ≤ (2:ℕ)^34)

-- Available coefficient = setup allowance + slot coefficient + extension.
private theorem coefficient_sum :
    92129176250 + 1694577218886 + 3 * 137438953472 = (2199023255552:ℕ) := rfl

private theorem small_comparison :
    75557863730312369930240 ≤ (92129176250:ℕ) * 847288609443 := by decide

private theorem reduced_window (l u : ℕ) (hl : 847288609443 ≤ l)
    (hu : u ≤ 137438953472 * l) :
    75557863730312369930240 + 1694577218886 * l + 3*u ≤ 2199023255552 * l := by
  have hb := small_comparison.trans (Nat.mul_le_mul_left 92129176250 hl)
  calc
    _ ≤ 92129176250 * l + 1694577218886 * l + 3 * (137438953472 * l) :=
      Nat.add_le_add (Nat.add_le_add hb le_rfl) (Nat.mul_le_mul_left 3 hu)
    _ = 2199023255552 * l := by
      rw [← Nat.mul_assoc 3 137438953472 l, ← Nat.add_mul, ← Nat.add_mul, coefficient_sum]

-- Normalize only the small coefficients, while l is still a variable.
private theorem prefix_window_room_at (l b d q u : ℕ)
    (hb : b = 75557863730312369930240) (hd : d = 1694577218886 * l)
    (hq : q = 2^40) (hl : 847288609443 ≤ l) (hu : u ≤ 2^37 * l) :
    b + d + 3*u ≤ 2 * (q * l) := by
  rw [hb, hd, hq, ← Nat.mul_assoc 2, show 2 * (2:ℕ)^40 = 2199023255552 by decide]
  rw [show (2:ℕ)^37 = 137438953472 by decide] at hu
  exact reduced_window l u hl hu

theorem prefix_window_room (u : ℕ) (hu : u ≤ 2^37 * L) :
    4 * budget Q (2^34) + 2 * widthAt prefixDigits + 3*u ≤ 2 * (Q * L) :=
  prefix_window_room_at L (4 * budget Q (2^34)) (2 * widthAt prefixDigits) Q u
    setup_cost slot_cost rfl width_lower hu

theorem prefix_base_room :
    4 * budget Q (2^34) + 2 * widthAt prefixDigits ≤ 2 * (Q * L) :=
  (Nat.le_add_right _ _).trans (prefix_window_room 0 (Nat.zero_le _))

-- Transport both the cut and weight before substituting the fixed width.
private theorem weighted_at_width (q a k l u : ℕ) (w : ℝ)
    (hl : widthAt a = l) (hw : (2 * (l:ℝ))^q / 4^(q*l) = w)
    (hs : 4 * budget q a + 2 * widthAt k + 3*u ≤ 2 * (q*l))
    (i : Fin (widthAt k)) :
    ∃ n ∈ Inverse.layer (2 * (q*l) + u),
      n % widthAt k = i.val ∧
      Inverse.odds (2 * (q*l) + u) n = budget q a + u + 1 ∧
      w ≤ Inverse.factor (2 * (q*l) + u) n := by
  subst w
  subst l
  exact weighted_prefix_at q a k u hs i

/-- The window length is one sixteenth of the base depth. Witnesses
may depend on both u and i. No cofinal assertion is made here. -/
theorem finite_prefix_window (u : ℕ) (hu : u ≤ 2^37 * L)
    (i : Fin (widthAt prefixDigits)) :
    ∃ n ∈ Inverse.layer (2 * (Q * L) + u),
      n % widthAt prefixDigits = i.val ∧
      Inverse.odds (2 * (Q * L) + u) n = budget Q (2^34) + u + 1 ∧
      weight ≤ Inverse.factor (2 * (Q * L) + u) n :=
  weighted_at_width Q (2^34) prefixDigits L u weight fixed_width rfl
    (prefix_window_room u hu) i

private theorem drop_zero_offset {d : ℕ} (s v : ℕ) (w : ℝ) (i : Fin d)
    (h : ∃ n ∈ Inverse.layer (s+0), n % d = i.val ∧
      Inverse.odds (s+0) n = v ∧ w ≤ Inverse.factor (s+0) n) :
    ∃ n ∈ Inverse.layer s, n % d = i.val ∧ w ≤ Inverse.factor s n := by
  rw [Nat.add_zero] at h
  obtain ⟨n,hn,hi,_,hw⟩ := h
  exact ⟨n,hn,hi,hw⟩

theorem finite_prefix (i : Fin (widthAt prefixDigits)) :
    ∃ n ∈ Inverse.layer (2 * (Q * L)), n % widthAt prefixDigits = i.val ∧
      weight ≤ Inverse.factor (2 * (Q * L)) n :=
  drop_zero_offset (2 * (Q * L)) (budget Q (2^34) + 0 + 1) weight i
    (finite_prefix_window 0 (Nat.zero_le _) i)

/-- Distinct residues select distinct terms in any nonnegative sum
over one layer. This also applies to the continuation at a later cut. -/
theorem sum_over_residues {d s : ℕ} (f : Fin d → ℕ) (g : ℕ → ℝ)
    (hf : ∀ i, f i ∈ Inverse.layer s ∧ f i % d = i.val) (hg : ∀ n, 0 ≤ g n) :
    (∑ i, g (f i)) ≤ ∑ n ∈ Inverse.layer s, g n := by
  have hi : Set.InjOn f (↑(univ : Finset (Fin d)) : Set (Fin d)) := by
    intro i _ j _ he
    apply Fin.ext
    rw [← (hf i).2, ← (hf j).2, he]
  have hs : univ.image f ⊆ Inverse.layer s := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact (hf i).1
  calc
    _ = ∑ n ∈ univ.image f, g n := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hg n)

private theorem layer_total {d s : ℕ} {w : ℝ}
    (h : ∀ i : Fin d, ∃ n ∈ Inverse.layer s, n % d = i.val ∧ w ≤ Inverse.factor s n) :
    (d:ℝ) * w ≤ Inverse.weight s := by
  let f (i : Fin d) := Classical.choose (h i)
  have hf (i : Fin d) :
      f i ∈ Inverse.layer s ∧ f i % d = i.val ∧ w ≤ Inverse.factor s (f i) :=
    Classical.choose_spec (h i)
  calc
    _ = ∑ _i : Fin d, w := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, Inverse.factor s (f i) := sum_le_sum fun i _ => (hf i).2.2
    _ ≤ ∑ n ∈ Inverse.layer s, Inverse.factor s n :=
      sum_over_residues (s := s) f (Inverse.factor s)
        (fun i => ⟨(hf i).1,(hf i).2.1⟩) (Inverse.factor_nonneg s)

/-- A finite interval of lower bounds on the actual root weight.
The denominator in weight is held fixed across the interval. -/
theorem finite_window_weight (u : ℕ) (hu : u ≤ 2^37 * L) :
    (widthAt prefixDigits : ℝ) * weight ≤ Inverse.weight (2 * (Q*L) + u) := by
  apply layer_total (d := widthAt prefixDigits) (s := 2 * (Q*L) + u) (w := weight)
  intro i
  obtain ⟨n,hn,hi,_,hw⟩ := finite_prefix_window u hu i
  exact ⟨n,hn,hi,hw⟩

end CollatzDeltaOne.Unconditional
