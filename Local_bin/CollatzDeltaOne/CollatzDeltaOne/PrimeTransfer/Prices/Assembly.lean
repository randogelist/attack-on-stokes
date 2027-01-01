import CollatzDeltaOne.PrimeTransfer.Prices.Tickets

/-!
For each source collect the distinct integers reached after reading
its inverse prefixes. A fixed-length suffix recovers each of these
integers from its receiver. Dropping nonnegative affine translations
twice gives a lower bound for the reciprocal of that receiver.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Finset CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def prefixWeight (d x : ℕ) : ℝ := (3:ℝ)^(Inverse.odds d x) / 2^d

def prefixPrice : ℝ := 1.166209781 * 2^19432

def suffixGain : ℝ := (3:ℝ)^531 / 2^17416

/-- On a ridge, all odd iterates after a source are below the source
cutoff. The family P y consists of prefix endpoints x, with lengths d y x.
Unserved sources may take the empty family when u (bid y) is zero.
The suffix condition uses the actual forward shortcut map, and r x
is the receiver chosen for x. -/
structure Assembly (Y : Finset ℕ) (bid : ℕ → ℕ) (u : ℕ → ℝ) (R : Finset ℕ) : Prop where
  high : ∀ y ∈ Y, 2^14233 ≤ y ∧ y % 2 = 1
  descent : ∀ y ∈ Y, ∀ n : ℕ, 0 < n → orbit n y % 2 = 1 → orbit n y < 2^14233
  families : ∃ (P : ℕ → Finset ℕ) (d : ℕ → ℕ → ℕ) (r : ℕ → ℕ),
    (∀ y ∈ Y, (u (bid y))^33 / prefixPrice ≤ ∑ x ∈ P y, prefixWeight (d y x) x) ∧
    (∀ y ∈ Y, ∀ x ∈ P y, orbit (d y x) x = y) ∧
    (∀ x ∈ Y.biUnion P, r x ∈ R ∧ orbit 17416 (r x) = x ∧ Inverse.odds 17416 (r x) = 531)

variable {Y : Finset ℕ} {bid : ℕ → ℕ} {u : ℕ → ℝ} {R : Finset ℕ}

private theorem ridge_return (a : Assembly Y bid u R) {y z n : ℕ}
    (hy : y ∈ Y) (hz : z ∈ Y) (h : orbit n y = z) : y = z := by
  by_cases hn : n = 0
  · subst n
    exact h
  have ho : orbit n y % 2 = 1 := by rw [h]; exact (a.high z hz).2
  have hl := a.descent y hy n (Nat.pos_of_ne_zero hn) ho
  rw [h] at hl
  exact ((not_lt_of_ge (a.high z hz).1) hl).elim

/-- The ridge test separates the different prefix families. -/
private theorem distinct_sources (a : Assembly Y bid u R) {x y z i j : ℕ}
    (hy : y ∈ Y) (hz : z ∈ Y) (hi : orbit i x = y) (hj : orbit j x = z) :
    y = z := by
  rcases le_total i j with hij | hji
  · apply ridge_return a (n := j-i) hy hz
    rw [← hi, ← orbit_add, Nat.sub_add_cancel hij, hj]
  · symm
    apply ridge_return a (n := i-j) hz hy
    rw [← hj, ← orbit_add, Nat.sub_add_cancel hji, hi]

/-- Every actual branch contributes its odd-step multiplier, with no
assumption on the magnitude of the affine translation. -/
private theorem affine_reciprocal {d x y : ℕ} (hy : 0 < y) (h : orbit d x = y) :
    0 < x ∧ prefixWeight d x * (y:ℝ)⁻¹ ≤ (x:ℝ)⁻¹ := by
  have hx : 0 < x := by
    by_contra! hle
    rw [show x = 0 by omega, CollatzDensity.orbit_zero_input] at h
    omega
  refine ⟨hx, ?_⟩
  have ha := Inverse.affine_le d x
  rw [h] at ha
  have hr : (3:ℝ)^(Inverse.odds d x) * x ≤ 2^d * (y:ℝ) := by
    exact_mod_cast ha
  have hxp : (0:ℝ) < x := Nat.cast_pos.mpr hx
  have hyp : (0:ℝ) < y := Nat.cast_pos.mpr hy
  rw [← div_eq_mul_inv, ← one_div (x:ℝ), div_le_div_iff₀ hyp hxp, one_mul,
    prefixWeight, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hr.trans_eq (mul_comm _ _)

private theorem attach_suffix {x y r d : ℕ} (hy : 0 < y)
    (hp : orbit d x = y) (hr : orbit 17416 r = x) (ho : Inverse.odds 17416 r = 531) :
    prefixWeight d x * (suffixGain * (y:ℝ)⁻¹) ≤ (r:ℝ)⁻¹ := by
  obtain ⟨hx, hw⟩ := affine_reciprocal hy hp
  have hs := (affine_reciprocal hx hr).2
  rw [prefixWeight, ho] at hs
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw
    (by unfold suffixGain; positivity : 0 ≤ suffixGain)).trans hs

private theorem scale_identity {A B C S y v : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < C) (hy : 0 < y) :
    A / y * v * S / (A*B*C) = v / C * (S / B * y⁻¹) := by
  field_simp <;> ring

private theorem source_scale {y : ℕ} (hy : 0 < y) (v : ℝ) :
    sourceMass y * v * 3^531 / cost =
      v / prefixPrice * (suffixGain * (y:ℝ)⁻¹) := by
  rw [sourceMass, cost, pow_add (2:ℝ) 753 17416, prefixPrice, suffixGain]
  exact scale_identity (by positivity) (by positivity) (by positivity) (Nat.cast_pos.mpr hy)

/-- Each charged integer occurs at most once. A common receiver fixes
its prefix endpoint after exactly 17416 steps, and the forward orbit
of that endpoint determines its unique ridge source. -/
theorem assemble (a : Assembly Y bid u R) :
    (∑ y ∈ Y, sourceMass y * (u (bid y))^33) * 3^531 / cost ≤ reciprocal R := by
  obtain ⟨P, d, r, hprice, hp, hr⟩ := a.families
  have hd : Set.PairwiseDisjoint (↑Y : Set ℕ) P := by
    intro y hy z hz hne
    apply Finset.disjoint_left.mpr
    intro x hxy hxz
    exact hne (distinct_sources a hy hz (hp y hy x hxy) (hp z hz x hxz))
  have hi : Set.InjOn r (↑(Y.biUnion P) : Set ℕ) := by
    intro x hx z hz he
    calc
      x = orbit 17416 (r x) := (hr x hx).2.1.symm
      _ = orbit 17416 (r z) := by rw [he]
      _ = z := (hr z hz).2.1
  have hs : (Y.biUnion P).image r ⊆ R := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact (hr x hx).1
  have hg : 0 ≤ suffixGain := by unfold suffixGain; positivity
  calc
    _ ≤ ∑ x ∈ Y.biUnion P, (r x : ℝ)⁻¹ := by
      rw [sum_mul, sum_div, sum_biUnion hd]
      refine sum_le_sum ?_
      intro y hy
      have hy' : 0 < y := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^14233) (a.high y hy).1
      rw [source_scale hy']
      refine (mul_le_mul_of_nonneg_right (hprice y hy)
        (by positivity : 0 ≤ suffixGain * (y:ℝ)⁻¹)).trans ?_
      rw [sum_mul]
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨_, h₁, h₂⟩ := hr x (mem_biUnion.mpr ⟨y,hy,hx⟩)
      exact attach_suffix hy' (hp y hy x hx) h₁ h₂
    _ = ∑ t ∈ (Y.biUnion P).image r, (t:ℝ)⁻¹ := by rw [sum_image hi]
    _ ≤ reciprocal R := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

#print axioms assemble

end CollatzDeltaOne.PrimeTransfer.Prices
end
