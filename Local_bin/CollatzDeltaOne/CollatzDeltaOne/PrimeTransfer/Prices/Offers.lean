import CollatzDeltaOne.PrimeTransfer.Prices.Invoice
import CollatzDeltaOne.PrimeTransfer.Prices.Separation

/-!
Select the first successful price for every source before a finite
cutoff. The unused index carries zero weight. The input families
come with actual prefix endpoints, not a lower bound on the final
sum of reciprocals.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

open CollatzAP Inverse

private theorem first_success (B : ℕ → Finset ℕ) (n : ℕ) :
    ∃ b : ℕ → ℕ, (∀ y, b y ≤ n) ∧ (∀ y, b y < n → y % modulus ∉ B (b y+1)) ∧
      ∀ j < n, ∀ y, j+1 ≤ b y → y % modulus ∈ B (j+1) := by
  let I (y : ℕ) := insert n ((range n).filter (fun j => y % modulus ∉ B (j+1)))
  have hn (y : ℕ) : (I y).Nonempty := ⟨n, mem_insert_self _ _⟩
  let b (y : ℕ) := (I y).min' (hn y)
  refine ⟨b, fun y => min'_le (I y) n (mem_insert_self _ _), ?_, ?_⟩
  · intro y hy
    have hm : b y ∈ I y := min'_mem (I y) (hn y)
    rcases mem_insert.mp hm with he | he
    · exact (hy.ne he).elim
    · exact (mem_filter.mp he).2
  · intro j hj y hy
    by_contra h
    have hm : j ∈ I y :=
      mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hj,h⟩))
    exact (not_le_of_gt (show j < b y from hy)) (min'_le (I y) j hm)

private theorem orbit_hits (n x : ℕ) (hh : hit (orbit n x)) : hit x := by
  induction n generalizing x with
  | zero => exact hh
  | succ n ih =>
    rw [orbit_add] at hh
    rw [← hit_step x]
    exact ih _ hh

/-- At each requested successful price, construct the inverse prefixes
and one suffix for each endpoint. Different endpoints are incomparable
for the shortcut map. Only a separate forecast for each receiver is used. -/
structure Offers (Y : Finset ℕ) (B : ℕ → Finset ℕ) (k : ℕ) : Prop where
  high : ∀ y ∈ Y, 2^14233 ≤ y ∧ y % 2 = 1
  success : ∀ y ∈ Y, hit y
  descent : ∀ y ∈ Y, ∀ n : ℕ, 0 < n → orbit n y % 2 = 1 → orbit n y < 2^14233
  families : ∀ (b : ℕ → ℕ) (n : ℕ), 0 < n →
    ∃ (P : ℕ → Finset ℕ) (d : ℕ → ℕ → ℕ) (r : ℕ → ℕ),
      (∀ y ∈ Y, b y < n → y % modulus ∉ B (b y+1) →
        1 / askPrice k (b y) ≤ ∑ x ∈ P y, prefixWeight (d y x) x) ∧
      (∀ y ∈ Y, ∀ x ∈ P y, orbit (d y x) x = y) ∧
      (∀ x ∈ Y.biUnion P, ∀ z ∈ Y.biUnion P, ∀ j : ℕ, orbit j x = z → x = z) ∧
      (∀ x ∈ Y.biUnion P, orbit 17416 (r x) = x ∧ Inverse.odds 17416 (r x) = 531 ∧
        2^57 ≤ r x ∧ Projected (r x))

theorem Offers.delivery {Y : Finset ℕ} {B : ℕ → Finset ℕ} {k : ℕ}
    (a : Offers Y B k) (hk : k ≤ openingSteps) (hl : 1 ≤ k) :
    Delivery Y B rate k := by
  intro n hn
  obtain ⟨b,hb,hgood,hbad⟩ := first_success B n
  obtain ⟨P,d,r,hw,hd,hsep,hs⟩ := a.families b n hn
  refine ⟨b, (Y.biUnion P).image r, fun y _ => hb y, fun j hj y _ => hbad j hj y,
    ⟨a.high,a.descent,P,d,r,?_,hd,?_⟩, ?_⟩
  · intro y hy
    by_cases hj : b y < n
    · exact (offer_price hk hl hj).trans (hw y hy hj (hgood y hj))
    · rw [discount, if_neg hj, zero_pow (by decide : (33:ℕ) ≠ 0), zero_div]
      exact sum_nonneg fun x _ => by unfold prefixWeight; positivity
  · intro x hx
    exact ⟨mem_image.mpr ⟨x,hx,rfl⟩, (hs x hx).1, (hs x hx).2.1⟩
  · refine ⟨?_, receivers_separate (P := Y.biUnion P) (r := r)
      (fun x hx => (hs x hx).1) hsep, ?_⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      refine ⟨(hs x hx).2.2.1, orbit_hits 17416 _ ?_⟩
      rw [(hs x hx).1]
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
      exact orbit_hits (d y x) x (by rw [hd y hy x hxy]; exact a.success y hy)
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact (hs x hx).2.2.2

#print axioms Offers.delivery

end CollatzDeltaOne.PrimeTransfer.Prices
end
