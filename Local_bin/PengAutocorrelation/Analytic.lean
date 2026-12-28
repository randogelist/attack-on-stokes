import Mathlib

/-! Peng 3.4, analytic reduction. ScalarTest is an explicit hypothesis. -/

-- Chains.lean
/-!
# Counting prescribed differences in a rectangle

Number both lists starting at zero.  The cells in chain `j` run along row
`j` to column `n - 1 - j`, then down that column.  The sum of the two
indices increases by one at every step.  The integer difference of the
list entries also increases strictly, but may skip some values.
-/

namespace Peng

open Finset

/-- Both dimensions allow zero. Only the indicated prefixes of A and B matter. -/
def differencePairs (m n : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range n)).filter fun p => A p.1 - B p.2 ∈ S

/-- Number of the chain containing a given pair of indices. -/
def chainIndex (n : ℕ) (p : ℕ × ℕ) : ℕ := min p.1 (n - 1 - p.2)

/-- The number of positions in chain j. -/
def chainLength (m n j : ℕ) : ℕ := m + n - 1 - 2 * j

def differenceChain (m n : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) (j : ℕ) :=
  (differencePairs m n A B S).filter fun p => chainIndex n p = j

@[simp] theorem mem_differencePairs {m n : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    {p : ℕ × ℕ} :
    p ∈ differencePairs m n A B S ↔
      (p.1 < m ∧ p.2 < n) ∧ A p.1 - B p.2 ∈ S := by
  simp only [differencePairs, mem_filter, mem_product, mem_range]

@[simp] theorem mem_differenceChain {m n j : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    {p : ℕ × ℕ} :
    p ∈ differenceChain m n A B S j ↔
      ((p.1 < m ∧ p.2 < n) ∧ A p.1 - B p.2 ∈ S) ∧ min p.1 (n - 1 - p.2) = j := by
  rw [differenceChain, Finset.mem_filter, mem_differencePairs]
  rfl

theorem differencePairs_card_eq_sum (m n : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) :
    (differencePairs m n A B S).card =
      ∑ j ∈ range (min m n), (differenceChain m n A B S j).card := by
  refine card_eq_sum_card_fiberwise (f := chainIndex n) ?_
  intro p hp
  obtain ⟨⟨h₁, h₂⟩, _⟩ := mem_differencePairs.mp hp
  rw [mem_coe, mem_range, chainIndex]
  omega

/-- The diagonal number, shifted to start at zero, is injective within a chain. -/
theorem differenceChain_card_le_length (m n j : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) :
    (differenceChain m n A B S j).card ≤ chainLength m n j := by
  refine (card_le_card_of_injOn (s := differenceChain m n A B S j)
    (t := range (chainLength m n j)) (fun p => p.1 + p.2 - j) ?_ ?_).trans
      (card_range _).le
  · intro p hp
    obtain ⟨⟨⟨h₁, h₂⟩, _⟩, h⟩ := mem_differenceChain.mp hp
    rw [mem_coe, mem_range, chainLength]
    change p.1 + p.2 - j < m + n - 1 - 2 * j
    omega
  · intro p hp q hq he
    obtain ⟨⟨⟨_, hp₂⟩, _⟩, h⟩ := mem_differenceChain.mp hp
    obtain ⟨⟨⟨_, hq₂⟩, _⟩, h'⟩ := mem_differenceChain.mp hq
    change p.1 + p.2 - j = q.1 + q.2 - j at he
    apply Prod.ext <;> omega

/-- No prescribed difference occurs twice on one chain. -/
theorem differenceChain_card_le_shifts {m n : ℕ} {A B : ℕ → ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (S : Finset ℤ) (j : ℕ) :
    (differenceChain m n A B S j).card ≤ S.card := by
  refine card_le_card_of_injOn (fun p => A p.1 - B p.2) ?_ ?_
  · intro p hp
    exact (mem_differenceChain.mp hp).1.2
  · intro p hp q hq he
    obtain ⟨⟨⟨hp₁, hp₂⟩, _⟩, h⟩ := mem_differenceChain.mp hp
    obtain ⟨⟨⟨hq₁, hq₂⟩, _⟩, h'⟩ := mem_differenceChain.mp hq
    change A p.1 - B p.2 = A q.1 - B q.2 at he
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have ha := hA hp₁ hq₁ hlt
      have hb := hB.antitoneOn hp₂ hq₂ (by omega)
      omega
    · rw [heq] at he
      exact Prod.ext heq (hB.injOn hp₂ hq₂ (by omega))
    · have ha := hA hq₁ hp₁ hgt
      have hb := hB.antitoneOn hq₂ hp₂ (by omega)
      omega

/-- The general difference bound holds for every finite set of shifts. -/
theorem differencePairs_card_le {m n : ℕ} {A B : ℕ → ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (S : Finset ℤ) :
    (differencePairs m n A B S).card ≤
      ∑ j ∈ range (min m n), min (m + n - 1 - 2 * j) S.card := by
  rw [differencePairs_card_eq_sum]
  exact sum_le_sum fun j _ => le_min (differenceChain_card_le_length m n j A B S)
    (differenceChain_card_le_shifts hA hB S j)

/-- In particular, take zero and both signs of k distinct positive shifts. -/
theorem differencePairs_card_le_odd {m n k : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (hS : S.card = 2 * k + 1) :
    (differencePairs m n A B S).card ≤
      ∑ j ∈ range (min m n), min (m + n - 1 - 2 * j) (2 * k + 1) := by
  simpa only [hS] using differencePairs_card_le hA hB S

/-- Position `r` on chain `j`. The corner is at position `n - 1 - j`. -/
def chainCell (n j r : ℕ) : ℕ × ℕ :=
  (j + (r - (n - 1 - j)), min r (n - 1 - j))

theorem chainCell_sum (n j r : ℕ) :
    (chainCell n j r).1 + (chainCell n j r).2 = j + r := by
  simp only [chainCell]
  omega

theorem chainCell_spec {m n j r : ℕ} (hj : j < min m n)
    (hr : r < chainLength m n j) :
    ((chainCell n j r).1 < m ∧ (chainCell n j r).2 < n) ∧
      chainIndex n (chainCell n j r) = j := by
  simp only [chainCell, chainLength, chainIndex] at *
  omega

/-- The first m entries in the order 0,1,-1,2,-2,... listed increasingly. -/
def centeredAsc (m i : ℕ) : ℤ := (i : ℤ) - ↑((m - 1) / 2)

/-- The first n entries in the same order listed decreasingly. -/
def centeredDesc (n i : ℕ) : ℤ := (↑(n / 2) : ℤ) - i

theorem centeredAsc_strictMono (m : ℕ) : StrictMono (centeredAsc m) := by
  intro i j h
  simp only [centeredAsc]
  omega

theorem centeredDesc_strictAnti (n : ℕ) : StrictAnti (centeredDesc n) := by
  intro i j h
  simp only [centeredDesc]
  omega

theorem centered_interval_card (k : ℕ) :
    (Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
  rw [Int.card_Icc]
  omega

/-- The centered differences on chain j form consecutive integers.  Start at
the first one in [-k,k] and enumerate the next min(length, 2k+1) positions. -/
theorem centered_chain_lower_bound {m n j : ℕ} (hj : j < min m n) (k : ℕ) :
    min (m + n - 1 - 2 * j) (2 * k + 1) ≤
      (differenceChain m n (centeredAsc m) (centeredDesc n)
        (Icc (-(k : ℤ)) (k : ℤ)) j).card := by
  let offset := (m - 1) / 2 + n / 2 - j - k
  let L := min (m + n - 1 - 2 * j) (2 * k + 1)
  have hc : m + n - 3 ≤ 2 * ((m - 1) / 2 + n / 2) ∧
      2 * ((m - 1) / 2 + n / 2) ≤ m + n - 1 := by omega
  refine (card_range L).symm.le.trans (card_le_card_of_injOn
    (fun i => chainCell n j (offset + i)) ?_ ?_)
  · intro i hi
    have hi' : i < L := mem_range.mp hi
    dsimp [L] at hi'
    have hpos : offset + i < chainLength m n j := by
      dsimp [offset, chainLength]
      omega
    obtain ⟨hb, hcj⟩ := chainCell_spec hj hpos
    have hsum := chainCell_sum n j (offset + i)
    refine mem_differenceChain.mpr ⟨⟨hb, ?_⟩, hcj⟩
    rw [mem_Icc]
    dsimp [centeredAsc, centeredDesc]
    dsimp [offset] at hsum ⊢
    omega
  · intro i _ l _ h
    change chainCell n j (offset + i) = chainCell n j (offset + l) at h
    have hsum := chainCell_sum n j (offset + i)
    rw [h, chainCell_sum] at hsum
    omega

/-- Each individual chain of the centered pair attains the upper bound. -/
theorem centered_differenceChain_card {m n j : ℕ} (hj : j < min m n) (k : ℕ) :
    (differenceChain m n (centeredAsc m) (centeredDesc n)
      (Icc (-(k : ℤ)) (k : ℤ)) j).card =
      min (m + n - 1 - 2 * j) (2 * k + 1) := by
  refine le_antisymm (le_min (differenceChain_card_le_length _ _ _ _ _ _) ?_)
    (centered_chain_lower_bound hj k)
  rw [← centered_interval_card k]
  exact differenceChain_card_le_shifts
    ((centeredAsc_strictMono m).strictMonoOn _)
    ((centeredDesc_strictAnti n).strictAntiOn _) _ _

/-- Centered intervals attain the estimate for all sizes simultaneously. -/
theorem centered_differencePairs_card (m n k : ℕ) :
    (differencePairs m n (centeredAsc m) (centeredDesc n)
      (Icc (-(k : ℤ)) (k : ℤ))).card =
      ∑ j ∈ range (min m n), min (m + n - 1 - 2 * j) (2 * k + 1) := by
  rw [differencePairs_card_eq_sum]
  exact sum_congr rfl fun _ hj => centered_differenceChain_card (mem_range.mp hj) k

/-- Discrete rearrangement for differences of two finite ordered lists. -/
theorem differencePairs_rearrangement {m n k : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (hS : S.card = 2 * k + 1) :
    (differencePairs m n A B S).card ≤
    (differencePairs m n (centeredAsc m) (centeredDesc n)
      (Icc (-(k : ℤ)) (k : ℤ))).card := by
  rw [centered_differencePairs_card]
  exact differencePairs_card_le_odd hA hB hS

end Peng

-- Walk.lean
/-!
# Translation along integer walks

For a finitely supported real function, its autocorrelation deficit is half the
squared distance to a translate. Telescoping along the walk at each lattice
point and using Cauchy–Schwarz bounds the endpoint deficit by the walk length
times the sum of step deficits. Neither the function nor the steps need a sign
condition.

Averaging over finite independent paths then over their lengths proves the
window estimate with the second moment of the length law. The endpoint
mixture is explicit, so no additional probabilistic assumption is needed.
-/

noncomputable section

namespace Peng

open Finset Function

/-- Autocorrelation at shift n, with the sequence indexed by all integers. -/
def autocorr (Z : ℤ → ℝ) (n : ℤ) := ∑ᶠ i, Z i * Z (i + n)

/-- Squared change at i due to translation by n. -/
def sqChange (Z : ℤ → ℝ) (n i : ℤ) := (Z (i + n) - Z i) ^ 2

variable {Z : ℤ → ℝ}

private theorem finite_translate (hZ : HasFiniteSupport Z) (n : ℤ) :
    HasFiniteSupport (fun i => Z (i + n)) :=
  hZ.fun_comp_of_injective (Equiv.addRight n).injective

private theorem sum_translate (Z : ℤ → ℝ) (n : ℤ) :
    (∑ᶠ i, Z (i + n)) = ∑ᶠ i, Z i :=
  finsum_comp_equiv (Equiv.addRight n) (f := Z)

theorem sqChange_finite (hZ : HasFiniteSupport Z) (n : ℤ) :
    HasFiniteSupport (sqChange Z n) := by
  have h := (finite_translate hZ n).fun_sub hZ
  exact h.fun_comp (g := fun a : ℝ => a ^ 2) (by simp)

theorem sqChange_sum (hZ : HasFiniteSupport Z) (n : ℤ) :
    (∑ᶠ i, sqChange Z n i) = 2 * (autocorr Z 0 - autocorr Z n) := by
  have h0 := hZ.fun_mul_left Z
  have hn := finite_translate h0 n
  have hp := (hZ.fun_mul_left (fun i => Z (i + n))).fun_mul_right (fun _ => 2)
  calc
    _ = ∑ᶠ i, ((Z (i + n) * Z (i + n) + Z i * Z i) - 2 * (Z i * Z (i + n))) := by
        apply finsum_congr
        intro i
        unfold sqChange
        ring
    _ = _ := by
        rw [finsum_sub_distrib (hn.fun_add h0) hp, finsum_add_distrib hn h0,
          sum_translate (fun i => Z i * Z i) n, ← mul_finsum]
        simp only [autocorr, add_zero]
        ring

/-- Telescoping on a finite real sequence followed by Cauchy–Schwarz. -/
theorem sq_endpoint_le (f : ℕ → ℝ) (l : ℕ) :
    (f l - f 0) ^ 2 ≤ (l : ℝ) * ∑ j ∈ range l, (f (j+1) - f j) ^ 2 := by
  simpa only [one_mul, one_pow, sum_range_sub, sum_const, card_range, nsmul_eq_mul, mul_one]
    using sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1 : ℝ))
      (fun j => f (j+1) - f j)

/-- Walk location after the first j increments. -/
def walkPos (d : ℕ → ℤ) (j : ℕ) := ∑ r ∈ range j, d r

theorem sqChange_walk_le (Z : ℤ → ℝ) (d : ℕ → ℤ) (l : ℕ) (i : ℤ) :
    sqChange Z (walkPos d l) i ≤
      (l : ℝ) * ∑ j ∈ range l, sqChange Z (d j) (i + walkPos d j) := by
  simpa only [sqChange, walkPos, sum_range_succ, sum_range_zero, add_zero, add_assoc]
    using sq_endpoint_le (fun j => Z (i + walkPos d j)) l

/-- The endpoint deficit is at most the length times the sum of step deficits.
The empty walk is included. Only the first l values of d are used. -/
theorem autocorr_walk_le (hZ : HasFiniteSupport Z) (d : ℕ → ℤ) (l : ℕ) :
    autocorr Z 0 - autocorr Z (∑ j ∈ range l, d j) ≤
      (l : ℝ) * ∑ j ∈ range l, (autocorr Z 0 - autocorr Z (d j)) := by
  let F : ℕ → ℤ → ℝ := fun j i => sqChange Z (d j) (i + walkPos d j)
  have hF (j : ℕ) : HasFiniteSupport (F j) :=
    finite_translate (sqChange_finite hZ (d j)) (walkPos d j)
  have step (j : ℕ) : (∑ᶠ i, F j i) = 2 * (autocorr Z 0 - autocorr Z (d j)) :=
    (sum_translate (sqChange Z (d j)) (walkPos d j)).trans (sqChange_sum hZ (d j))
  have hs := HasFiniteSupport.sum (f := F) hF (range l)
  have h := finsum_le_finsum' (sqChange_finite hZ (walkPos d l))
    (hs.fun_mul_right (fun _ => (l : ℝ))) (sqChange_walk_le Z d l)
  rw [sqChange_sum hZ, ← mul_finsum,
    finsum_sum_comm (range l) (fun i j => F j i) (fun j _ => hF j)] at h
  simp only [step, ← mul_sum, walkPos] at h
  linarith

/-- The same estimate for an explicitly finite path. -/
theorem autocorr_walk_fin_le (hZ : HasFiniteSupport Z) {l : ℕ} (d : Fin l → ℤ) :
    autocorr Z 0 - autocorr Z (∑ j, d j) ≤
      (l : ℝ) * ∑ j, (autocorr Z 0 - autocorr Z (d j)) := by
  let D := fun j => if h : j < l then d ⟨j, h⟩ else 0
  have H := autocorr_walk_le hZ D l
  rw [← Fin.sum_univ_eq_sum_range D l, ← Fin.sum_univ_eq_sum_range
    (fun j => autocorr Z 0 - autocorr Z (D j)) l] at H
  simpa [D] using H

section Average

variable {α : Type*} [Fintype α] {p : α → ℝ}

/-- Weight of a fixed path of independent steps drawn with probabilities p. -/
def pathMass (p : α → ℝ) {l : ℕ} (f : Fin l → α) := ∏ j, p (f j)

theorem pathMass_sum (hp : ∑ x, p x = 1) (l : ℕ) :
    ∑ f : Fin l → α, pathMass p f = 1 := by
  unfold pathMass
  rw [← Fintype.prod_sum (fun (_ : Fin l) (x : α) => p x)]
  simp [hp]

theorem pathMass_marginal (hp : ∑ x, p x = 1) {l : ℕ} (j : Fin l) (g : α → ℝ) :
    ∑ f : Fin l → α, pathMass p f * g (f j) = ∑ x, p x * g x := by
  let G := fun (i : Fin l) (x : α) => p x * if i = j then g x else 1
  calc
    _ = ∑ f : Fin l → α, ∏ i, G i (f i) := by
      refine sum_congr rfl fun f _ => ?_
      unfold G pathMass
      rw [prod_mul_distrib]
      simp
    _ = ∏ i, ∑ x, G i x := (Fintype.prod_sum G).symm
    _ = _ := by
      rw [prod_eq_single j]
      · simp [G]
      · intro i _ hij
        simp [G, hij, hp]
      · simp

/-- Expected value of g at the endpoint of the l-step walk. -/
def walkMean (p : α → ℝ) (a : α → ℤ) (l : ℕ) (g : ℤ → ℝ) :=
  ∑ f : Fin l → α, pathMass p f * g (∑ j, a (f j))

/-- The endpoint deficit in expectation costs at most l² single-step deficits. -/
theorem autocorr_walk_mean_le (hZ : HasFiniteSupport Z)
    (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (a : α → ℤ) (l : ℕ) :
    (l : ℝ) ^ 2 * ∑ x, p x * autocorr Z (a x) ≤
      ((l : ℝ) ^ 2 - 1) * autocorr Z 0 + walkMean p a l (autocorr Z) := by
  let D := fun x => autocorr Z 0 - autocorr Z (a x)
  have H : (∑ f : Fin l → α, pathMass p f *
      (autocorr Z 0 - autocorr Z (∑ j, a (f j)))) ≤
      ∑ f : Fin l → α, pathMass p f * ((l : ℝ) * ∑ j, D (f j)) := by
    refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (autocorr_walk_fin_le hZ (fun j => a (f j))) ?_
    exact prod_nonneg fun j _ => hp₀ (f j)
  have Hleft : (∑ f : Fin l → α, pathMass p f *
      (autocorr Z 0 - autocorr Z (∑ j, a (f j)))) =
      autocorr Z 0 - walkMean p a l (autocorr Z) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, pathMass_sum hp, one_mul, walkMean]
  have Hright : (∑ f : Fin l → α, pathMass p f * ((l : ℝ) * ∑ j, D (f j))) =
      (l : ℝ) ^ 2 * (autocorr Z 0 - ∑ x, p x * autocorr Z (a x)) := by
    calc
      _ = (l : ℝ) * ∑ j : Fin l, ∑ f : Fin l → α, pathMass p f * D (f j) := by
        rw [sum_comm (s := (univ : Finset (Fin l))), mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [← mul_sum, mul_left_comm]
      _ = _ := by
        simp only [pathMass_marginal hp _ D, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [D, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
        ring
  rw [Hleft, Hright] at H
  linarith

/-- Endpoint law for paths of a single length. -/
def walkLaw (p : α → ℝ) (a : α → ℤ) (l : ℕ) (n : ℤ) :=
  ∑ f : Fin l → α, if n = ∑ j, a (f j) then pathMass p f else 0

private theorem finite_atom (k : ℤ) (b : ℝ) :
    HasFiniteSupport (fun n : ℤ => if n = k then b else 0) := by
  refine (Set.finite_singleton k).subset ?_
  intro n hn
  by_contra h
  exact hn (if_neg h)

theorem walkLaw_finite (p : α → ℝ) (a : α → ℤ) (l : ℕ) :
    HasFiniteSupport (walkLaw p a l) := by
  exact HasFiniteSupport.sum
    (f := fun (f : Fin l → α) (n : ℤ) =>
      if n = ∑ j, a (f j) then pathMass p f else 0)
    (fun f => finite_atom _ _) univ

theorem walkLaw_sum (p : α → ℝ) (a : α → ℤ) (l : ℕ) (g : ℤ → ℝ) :
    (∑ᶠ n, walkLaw p a l n * g n) = walkMean p a l g := by
  simp only [walkLaw, sum_mul]
  rw [finsum_sum_comm _ (fun n (f : Fin l → α) =>
    (if n = ∑ j, a (f j) then pathMass p f else 0) * g n)
    (fun f _ => (finite_atom _ _).fun_mul_left g)]
  unfold walkMean
  refine sum_congr rfl fun f _ => ?_
  rw [finsum_eq_single _ (∑ j, a (f j)) (fun _ hn => by simp [hn]), if_pos rfl]

/-- Distribution Q obtained by choosing the walk length with weights w. -/
def walkMixture (p : α → ℝ) (a : α → ℤ) (J : Finset ℕ) (w : ℕ → ℝ) (n : ℤ) :=
  ∑ l ∈ J, w l * walkLaw p a l n

theorem walkMixture_finite (p : α → ℝ) (a : α → ℤ) (J : Finset ℕ) (w : ℕ → ℝ) :
    HasFiniteSupport (walkMixture p a J w) :=
  HasFiniteSupport.sum (f := fun l n => w l * walkLaw p a l n)
    (fun l => (walkLaw_finite p a l).fun_mul_right _) J

theorem walkMixture_sum (p : α → ℝ) (a : α → ℤ) (J : Finset ℕ) (w : ℕ → ℝ)
    (g : ℤ → ℝ) :
    (∑ᶠ n, walkMixture p a J w n * g n) = ∑ l ∈ J, w l * walkMean p a l g := by
  simp only [walkMixture, sum_mul, mul_assoc]
  rw [finsum_sum_comm J (fun n l => w l * (walkLaw p a l n * g n))
    (fun l _ => ((walkLaw_finite p a l).fun_mul_left g).fun_mul_right _)]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_finsum, walkLaw_sum]

variable {J : Finset ℕ} {w : ℕ → ℝ}

theorem walkMixture_total (hp : ∑ x, p x = 1) (a : α → ℤ)
    (hw : ∑ l ∈ J, w l = 1) : ∑ᶠ n, walkMixture p a J w n = 1 := by
  simpa only [mul_one, walkMean, pathMass_sum hp, hw] using
    walkMixture_sum p a J w (fun _ => 1)

theorem walkMixture_nonneg (hp₀ : ∀ x, 0 ≤ p x) (a : α → ℤ)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (n : ℤ) : 0 ≤ walkMixture p a J w n := by
  refine sum_nonneg fun l hl => mul_nonneg (hw₀ l hl) (sum_nonneg fun f _ => ?_)
  split
  · exact prod_nonneg fun j _ => hp₀ (f j)
  · exact le_rfl

/-- Second moment M of the length distribution. -/
def walkMoment (J : Finset ℕ) (w : ℕ → ℝ) := ∑ l ∈ J, w l * (l : ℝ) ^ 2

/-- Average the fixed-length estimate over the length distribution. -/
theorem autocorr_mixture_le (hZ : HasFiniteSupport Z)
    (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (a : α → ℤ)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (hw : ∑ l ∈ J, w l = 1) :
    walkMoment J w * ∑ x, p x * autocorr Z (a x) ≤
      (walkMoment J w - 1) * autocorr Z 0 + ∑ᶠ n, walkMixture p a J w n * autocorr Z n := by
  rw [walkMixture_sum]
  have h := sum_le_sum (s := J) (fun l hl =>
    mul_le_mul_of_nonneg_left (autocorr_walk_mean_le hZ hp₀ hp a l) (hw₀ l hl))
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul,
    mul_sub, mul_one, sum_sub_distrib, hw] at h
  exact h

/-- The window inequality, allowing zero total weight. For positive Y, the
step distribution is y/Y. At Y = 0 the two sides vanish. -/
theorem autocorr_weighted_walk_le (hZ : HasFiniteSupport Z) (y : α → ℝ)
    (hy : ∀ x, 0 ≤ y x) (a : α → ℤ)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (hw : ∑ l ∈ J, w l = 1) :
    let Y := ∑ x, y x
    walkMoment J w * ∑ x, y x * autocorr Z (a x) ≤
      (walkMoment J w - 1) * Y * autocorr Z 0 +
      Y * ∑ᶠ n, walkMixture (fun x => y x / Y) a J w n * autocorr Z n := by
  intro Y
  have hY : 0 ≤ Y := sum_nonneg fun x _ => hy x
  rcases hY.eq_or_lt with h0 | hpos
  · have hy0 (x : α) : y x = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun t _ => hy t)).mp h0.symm x (mem_univ x)
    simp [← h0, hy0]
  · let P := fun x => y x / Y
    have hP₀ (x : α) : 0 ≤ P x := div_nonneg (hy x) hpos.le
    have hP : ∑ x, P x = 1 := by
      simp only [P, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hpos.ne'
    have hstep : Y * (∑ x, P x * autocorr Z (a x)) = ∑ x, y x * autocorr Z (a x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [← mul_assoc, mul_div_cancel₀ (y x) hpos.ne']
    have h := mul_le_mul_of_nonneg_left (autocorr_mixture_le hZ hP₀ hP a hw₀ hw) hpos.le
    rw [mul_left_comm, hstep, mul_add, ← mul_assoc Y _ (autocorr Z 0), mul_comm Y] at h
    exact h

/-- Positive increments and positive lengths give only positive shifts. -/
theorem walkMixture_eq_zero_of_nonpos (p : α → ℝ) (a : α → ℤ)
    (ha : ∀ x, 0 < a x) (hJ : ∀ l ∈ J, 0 < l) (w : ℕ → ℝ)
    {n : ℤ} (hn : n ≤ 0) : walkMixture p a J w n = 0 := by
  refine sum_eq_zero fun l hl => ?_
  have hpos := hJ l hl
  have hsum (f : Fin l → α) : 0 < ∑ j, a (f j) :=
    sum_pos (fun i _ => ha (f i)) ⟨⟨0, hpos⟩, mem_univ _⟩
  have hzero : walkLaw p a l n = 0 :=
    sum_eq_zero fun f _ => if_neg (hn.trans_lt (hsum f)).ne
  rw [hzero, mul_zero]

/-- Window estimate for any finite set of natural increments I. -/
theorem autocorr_window_le (hZ : HasFiniteSupport Z) (I : Finset ℕ) (y : ℕ → ℝ)
    (hy : ∀ x ∈ I, 0 ≤ y x)
    (hw₀ : ∀ l ∈ J, 0 ≤ w l) (hw : ∑ l ∈ J, w l = 1) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    walkMoment J w * ∑ x ∈ I, y x * autocorr Z x ≤
      (walkMoment J w - 1) * Y * autocorr Z 0 + Y * ∑ᶠ n, Q n * autocorr Z n := by
  have H := autocorr_weighted_walk_le hZ (fun x : I => y x) (fun x => hy x x.property)
    (fun x => (x.val : ℤ)) hw₀ hw
  simpa only [sum_coe_sort I y, sum_coe_sort I (fun x => y x * autocorr Z x)] using H

end Average

end Peng
end

-- Layers.lean
/-!
# Weighted rearrangement on the integers

We list the nonzero entries in decreasing order, placing the new values at
0, 1, -1, 2, -2, ... . Finite summation by parts transfers the bound on
each pair of initial segments to the weighted autocorrelation.
-/

noncomputable section

namespace Peng
open Finset Function

def centerSite (i : ℕ) : ℤ :=
  if i % 2 = 0 then -((i : ℤ) / 2) else ((i : ℤ) + 1) / 2

def centerRank (x : ℤ) : ℕ :=
  if x ≤ 0 then (-2*x).toNat else (2*x-1).toNat

@[simp] theorem centerRank_site (i : ℕ) : centerRank (centerSite i) = i := by
  unfold centerRank centerSite
  split_ifs <;> omega

@[simp] theorem centerSite_rank (x : ℤ) : centerSite (centerRank x) = x := by
  unfold centerSite centerRank
  split_ifs <;> omega

theorem center_inj : Injective centerSite :=
  LeftInverse.injective centerRank_site

namespace Layers

def sites (f : ℕ → ℤ) (m : ℕ) := (range m).image f

theorem sites_card {f : ℕ → ℤ} {m : ℕ} (hf : Set.InjOn f (Set.Iio m)) :
    (sites f m).card = m := by
  unfold sites
  rw [card_image_of_injOn, card_range]
  rwa [coe_range]

theorem center_sites (m : ℕ) (hm : 0 < m) :
    sites centerSite m = Icc (-(((m-1)/2 : ℕ) : ℤ)) ((m/2 : ℕ) : ℤ) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold centerSite
    split <;> omega
  · rw [sites_card (Set.injOn_of_injective center_inj), Int.card_Icc]
    omega

theorem asc_sites (m : ℕ) : sites (centeredAsc m) m = sites centerSite m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sites]
  rw [center_sites m hm]
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold centeredAsc
    omega
  · rw [sites_card ((centeredAsc_strictMono m).strictMonoOn _).injOn, Int.card_Icc]
    omega

theorem desc_sites (m : ℕ) : sites (centeredDesc m) m = sites centerSite m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sites]
  rw [center_sites m hm]
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold centeredDesc
    omega
  · rw [sites_card ((centeredDesc_strictAnti m).strictAntiOn _).injOn, Int.card_Icc]
    omega

theorem increasing {s : Finset ℤ} {m : ℕ} (h : s.card = m) :
    ∃ f : ℕ → ℤ, StrictMonoOn f (Set.Iio m) ∧ sites f m = s := by
  let f := fun i => if hi : i < m then s.orderEmbOfFin h ⟨i, hi⟩ else 0
  have hf : StrictMonoOn f (Set.Iio m) := by
    intro i hi j hj hij
    change i < m at hi
    change j < m at hj
    rw [show f i = _ from dif_pos hi, show f j = _ from dif_pos hj]
    exact (s.orderEmbOfFin h).strictMono (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)
  refine ⟨f, hf, eq_of_subset_of_card_le ?_ (by rw [sites_card hf.injOn, h])⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  unfold f
  rw [dif_pos (mem_range.mp hi)]
  exact orderEmbOfFin_mem _ _ _

theorem decreasing {s : Finset ℤ} {m : ℕ} (h : s.card = m) :
    ∃ f : ℕ → ℤ, StrictAntiOn f (Set.Iio m) ∧ sites f m = s := by
  obtain ⟨g, hg, he⟩ := increasing h
  let f := fun i => g (m - 1 - i)
  have hf : StrictAntiOn f (Set.Iio m) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    exact hg (show m-1-j < m by omega) (show m-1-i < m by omega) (by omega)
  refine ⟨f, hf, eq_of_subset_of_card_le ?_ (by rw [sites_card hf.injOn, h])⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  rw [← he]
  exact mem_image.mpr ⟨m-1-i, mem_range.mpr (by rw [mem_range] at hi; omega), rfl⟩

def kernelAt (S : Finset ℤ) (x y : ℤ) : ℝ := if x-y ∈ S then 1 else 0

theorem count_image {f g : ℕ → ℤ} {m n : ℕ}
    (hf : Set.InjOn f (Set.Iio m)) (hg : Set.InjOn g (Set.Iio n)) (S : Finset ℤ) :
    (∑ x ∈ sites f m, ∑ y ∈ sites g n, kernelAt S x y) =
      ((differencePairs m n f g S).card : ℝ) := by
  unfold sites differencePairs
  rw [sum_image (by rwa [coe_range] : Set.InjOn f ↑(range m)), ← sum_boole, sum_product]
  exact sum_congr rfl fun i _ =>
    sum_image (by rwa [coe_range] : Set.InjOn g ↑(range n))

theorem prefix_bound {f : ℕ → ℤ} {m n k : ℕ} {S : Finset ℤ}
    (hm : Set.InjOn f (Set.Iio m)) (hn : Set.InjOn f (Set.Iio n))
    (hS : S.card = 2*k+1) :
    (∑ i ∈ range m, ∑ j ∈ range n, kernelAt S (f i) (f j)) ≤
      ∑ i ∈ range m, ∑ j ∈ range n,
        kernelAt (Icc (-(k : ℤ)) k) (centerSite i) (centerSite j) := by
  obtain ⟨A,hA,hA'⟩ := increasing (sites_card hm)
  obtain ⟨B,hB,hB'⟩ := decreasing (sites_card hn)
  have H := Nat.cast_le (α := ℝ) |>.mpr (differencePairs_rearrangement hA hB hS)
  rw [← count_image hA.injOn hB.injOn, ← count_image
    ((centeredAsc_strictMono m).strictMonoOn _).injOn
    ((centeredDesc_strictAnti n).strictAntiOn _).injOn,
    hA', hB', asc_sites, desc_sites] at H
  unfold sites at H
  simp only [sum_image (by rwa [coe_range] : Set.InjOn f ↑(range m)),
    sum_image (by rwa [coe_range] : Set.InjOn f ↑(range n)),
    sum_image (Set.injOn_of_injective center_inj)] at H
  exact H

theorem parts (u F : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, (u i-u N)*F i) =
      ∑ a ∈ range N, (u a-u (a+1)) * ∑ i ∈ range (a+1), F i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun a =>
      (u a - u (a+1)) * ∑ i ∈ range (a+1), F i), ← ih, sum_range_succ F]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    ring

theorem weight_mono {u : ℕ → ℝ} {N : ℕ} (hu : Antitone u) (he : u N = 0)
    (F G : ℕ → ℝ) (h : ∀ m ≤ N, ∑ i ∈ range m, F i ≤ ∑ i ∈ range m, G i) :
    ∑ i ∈ range N, u i * F i ≤ ∑ i ∈ range N, u i * G i := by
  have H := sum_le_sum (s := range N) fun i hi =>
    mul_le_mul_of_nonneg_left (h (i+1) (mem_range.mp hi))
      (sub_nonneg.mpr (hu (Nat.le_succ i)))
  rw [← parts, ← parts, he] at H
  simpa only [sub_zero] using H

theorem weight2 {u : ℕ → ℝ} {N : ℕ} (hu : Antitone u) (he : u N = 0)
    (F G : ℕ → ℕ → ℝ) (h : ∀ m ≤ N, ∀ n ≤ N, (∑ i ∈ range m, ∑ j ∈ range n, F i j) ≤
      ∑ i ∈ range m, ∑ j ∈ range n, G i j) :
    (∑ i ∈ range N, u i * ∑ j ∈ range N, u j * F i j) ≤
      ∑ i ∈ range N, u i * ∑ j ∈ range N, u j * G i j := by
  refine weight_mono hu he _ _ ?_
  intro m hm
  rw [sum_comm, sum_comm (s := range m)]
  simp only [← mul_sum]
  refine weight_mono hu he _ _ ?_
  intro n hn
  rw [sum_comm, sum_comm (s := range n)]
  exact h m hm n hn

variable {f : ℕ → ℤ} {Z : ℤ → ℝ} {N : ℕ}

theorem reindex (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (H : ℝ → ℝ) (hH : H 0 = 0) :
    (∑ᶠ i, H (Z i)) = ∑ j ∈ range N, H (Z (f j)) := by
  rw [finsum_eq_sum_of_support_subset _ (s := sites f N) ?_]
  · exact sum_image (by rwa [coe_range] : Set.InjOn f ↑(range N))
  · intro x hx
    apply hz
    intro he
    exact hx (by change H (Z x) = 0; rw [he, hH])

theorem evaluate (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (x : ℤ) :
    Z x = ∑ i ∈ range N, if f i = x then Z (f i) else 0 := by
  rw [← sum_image (f := fun z => if z = x then Z z else 0)
    (by rwa [coe_range] : Set.InjOn f ↑(range N)), sum_ite_eq']
  split
  · rfl
  · exact not_ne_iff.mp fun h => ‹x ∉ _› (hz h)

theorem shift_sum (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (S : Finset ℤ) (x : ℤ) :
    (∑ n ∈ S, Z (x+n)) = ∑ i ∈ range N, Z (f i) * kernelAt S (f i) x := by
  calc
    _ = ∑ n ∈ S, ∑ i ∈ range N, if f i - x = n then Z (f i) else 0 := by
      exact sum_congr rfl fun n _ => by simpa only [sub_eq_iff_eq_add'] using evaluate hf hz (x+n)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq]
      simp [kernelAt, mul_ite]

theorem autocorr_sum (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (S : Finset ℤ) :
    (∑ n ∈ S, autocorr Z n) = ∑ i ∈ range N,
      Z (f i) * ∑ j ∈ range N, Z (f j) * kernelAt S (f j) (f i) := by
  calc
    _ = ∑ n ∈ S, ∑ i ∈ range N, Z (f i) * Z (f i + n) := by
      refine sum_congr rfl fun n _ => ?_
      unfold autocorr
      rw [finsum_eq_sum_of_support_subset _ (s := sites f N) ?_]
      · exact sum_image (by rwa [coe_range] : Set.InjOn f ↑(range N))
      · exact (support_mul_subset_left Z (fun i => Z (i+n))).trans hz
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum, shift_sum hf hz]

theorem weighted_rearrangement {V : ℤ → ℝ} {u : ℕ → ℝ}
    (hf : Set.InjOn f (Set.Iio N)) (hz : support Z ⊆ ↑(sites f N))
    (hv : support V ⊆ ↑(sites centerSite N))
    (hu : Antitone u) (he : u N = 0)
    (hfz : ∀ i < N, Z (f i) = u i) (hcv : ∀ i < N, V (centerSite i) = u i)
    {k : ℕ} {S : Finset ℤ} (hS : S.card = 2*k+1) :
    (∑ n ∈ S, autocorr Z n) ≤ ∑ n ∈ Icc (-(k : ℤ)) k, autocorr V n := by
  have H := weight2 hu he (fun i j => kernelAt S (f j) (f i))
    (fun i j => kernelAt (Icc (-(k : ℤ)) k) (centerSite j) (centerSite i)) (by
      intro m hm n hn
      rw [sum_comm, sum_comm (s := range m)]
      exact prefix_bound (hf.mono (Set.Iio_subset_Iio hn)) (hf.mono (Set.Iio_subset_Iio hm)) hS)
  rw [autocorr_sum hf hz, autocorr_sum (Set.injOn_of_injective center_inj) hv]
  have changeU (g : ℕ → ℤ) (T : ℤ → ℝ) (h : ∀ i < N, T (g i) = u i) (R : Finset ℤ) :
      (∑ i ∈ range N, T (g i) * ∑ j ∈ range N, T (g j) * kernelAt R (g j) (g i)) =
      ∑ i ∈ range N, u i * ∑ j ∈ range N, u j * kernelAt R (g j) (g i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [h i (mem_range.mp hi)]
    exact congrArg (u i * ·) (sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)])
  rw [changeU f Z hfz, changeU centerSite V hcv]
  exact H

/-- Enumerate the finite support by nonincreasing value, breaking ties by a permutation. -/
theorem listing (hZ : HasFiniteSupport Z) (hz : ∀ i, 0 ≤ Z i) :
    ∃ (N : ℕ) (f : ℕ → ℤ) (u : ℕ → ℝ),
      Set.InjOn f (Set.Iio N) ∧ support Z ⊆ ↑(sites f N) ∧
      Antitone u ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, N ≤ i → u i = 0) ∧
      ∀ i < N, Z (f i) = u i := by
  let s := hZ.toFinset
  let N := s.card
  let A : Fin N ↪o ℤ := s.orderEmbOfFin rfl
  let b := fun i => -(Z (A i))
  let p := Tuple.sort b
  let f := fun i => if hi : i < N then A (p ⟨i,hi⟩) else 0
  let u := fun i => if i < N then Z (f i) else 0
  have hf : Set.InjOn f (Set.Iio N) := by
    intro i hi j hj he
    change i < N at hi
    change j < N at hj
    unfold f at he
    rw [dif_pos hi, dif_pos hj] at he
    exact congrArg Fin.val (p.injective (A.injective he))
  have hs : sites f N = s := by
    refine eq_of_subset_of_card_le ?_ (by rw [sites_card hf])
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    unfold f
    rw [dif_pos (mem_range.mp hi)]
    exact orderEmbOfFin_mem _ _ _
  have hu (i : ℕ) : 0 ≤ u i := by
    unfold u
    split
    · exact hz _
    · exact le_rfl
  refine ⟨N, f, u, hf, ?_, ?_, hu, fun i hi => if_neg (not_lt.mpr hi),
    fun i hi => (if_pos hi).symm⟩
  · rw [hs]
    exact fun _ hx => hZ.mem_toFinset.mpr hx
  · intro i j hij
    by_cases hj : j < N
    · have hi := hij.trans_lt hj
      unfold u f
      rw [if_pos hi, if_pos hj, dif_pos hi, dif_pos hj]
      exact neg_le_neg_iff.mp
        (Tuple.monotone_sort b (show (⟨i,hi⟩ : Fin N) ≤ ⟨j,hj⟩ from hij))
    · exact (if_neg hj : u j = 0).le.trans (hu _)

/-- Swapping one endpoint of an optimal interval with any larger shift
forces autocorrelations to decrease on the nonnegative half-line. -/
theorem antitone_of_optimal {V : ℤ → ℝ}
    (h : ∀ (k : ℕ) (S : Finset ℤ), S.card = 2*k+1 →
        (∑ n ∈ S, autocorr V n) ≤ ∑ n ∈ Icc (-(k : ℤ)) k, autocorr V n) :
    Antitone (fun i : ℕ => autocorr V i) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  let A := Icc (-(i : ℤ)) (i : ℤ)
  have hi : (i : ℤ) ∈ A := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hj : (j : ℤ) ∉ A.erase (i : ℤ) := by
    intro he
    have := (mem_Icc.mp (mem_of_mem_erase he)).2
    omega
  have hcard : (insert (j : ℤ) (A.erase (i : ℤ))).card = 2*i+1 := by
    rw [card_insert_of_notMem hj, card_erase_add_one hi, centered_interval_card]
  have H := h i _ hcard
  change _ ≤ ∑ n ∈ A, autocorr V n at H
  rw [sum_insert hj, ← add_sum_erase _ _ hi] at H
  exact le_of_add_le_add_right H

end Layers

open Layers in
/-- Simultaneous rearrangement for all odd shift sets. Equality of every
sum of a pointwise transform vanishing at zero records equimeasurability.
In particular the 3/2 mass and the zero shift are unchanged. -/
theorem exists_rearrangement {Z : ℤ → ℝ}
    (hZ : HasFiniteSupport Z) (hz : ∀ i, 0 ≤ Z i) :
    ∃ V : ℤ → ℝ, HasFiniteSupport V ∧ (∀ i, 0 ≤ V i) ∧ Antitone (V ∘ centerSite) ∧
      Antitone (fun i : ℕ => autocorr V i) ∧
      (∀ H : ℝ → ℝ, H 0 = 0 → (∑ᶠ i, H (Z i)) = ∑ᶠ i, H (V i)) ∧
      (∑ᶠ i, Z i * Real.sqrt (Z i)) = (∑ᶠ i, V i * Real.sqrt (V i)) ∧
      autocorr Z 0 = autocorr V 0 ∧
      ∀ (k : ℕ) (S : Finset ℤ), S.card = 2*k+1 →
        (∑ n ∈ S, autocorr Z n) ≤ ∑ n ∈ Icc (-(k : ℤ)) k, autocorr V n := by
  obtain ⟨N, f, u, hf, hs, hu, hu₀, he, hfz⟩ := listing hZ hz
  let V := fun x => u (centerRank x)
  have hc (i : ℕ) : V (centerSite i) = u i := by simp [V]
  have hv : support V ⊆ ↑(sites centerSite N) := by
    intro x hx
    have hr : centerRank x < N := lt_of_not_ge fun h => hx (he _ h)
    exact mem_image.mpr ⟨centerRank x, mem_range.mpr hr, centerSite_rank x⟩
  have hmass (H : ℝ → ℝ) (hH : H 0 = 0) :
      (∑ᶠ i, H (Z i)) = ∑ᶠ i, H (V i) := by
    rw [reindex hf hs H hH, reindex (Set.injOn_of_injective center_inj) hv H hH]
    exact sum_congr rfl fun i hi => by rw [hfz i (mem_range.mp hi), hc]
  refine ⟨V, (sites centerSite N).finite_toSet.subset hv, fun _ => hu₀ _, ?_, ?_, hmass,
    hmass (fun x => x * Real.sqrt x) (zero_mul _), ?_, ?_⟩
  · rw [show V ∘ centerSite = u from funext hc]
    exact hu
  · apply antitone_of_optimal
    intro k S hS
    exact weighted_rearrangement (Set.injOn_of_injective center_inj) hv hv hu
      (he _ le_rfl) (fun i _ => hc i) (fun i _ => hc i) hS
  · simpa only [autocorr, add_zero] using hmass (fun x => x*x) (zero_mul _)
  · intro k S hS
    exact weighted_rearrangement hf hs hv hu (he _ le_rfl) hfz (fun i _ => hc i) hS

end Peng
end

-- Ramps.lean
/-!
# Finite transport estimates for Peng's positive shifts

In the transport argument a source mass is carried to the normalized
three-halves powers of the target sequence. A strip is the region
`k ≤ x + y ≤ k + 1`. Its tiles are cut by source cells, target cells and
the two signs of each unit separation bin. The strip estimates below
use only finite sums and nonnegative real arithmetic.

See `explore-audit/young_reference.py` for the mathematical argument,
the separate integer reference certificate and its exact checker.
-/

noncomputable section
namespace Peng.Ramps
open Finset

/-- Finite Hölder with the local inequality stated in cubed form. -/
theorem sum_cubes_le {ι : Type*} (s : Finset ι) (I A B : ι → ℝ)
    (hi : ∀ i ∈ s, 0 ≤ I i) (ha : ∀ i ∈ s, 0 ≤ A i)
    (hb : ∀ i ∈ s, 0 ≤ B i)
    (hc : ∀ i ∈ s, I i ^ 3 ≤ A i * B i ^ 2) :
    (∑ i ∈ s, I i) ^ 3 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, B i) ^ 2 := by
  let T (i : ι) := Real.sqrt (I i * A i)
  have ht (i : ι) (h : i ∈ s) : T i ^ 2 = I i * A i :=
    Real.sq_sqrt (mul_nonneg (hi i h) (ha i h))
  have h₁ : (∑ i ∈ s, I i) ^ 2 ≤ (∑ i ∈ s, B i) * ∑ i ∈ s, T i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hb (fun _ _ => Real.sqrt_nonneg _) ?_
    intro i h
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (hb i h) (Real.sqrt_nonneg _))
    rw [mul_pow, ht i h]
    calc
      (I i ^ 2) ^ 2 = I i * I i ^ 3 := by ring
      _ ≤ I i * (A i * B i ^ 2) := mul_le_mul_of_nonneg_left (hc i h) (hi i h)
      _ = _ := by ring
  have h₂ : (∑ i ∈ s, T i) ^ 2 ≤ (∑ i ∈ s, I i) * ∑ i ∈ s, A i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s hi ha fun i h => (ht i h).le
  rcases (sum_nonneg hi).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sum_nonneg ha) (sq_nonneg _)
  apply le_of_mul_le_mul_of_pos_left _ h
  calc
    _ = ((∑ i ∈ s, I i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, B i) * ∑ i ∈ s, T i) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (∑ i ∈ s, B i) ^ 2 * (∑ i ∈ s, T i) ^ 2 := by rw [mul_pow]
    _ ≤ (∑ i ∈ s, B i) ^ 2 * ((∑ i ∈ s, I i) * ∑ i ∈ s, A i) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

/-- The nonnegative data of one tile. The two slopes describe the
increasing affine maps on its first and second coordinates. -/
structure Tile where
  area : ℝ
  slope₁ : ℝ
  slope₂ : ℝ
  source₁ : ℝ
  source₂ : ℝ
  target₁ : ℝ
  target₂ : ℝ
  shift : ℝ
  area_nn : 0 ≤ area
  slope₁_nn : 0 ≤ slope₁
  slope₂_nn : 0 ≤ slope₂
  target₁_nn : 0 ≤ target₁
  target₂_nn : 0 ≤ target₂
  shift_nn : 0 ≤ shift

namespace Tile

/-- Each source density equals the target mass density times the slope. -/
def Carries (w : Tile) (R : ℝ) : Prop :=
  w.target₁ ^ 3 * w.slope₁ ^ 2 = R ^ 2 * w.source₁ ^ 2 ∧
  w.target₂ ^ 3 * w.slope₂ ^ 2 = R ^ 2 * w.source₂ ^ 2

def transported (w : Tile) :=
  w.area * w.target₁ * w.target₂ * w.shift ^ 2 * w.slope₁ * w.slope₂

def reference (w : Tile) := w.area * (w.source₁ * w.source₂) ^ 2

def separation (w : Tile) := w.area * w.shift ^ 3 * (w.slope₁ + w.slope₂) / 2

theorem transported_nn (w : Tile) : 0 ≤ w.transported :=
  mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg w.area_nn w.target₁_nn) w.target₂_nn)
    (sq_nonneg _)) w.slope₁_nn) w.slope₂_nn

theorem reference_nn (w : Tile) : 0 ≤ w.reference :=
  mul_nonneg w.area_nn (sq_nonneg _)

theorem separation_nn (w : Tile) : 0 ≤ w.separation :=
  div_nonneg (mul_nonneg (mul_nonneg w.area_nn (pow_nonneg w.shift_nn 3))
    (add_nonneg w.slope₁_nn w.slope₂_nn)) (by norm_num)

/-- Two density identities and AM–GM for the slopes. -/
theorem cubic {w : Tile} {R : ℝ} (h : w.Carries R) :
    w.transported ^ 3 ≤ R ^ 4 * w.reference * w.separation ^ 2 := by
  have he : w.slope₁ * w.slope₂ ≤ ((w.slope₁ + w.slope₂) / 2) ^ 2 := by
    linarith only [sq_nonneg (w.slope₁ - w.slope₂)]
  calc
    _ = w.area ^ 3 * w.shift ^ 6 *
        (w.target₁ ^ 3 * w.slope₁ ^ 2) * (w.target₂ ^ 3 * w.slope₂ ^ 2) *
        (w.slope₁ * w.slope₂) := by unfold transported; ring
    _ = R ^ 4 * w.reference * (w.area * w.shift ^ 3) ^ 2 *
        (w.slope₁ * w.slope₂) := by rw [h.1, h.2]; unfold reference; ring
    _ ≤ R ^ 4 * w.reference * (w.area * w.shift ^ 3) ^ 2 *
        ((w.slope₁ + w.slope₂) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left he
        (mul_nonneg (mul_nonneg (by positivity) w.reference_nn) (sq_nonneg _))
    _ = _ := by unfold separation; ring

end Tile

/-- One complete strip of the transport. -/
theorem strip_ineq {ι : Type*} (s : Finset ι) (w : ι → Tile)
    {R Q D S : ℝ} (hQ : 0 < Q)
    (hw : ∀ i ∈ s, (w i).Carries R)
    (ha : 2 * Q ^ 4 * (∑ i ∈ s, (w i).reference) ≤ D ^ 3)
    (hb : (∑ i ∈ s, (w i).separation) ≤ S) :
    2 * Q ^ 4 * (∑ i ∈ s, (w i).transported) ^ 3 ≤ R ^ 4 * D ^ 3 * S ^ 2 := by
  have hm := sum_cubes_le s (fun i => (w i).transported)
    (fun i => R ^ 4 * (w i).reference) (fun i => (w i).separation)
    (fun i _ => (w i).transported_nn)
    (fun i _ => mul_nonneg (by positivity) (w i).reference_nn)
    (fun i _ => (w i).separation_nn) (fun i h => Tile.cubic (hw i h))
  rw [← mul_sum] at hm
  have ha₀ : 0 ≤ ∑ i ∈ s, (w i).reference := sum_nonneg fun i _ => (w i).reference_nn
  have hb₀ : 0 ≤ ∑ i ∈ s, (w i).separation := sum_nonneg fun i _ => (w i).separation_nn
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * Q ^ 4)
    _ = R ^ 4 * (2 * Q ^ 4 * (∑ i ∈ s, (w i).reference)) *
        (∑ i ∈ s, (w i).separation) ^ 2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity))
      (pow_le_pow_left₀ hb₀ hb 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (le_trans (by positivity) ha))

/-- Add the strip estimates using one more finite Hölder inequality.
Only the sum of the reference certificate entries enters the bound. -/
theorem sum_strips {κ ι : Type*} (s : Finset κ) (pieces : κ → Finset ι)
    (w : κ → ι → Tile) (D : κ → ℝ) {R Q S : ℝ} (hQ : 0 < Q) (hS : 0 ≤ S)
    (hD : ∀ k ∈ s, 0 ≤ D k)
    (hw : ∀ k ∈ s, ∀ i ∈ pieces k, (w k i).Carries R)
    (ha : ∀ k ∈ s, 2 * Q ^ 4 * (∑ i ∈ pieces k, (w k i).reference) ≤ D k ^ 3)
    (hb : ∀ k ∈ s, (∑ i ∈ pieces k, (w k i).separation) ≤ S)
    (hc : 2 * S ≤ ∑ k ∈ s, ∑ i ∈ pieces k, (w k i).transported) :
    16 * Q ^ 4 * S ≤ R ^ 4 * (∑ k ∈ s, D k) ^ 3 := by
  let I (k : κ) := ∑ i ∈ pieces k, (w k i).transported
  let C := R ^ 4 * S ^ 2 / (2 * Q ^ 4)
  have hc₀ : 0 ≤ C := by unfold C; positivity
  have hc₁ (k : κ) (hk : k ∈ s) : I k ^ 3 ≤ C * D k * D k ^ 2 := by
    have hu := strip_ineq (pieces k) (w k) hQ (hw k hk) (ha k hk) (hb k hk)
    calc
      I k ^ 3 ≤ R ^ 4 * D k ^ 3 * S ^ 2 / (2 * Q ^ 4) :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hu)
      _ = _ := by unfold C; ring
  have h := sum_cubes_le s I (fun k => C * D k) D
    (fun k _ => sum_nonneg fun i _ => (w k i).transported_nn)
    (fun k hk => mul_nonneg hc₀ (hD k hk)) hD hc₁
  rw [← mul_sum] at h
  have hpow : (2 * S) ^ 3 ≤ C * (∑ k ∈ s, D k) * (∑ k ∈ s, D k) ^ 2 :=
    le_trans (pow_le_pow_left₀ (by positivity) hc 3) h
  rcases hS.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (sum_nonneg hD) _)
  apply le_of_mul_le_mul_of_pos_right _ (pow_pos hp 2)
  calc
    _ = (2 * S) ^ 3 * (2 * Q ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 2 * Q ^ 4)
    _ = _ := by unfold C; field_simp

/-- Transferring the coefficient to the cubic moment. The area identities
are explicit hypotheses here. They are separate from the local arithmetic. -/
theorem positive_shifts_of_tiles {κ ι : Type*} (s : Finset κ)
    (pieces : κ → Finset ι) (w : κ → ι → Tile) (D : κ → ℝ)
    (M : ℕ) (T : ℕ → ℝ) {R Q : ℝ} (hQ : 0 < Q)
    (hT : ∀ i : ℕ, 0 ≤ T i) (hdec : ∀ i < M, T (i+1) ≤ T i)
    (hD : ∀ k ∈ s, 0 ≤ D k)
    (href : 1000000 * (∑ k ∈ s, D k) ^ 3 ≤ 324761 * 16 * Q ^ 4)
    (hw : ∀ k ∈ s, ∀ i ∈ pieces k, (w k i).Carries R)
    (ha : ∀ k ∈ s, 2 * Q ^ 4 * (∑ i ∈ pieces k, (w k i).reference) ≤ D k ^ 3)
    (hb : ∀ k ∈ s, (∑ i ∈ pieces k, (w k i).separation) ≤ ∑ n ∈ range M, T (n+1) ^ 3)
    (hc : (∑ k ∈ s, ∑ i ∈ pieces k, (w k i).transported) =
      ∑ n ∈ range M, (T n + T (n+1)) * T (n+1) ^ 2) :
    (∑ n ∈ range M, T (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * R ^ 4 := by
  have hlow : 2 * (∑ n ∈ range M, T (n+1) ^ 3) ≤
      ∑ k ∈ s, ∑ i ∈ pieces k, (w k i).transported := by
    rw [hc, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have h := mul_le_mul_of_nonneg_right (hdec n (mem_range.mp hn)) (sq_nonneg (T (n+1)))
    linarith only [h]
  have h := sum_strips s pieces w D hQ
    (sum_nonneg fun n _ => pow_nonneg (hT (n+1)) 3) hD hw ha hb hlow
  apply le_of_mul_le_mul_of_pos_left _ (by positivity : 0 < 16 * Q ^ 4)
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left href (by positivity : 0 ≤ R ^ 4)]


/-! ## The one-dimensional area calculation

At a corner (X,Y), put q = s-X-Y and δ = V(Y)-U(X)-n. The two
coordinates have slopes a,b. The slice x+y=s, x≥X, y≥Y, V(y)-U(x)≥n
has length max(0,min(q,(bq+δ)/(a+b))). The formulas below use only
the two breaks of this length. -/

/-- Positive part of a real number. -/
def ramp (q : ℝ) : ℝ := max 0 q

def wedge (a b δ q : ℝ) : ℝ :=
  max 0 (min q ((b*q+δ)/(a+b)))

/-- Slice formula for a corner above the line. -/
theorem wedge_pos {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ δ) (q : ℝ) :
    wedge a b δ q = ramp q - ramp (a*q-δ)/(a+b) := by
  have hp := add_pos ha hb
  unfold wedge ramp
  rcases le_total q 0 with h | h
  · have h₀ : a*q-δ ≤ 0 := sub_nonpos.mpr
      (le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le h) hd)
    rw [max_eq_left (le_trans (min_le_left _ _) h), max_eq_left h,
      max_eq_left h₀, zero_div, sub_zero]
  rw [max_eq_right h]
  rcases le_total (a*q-δ) 0 with h₀ | h₀
  · have ht : q ≤ (b*q+δ)/(a+b) := (le_div_iff₀ hp).mpr (by linarith only [h₀])
    rw [min_eq_left ht, max_eq_right h, max_eq_left h₀, zero_div, sub_zero]
  · have ht : (b*q+δ)/(a+b) ≤ q := (div_le_iff₀ hp).mpr (by linarith only [h₀])
    rw [min_eq_right ht, max_eq_right (by positivity : 0 ≤ (b*q+δ)/(a+b)),
      max_eq_right h₀]
    field_simp
    ring

/-- Slice formula for a corner below the line. -/
theorem wedge_neg {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : δ ≤ 0) (q : ℝ) :
    wedge a b δ q = ramp (b*q+δ)/(a+b) := by
  have hp := add_pos ha hb
  unfold wedge ramp
  rcases le_total (b*q+δ) 0 with h | h
  · have h₁ := div_nonpos_of_nonpos_of_nonneg h hp.le
    rw [max_eq_left (le_trans (min_le_right _ _) h₁), max_eq_left h, zero_div]
  · have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (by linarith only [hd,h] : 0 ≤ b*q) hb
    have ht : (b*q+δ)/(a+b) ≤ q := (div_le_iff₀ hp).mpr
      (by linarith only [hd,mul_nonneg ha.le hq])
    rw [min_eq_right ht, max_eq_right (div_nonneg h hp.le), max_eq_right h]

/-- A primitive of the piecewise-linear slice length, zero below the corner. -/
def wedgeArea (a b δ q : ℝ) : ℝ :=
  if 0 ≤ δ then
    ramp q ^ 2 / 2 - ramp (a*q-δ) ^ 2 / (2*a*(a+b))
  else
    ramp (b*q+δ) ^ 2 / (2*b*(a+b))

theorem wedgeArea_vanish {a b δ q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : q ≤ 0) : wedgeArea a b δ q = 0 := by
  unfold wedgeArea ramp
  split
  · rename_i h
    rw [max_eq_left hq, max_eq_left (by
       linarith only [h,mul_nonpos_of_nonneg_of_nonpos ha.le hq] : a*q-δ ≤ 0)]
    simp
  · rename_i h
    rw [max_eq_left (by
       linarith only [h,mul_nonpos_of_nonneg_of_nonpos hb.le hq] : b*q+δ ≤ 0)]
    simp

/-- Trapezoidal area for the primitive of a single ramp on an unsplit interval. -/
theorem ramp_square {x y : ℝ} (h : x ≤ y) (cut : y ≤ 0 ∨ 0 ≤ x) :
    ramp y ^ 2 - ramp x ^ 2 = (y-x)*(ramp x + ramp y) := by
  unfold ramp
  rcases cut with h₁|h₁
  · rw [max_eq_left h₁, max_eq_left (h.trans h₁)]
    ring
  · rw [max_eq_right h₁, max_eq_right (h₁.trans h)]
    ring

/-- On every piece between breaks the primitive difference is the exact
trapezoidal area, including subintervals ending exactly at a break. -/
theorem wedgeArea_piece {a b δ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : x ≤ y)
    (c₀ : y ≤ 0 ∨ 0 ≤ x) (c₁ : a*y-δ ≤ 0 ∨ 0 ≤ a*x-δ)
    (c₂ : b*y+δ ≤ 0 ∨ 0 ≤ b*x+δ) :
    2 * (wedgeArea a b δ y - wedgeArea a b δ x) =
      (y-x)*(wedge a b δ x + wedge a b δ y) := by
  have hp := add_pos ha hb
  by_cases hd : 0 ≤ δ
  · rw [wedge_pos ha hb hd, wedge_pos ha hb hd]
    have h₀ := ramp_square h c₀
    have h₁ := ramp_square (sub_le_sub_right (mul_le_mul_of_nonneg_left h ha.le) δ) c₁
    simp only [wedgeArea, if_pos hd]
    field_simp
    linear_combination a*(a+b)*h₀ - h₁
  · rw [wedge_neg ha hb ((lt_of_not_ge hd).le), wedge_neg ha hb ((lt_of_not_ge hd).le)]
    have h₂ := ramp_square (add_le_add_left (mul_le_mul_of_nonneg_left h hb.le) δ) c₂
    simp only [wedgeArea, if_neg hd]
    field_simp
    linear_combination h₂

/-- Beyond both breaks the leading term depends on one source coordinate
only. It cancels under the four-corner alternating sum. -/
theorem wedgeArea_far {a b δ q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : 0 ≤ a*q-δ) (hg : 0 ≤ b*q+δ) :
    wedgeArea a b δ q = (b*q+δ)^2/(2*b*(a+b)) - ramp δ ^ 2/(2*a*b) := by
  unfold wedgeArea ramp
  split
  · rename_i h
    have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (by linarith only [hf,h] : 0 ≤ a*q) ha
    rw [max_eq_right hq, max_eq_right hf, max_eq_right h]
    field_simp
    ring
  · rename_i h
    rw [max_eq_right hg, max_eq_left ((lt_of_not_ge h).le)]
    simp

/-- Lower left plus upper right, minus the two opposite corners. -/
def corners (F : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) :=
  F x₀ y₀ - F x₁ y₀ - F x₀ y₁ + F x₁ y₁

/-- All internal boundaries disappear on a rectangular product partition. -/
theorem sum_corners (F : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, corners F (x i) (x (i+1)) (y j) (y (j+1))) =
      corners F (x 0) (x m) (y 0) (y n) := by
  let G (i j : ℕ) := F (x (i+1)) (y j) - F (x i) (y j)
  have he (i j : ℕ) : corners F (x i) (x (i+1)) (y j) (y (j+1)) =
      G i (j+1) - G i j := by unfold G corners; ring
  simp only [he, sum_range_sub]
  rw [sum_sub_distrib]
  unfold G
  rw [sum_range_sub (fun i => F (x i) (y n)), sum_range_sub (fun i => F (x i) (y 0))]
  unfold corners
  ring

/-- Affine source-to-target map on a single piece. -/
def affine (a u x : ℝ) := a*x+u

/-- Target separation measured from one boundary of a unit bin. -/
def sep (a b u v n x y : ℝ) := affine b v y - affine a u x - n

/-- Upper slice endpoint has passed both breaks. -/
def Beyond (a b u v n U x y : ℝ) : Prop :=
  0 ≤ a*(U-x-y)-sep a b u v n x y ∧
  0 ≤ b*(U-x-y)+sep a b u v n x y

def cornerArea (a b u v n U x y : ℝ) :=
  wedgeArea a b (sep a b u v n x y) (U-x-y)

def above (n x y : ℝ) := -(ramp (y-x-n) ^ 2) / 2

/-- In a corner primitive the correction term depends on x but not y. -/
theorem corner_transport {a b u v n U x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Beyond a b u v n U x y) :
    a*b*cornerArea a b u v n U x y =
      a*(b*U+v-(a+b)*x-u-n)^2 / (2*(a+b)) +
        above n (affine a u x) (affine b v y) := by
  unfold cornerArea
  rw [wedgeArea_far ha hb h.1 h.2]
  have he : b*(U-x-y)+sep a b u v n x y = b*U+v-(a+b)*x-u-n := by
    unfold sep affine
    ring
  rw [he]
  unfold above sep
  field_simp
  ring

/-- A rectangle cut by one target separation threshold. -/
theorem above_transport {a b u v n U x₀ x₁ y₀ y₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ ({x₀,x₁} : Finset ℝ), ∀ y ∈ ({y₀,y₁} : Finset ℝ),
      Beyond a b u v n U x y) :
    a*b*corners (cornerArea a b u v n U) x₀ x₁ y₀ y₁ =
      corners (above n) (affine a u x₀) (affine a u x₁)
        (affine b v y₀) (affine b v y₁) := by
  simp only [corners, mul_add, mul_sub]
  rw [corner_transport ha hb (h x₀ (by simp) y₀ (by simp)),
      corner_transport ha hb (h x₁ (by simp) y₀ (by simp)),
      corner_transport ha hb (h x₀ (by simp) y₁ (by simp)),
      corner_transport ha hb (h x₁ (by simp) y₁ (by simp))]
  ring

/-- Area of a source rectangle with target separation in [n,n+1]. -/
def binArea (a b u v n U x₀ x₁ y₀ y₁ : ℝ) :=
  corners (cornerArea a b u v n U) x₀ x₁ y₀ y₁ -
  corners (cornerArea a b u v (n+1) U) x₀ x₁ y₀ y₁

def binKernel (n x y : ℝ) := above n x y - above (n+1) x y

/-- The area in a separation bin scales by exactly the product of the
slopes. This avoids an appeal to a multivariate change of variables. -/
theorem bin_transport {a b u v n U x₀ x₁ y₀ y₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t ∈ ({n,n+1} : Finset ℝ), ∀ x ∈ ({x₀,x₁} : Finset ℝ),
      ∀ y ∈ ({y₀,y₁} : Finset ℝ), Beyond a b u v t U x y) :
    a*b*binArea a b u v n U x₀ x₁ y₀ y₁ =
      corners (binKernel n) (affine a u x₀) (affine a u x₁)
        (affine b v y₀) (affine b v y₁) := by
  unfold binArea
  rw [mul_sub, above_transport ha hb (h n (by simp)),
      above_transport ha hb (h (n+1) (by simp))]
  unfold corners binKernel
  ring

/-- Area above a threshold in a unit target square. -/
theorem unit_above (x y n : ℝ) :
    corners (above n) x (x+1) y (y+1) =
      (ramp (y-x-n+1)^2 - 2*ramp (y-x-n)^2 + ramp (y-x-n-1)^2)/2 := by
  unfold corners above
  rw [show y-(x+1)-n = y-x-n-1 by ring, show y+1-x-n = y-x-n+1 by ring,
      show y+1-(x+1)-n = y-x-n by ring]
  ring

theorem unit_above_left {x y n : ℝ} (h : y-x-n ≤ -1) :
    corners (above n) x (x+1) y (y+1) = 0 := by
  rw [unit_above]
  unfold ramp
  rw [max_eq_left (by linarith : y-x-n+1 ≤ 0), max_eq_left (by linarith : y-x-n ≤ 0),
      max_eq_left (by linarith : y-x-n-1 ≤ 0)]
  norm_num

theorem unit_above_right {x y n : ℝ} (h : 1 ≤ y-x-n) :
    corners (above n) x (x+1) y (y+1) = 1 := by
  rw [unit_above]
  unfold ramp
  rw [max_eq_right (by linarith : 0 ≤ y-x-n+1), max_eq_right (by linarith : 0 ≤ y-x-n),
      max_eq_right (by linarith : 0 ≤ y-x-n-1)]
  ring

theorem unit_above_mid {x y n : ℝ} (h : y-x-n = 0) :
    corners (above n) x (x+1) y (y+1) = 1/2 := by
  rw [unit_above, h]
  unfold ramp
  norm_num

/-- Each unit target square contributes to exactly two adjacent bins,
each with weight one half. -/
theorem unit_bin (i j n : ℤ) :
    corners (binKernel n) i (i+1) j (j+1) =
      if j-i = n ∨ j-i = n+1 then (1:ℝ)/2 else 0 := by
  have he : corners (binKernel n) i (i+1) j (j+1) =
      corners (above n) i (i+1) j (j+1) -
      corners (above ((n:ℝ)+1)) i (i+1) j (j+1) := by
    unfold corners binKernel
    ring
  rw [he]
  split
  · rename_i h
    rcases h with h | h
    · have h' : (j:ℝ)-i = n := by exact_mod_cast h
      rw [unit_above_mid (by linarith), unit_above_left (by linarith)]
      ring
    · have h' : (j:ℝ)-i = n+1 := by exact_mod_cast h
      rw [unit_above_right (by linarith), unit_above_mid (by linarith)]
      ring
  · rename_i h
    rcases (show j-i ≤ n-1 ∨ n+2 ≤ j-i by omega) with h' | h'
    · have h'' : (j:ℝ)-i ≤ n-1 := by exact_mod_cast h'
      rw [unit_above_left (by linarith), unit_above_left (by linarith)]
      ring
    · have h'' : (n:ℝ)+2 ≤ (j:ℝ)-i := by exact_mod_cast h'
      rw [unit_above_right (by linarith), unit_above_right (by linarith)]
      ring

/-! ## Packing the images of one slice -/

/-- Disjoint intervals in a common bounding interval fit inside its length.
The intervals may touch and some may have zero length. -/
theorem pack {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    {L U : ℝ} (h : L ≤ U)
    (bounds : ∀ i ∈ s, L ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ U)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    (∑ i ∈ s, (hi i - lo i)) ≤ U-L := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · rw [he, sum_empty]
      exact sub_nonneg.mpr h
    obtain ⟨i,hi₀,hmin⟩ := s.exists_min_image hi hn
    have hh := bounds i hi₀
    rw [← add_sum_erase _ _ hi₀]
    have hd : ∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k → hi j ≤ lo k ∨ hi k ≤ lo j :=
      fun j hj k hk => disj j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    by_cases hz : lo i = hi i
    · have hrest := ih (s.erase i) (erase_ssubset hi₀) h (fun j hj => bounds j (mem_of_mem_erase hj)) hd
      rw [hz, sub_self, zero_add]
      exact hrest
    · have hp : ∀ j ∈ s.erase i, hi i ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ U := by
        intro j hj
        have hjs := mem_of_mem_erase hj
        refine ⟨?_,(bounds j hjs).2⟩
        rcases disj i hi₀ j hjs (Ne.symm (mem_erase.mp hj).1) with he|he
        · exact he
        · have hj₁ := hmin j hjs
          exact False.elim (hz (le_antisymm hh.2.1 (hj₁.trans he)))
      have hrest := ih (s.erase i) (erase_ssubset hi₀) hh.2.2 hp hd
      linarith only [hrest, hh.1]

/-- Target separation on the source slice x+y=s. -/
def difference (u : ℝ → ℝ) (s x : ℝ) := u (s-x) - u x

theorem difference_anti {u : ℝ → ℝ} (hu : Monotone u) (s : ℝ) :
    Antitone (difference u s) := by
  intro x y h
  exact sub_le_sub (hu (by linarith : s-y ≤ s-x)) (hu h)

/-- The image length of a piece on which the coordinate maps are affine. -/
theorem difference_length {u : ℝ → ℝ} {a b c d s x y : ℝ}
    (hx : u x = affine a c x) (hy : u y = affine a c y)
    (hx' : u (s-x) = affine b d (s-x)) (hy' : u (s-y) = affine b d (s-y)) :
    difference u s x - difference u s y = (a+b)*(y-x) := by
  unfold difference
  rw [hx,hy,hx',hy']
  unfold affine
  ring

/-- On one signed separation bin, the sum of slice lengths times the
combined slopes is at most one. Empty pieces have no obligations. -/
theorem slice_packing {ι : Type*} (p : Finset ι) (x y A : ι → ℝ)
    (u : ℝ → ℝ) (hu : Monotone u) (s n : ℝ)
    (hin : ∀ i ∈ p, x i < y i →
      n ≤ difference u s (y i) ∧ difference u s (x i) ≤ n+1)
    (hlen : ∀ i ∈ p, x i < y i →
      difference u s (x i) - difference u s (y i) = A i * (y i - x i))
    (hdis : ∀ i ∈ p, x i < y i → ∀ j ∈ p, x j < y j → i ≠ j →
      y i ≤ x j ∨ y j ≤ x i) :
    (∑ i ∈ p, A i * ramp (y i - x i)) ≤ 1 := by
  classical
  let active := p.filter fun i => x i < y i
  have hd := difference_anti hu s
  have he : (∑ i ∈ p, A i * ramp (y i - x i)) =
      ∑ i ∈ active, (difference u s (x i) - difference u s (y i)) := by
    unfold active
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    unfold ramp
    split
    · rename_i h
      rw [max_eq_right (sub_nonneg.mpr h.le), hlen i hi h]
    · rename_i h
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
  rw [he, show (1:ℝ) = n+1-n by ring]
  refine pack active (fun i => difference u s (y i)) (fun i => difference u s (x i))
    (by linarith) ?_ ?_
  · intro i hi
    obtain ⟨hp,hq⟩ := mem_filter.mp hi
    exact ⟨(hin i hp hq).1, hd hq.le, (hin i hp hq).2⟩
  · intro i hi j hj hij
    obtain ⟨hp,hq⟩ := mem_filter.mp hi
    obtain ⟨hr,ht⟩ := mem_filter.mp hj
    rcases hdis i hp hq j hr ht hij with h|h
    · exact Or.inr (hd h)
    · exact Or.inl (hd h)

/-- Passing a pointwise length bound through a finite quadrature rule of
total weight one, such as a trapezoid sum on a partition of a unit strip. -/
theorem area_packing {ι κ : Type*} (p : Finset ι) (t : Finset κ)
    (A area : ι → ℝ) (q : κ → ℝ) (length : κ → ι → ℝ)
    (hq : ∀ j ∈ t, 0 ≤ q j) (hq₁ : ∑ j ∈ t, q j = 1)
    (ha : ∀ i ∈ p, area i = ∑ j ∈ t, q j * length j i)
    (hc : ∀ j ∈ t, (∑ i ∈ p, A i * length j i) ≤ 1) :
    (∑ i ∈ p, A i * area i) ≤ 1 := by
  calc
    _ = ∑ i ∈ p, ∑ j ∈ t, q j * (A i * length j i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [ha i hi, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ t, q j * ∑ i ∈ p, A i * length j i := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j ∈ t, q j := sum_le_sum fun j hj =>
      (mul_le_mul_of_nonneg_left (hc j hj) (hq j hj)).trans_eq (mul_one _)
    _ = 1 := hq₁

/-- Both signs of every separation contribute at most one cubic moment
in aggregate. The indices of the tiles include the bin and its sign. -/
theorem separation_bound {ι : Type*} (s : Finset ι) (w : ι → Tile)
    (M : ℕ) (T : ℕ → ℝ) (label : ι → ℕ)
    (hr : ∀ i ∈ s, label i < M)
    (ht : ∀ i ∈ s, (w i).shift = T (label i+1))
    (hn : ∀ n : ℕ, 0 ≤ T n)
    (hpack : ∀ n < M, (∑ i ∈ s.filter (fun i => label i = n),
      ((w i).slope₁ + (w i).slope₂) * (w i).area) ≤ 2) :
    (∑ i ∈ s, (w i).separation) ≤ ∑ n ∈ range M, T (n+1) ^ 3 := by
  classical
  have hf : ∀ i ∈ s, label i ∈ range M := fun i hi => mem_range.mpr (hr i hi)
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_le_sum fun n hn' => ?_
  calc
    _ = (∑ i ∈ s.filter (fun i => label i = n),
          ((w i).slope₁ + (w i).slope₂) * (w i).area) * (T (n+1) ^ 3 / 2) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hp,h⟩ := mem_filter.mp hi
      unfold Tile.separation
      rw [ht i hp, h]
      ring
    _ ≤ 2 * (T (n+1) ^ 3 / 2) :=
      mul_le_mul_of_nonneg_right (hpack n (mem_range.mp hn'))
        (div_nonneg (pow_nonneg (hn _) _) (by norm_num))
    _ = _ := by ring

/-! ## Aggregating by source and target cells -/

/-- Ordered pairs of unit cells. -/
def cells (N : ℕ) := range N ×ˢ range N

/-- Twice the area in the unit square of the strip k ≤ x+y ≤ k+1,
multiplied by the product of the squared reference weights. -/
def referenceCost (N : ℕ) (G : ℕ → ℝ) (k : ℕ) :=
  ∑ p ∈ cells N, if p.1+p.2 = k ∨ p.1+p.2+1 = k
    then G p.1 ^ 2 * G p.2 ^ 2 else 0

/-- The area in a source cell is half in either of its incident strips. -/
theorem reference_bound {ι : Type*} (s : Finset ι) (w : ι → Tile)
    (N k : ℕ) (G : ℕ → ℝ) (src : ι → ℕ × ℕ)
    {Q : ℝ} (hQ : 0 < Q) (hc : ∀ i ∈ s, src i ∈ cells N)
    (hw : ∀ i ∈ s, (w i).source₁ = G (src i).1 / Q ∧
                    (w i).source₂ = G (src i).2 / Q)
    (ha : ∀ p ∈ cells N, (∑ i ∈ s.filter (fun i => src i = p), (w i).area) =
      if p.1+p.2 = k ∨ p.1+p.2+1 = k then (1:ℝ)/2 else 0) :
    2 * Q ^ 4 * (∑ i ∈ s, (w i).reference) = referenceCost N G k := by
  classical
  rw [← sum_fiberwise_of_maps_to hc, referenceCost, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hcell : (∑ i ∈ s.filter (fun i => src i = p), (w i).reference) =
      (∑ i ∈ s.filter (fun i => src i = p), (w i).area) *
        (G p.1 / Q * (G p.2 / Q)) ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    rw [Tile.reference, (hw i hs).1, (hw i hs).2, he]
  rw [hcell, ha p hp]
  split
  · field_simp
  · ring

/-- Autocorrelation of a sequence restricted to the indicated unit cells. -/
def corr (M : ℕ) (Z : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ cells M, if p.1 + n = p.2 then Z p.1 * Z p.2 else 0

def halfCell (i j n : ℕ) : ℝ := if i+n=j ∨ i+n+1=j then 1/2 else 0

theorem halfCell_eq (i j n : ℕ) :
    halfCell i j n = corners (binKernel (n:ℝ)) i (i+1) j (j+1) := by
  have h := unit_bin i j n
  push_cast at h
  rw [h, halfCell]
  split <;> split <;> first | rfl | omega

/-- Nonnegative-lag autocorrelations are exactly the cell sums that occur
in the area computation. -/
theorem half_sum (M : ℕ) (Z : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ cells M, halfCell p.1 p.2 n * Z p.1 * Z p.2) =
      (corr M Z n + corr M Z (n+1)) / 2 := by
  unfold corr
  rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  unfold halfCell
  split_ifs <;> first | omega | ring

theorem both_sum (M : ℕ) (Z : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ cells M, (halfCell p.1 p.2 n + halfCell p.2 p.1 n) * Z p.1 * Z p.2) =
      corr M Z n + corr M Z (n+1) := by
  have he : (∑ p ∈ cells M, halfCell p.2 p.1 n * Z p.1 * Z p.2) =
      ∑ p ∈ cells M, halfCell p.1 p.2 n * Z p.1 * Z p.2 := by
    rw [cells, sum_product, sum_product, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [add_mul, sum_add_distrib]
  rw [he, half_sum]
  ring

/-- A target label records its two unit cells and the unsigned bin,
with index zero referring to the two bins next to zero. -/
abbrev Label := (ℕ × ℕ) × ℕ

def labels (M : ℕ) := cells M ×ˢ range M

def mass (w : Tile) := w.area * w.slope₁ * w.slope₂

theorem transported_sum {κ ι : Type*} (t : Finset κ) (s : Finset ι)
    (w : κ → ι → Tile) (M : ℕ) (Z : ℕ → ℝ) (tag : ι → Label)
    (hc : ∀ i ∈ s, tag i ∈ labels M)
    (hw : ∀ k ∈ t, ∀ i ∈ s, (w k i).target₁ = Z (tag i).1.1 ∧
      (w k i).target₂ = Z (tag i).1.2 ∧ (w k i).shift = corr M Z ((tag i).2+1))
    (ha : ∀ p ∈ labels M, (∑ k ∈ t, ∑ i ∈ s.filter (fun i => tag i = p), mass (w k i)) =
      halfCell p.1.1 p.1.2 p.2 + halfCell p.1.2 p.1.1 p.2) :
    (∑ k ∈ t, ∑ i ∈ s, (w k i).transported) =
      ∑ n ∈ range M, (corr M Z n + corr M Z (n+1)) * corr M Z (n+1) ^ 2 := by
  classical
  have hg (k : κ) : (∑ i ∈ s, (w k i).transported) =
      ∑ p ∈ labels M, ∑ i ∈ s.filter (fun i => tag i = p), (w k i).transported :=
    (sum_fiberwise_of_maps_to hc _).symm
  simp_rw [hg]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ labels M, (halfCell p.1.1 p.1.2 p.2 + halfCell p.1.2 p.1.1 p.2) *
         Z p.1.1 * Z p.1.2 * corr M Z (p.2+1) ^ 2 := by
      refine sum_congr rfl fun p hp => ?_
      rw [← ha p hp]
      simp only [sum_mul]
      refine sum_congr rfl fun k hk => sum_congr rfl fun i hi => ?_
      obtain ⟨hs,he⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂,h₃⟩ := hw k hk i hs
      rw [Tile.transported, h₁, h₂, h₃, he, mass]
      ring
    _ = _ := by
      rw [labels, sum_product, sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← both_sum M Z n, sum_mul]

/-- The finite three-halves mass, with a square root instead of a real exponent. -/
def normMass (M : ℕ) (Z : ℕ → ℝ) :=
  ∑ i ∈ range M, Z i * Real.sqrt (Z i)

/-- A slope carrying the normalized target density gives the cubed identity. -/
theorem carries_of_slopes {w : Tile} {R : ℝ} (hR : 0 < R)
    (h₁ : w.source₁ = w.slope₁ * (w.target₁ * Real.sqrt w.target₁ / R))
    (h₂ : w.source₂ = w.slope₂ * (w.target₂ * Real.sqrt w.target₂ / R)) :
    w.Carries R := by
  constructor
  · rw [h₁, mul_pow, div_pow, mul_pow, Real.sq_sqrt w.target₁_nn]
    field_simp
  · rw [h₂, mul_pow, div_pow, mul_pow, Real.sq_sqrt w.target₂_nn]
    field_simp

/-- Geometric input for a finite set of transport tiles. A tile has the
same source cell and target label in all strips, with zero area in strips
where it is absent. The bounds involve only lengths, areas, and densities. -/
structure Design {ι : Type*} (s : Finset ι) (M N : ℕ) (Z G : ℕ → ℝ) (Q : ℝ) where
  w : ℕ → ι → Tile
  src : ι → ℕ × ℕ
  tag : ι → Label
  hsrc : ∀ i ∈ s, src i ∈ cells N
  htag : ∀ i ∈ s, tag i ∈ labels M
  source : ∀ k ∈ range (2*N), ∀ i ∈ s, (w k i).source₁ = G (src i).1 / Q ∧
                   (w k i).source₂ = G (src i).2 / Q
  target : ∀ k ∈ range (2*N), ∀ i ∈ s, (w k i).target₁ = Z (tag i).1.1 ∧
      (w k i).target₂ = Z (tag i).1.2 ∧ (w k i).shift = corr M Z ((tag i).2+1)
  carries : ∀ k ∈ range (2*N), ∀ i ∈ s, (w k i).Carries (normMass M Z)
  sourceAreas : ∀ k ∈ range (2*N), ∀ p ∈ cells N,
      (∑ i ∈ s.filter (fun i => src i = p), (w k i).area) =
      if p.1+p.2 = k ∨ p.1+p.2+1 = k then (1:ℝ)/2 else 0
  targetAreas : ∀ p ∈ labels M, (∑ k ∈ range (2*N),
      ∑ i ∈ s.filter (fun i => tag i = p), mass (w k i)) =
      halfCell p.1.1 p.1.2 p.2 + halfCell p.1.2 p.1.1 p.2
  packing : ∀ k ∈ range (2*N), ∀ n < M, (∑ i ∈ s.filter (fun i => (tag i).2 = n),
      ((w k i).slope₁ + (w k i).slope₂) * (w k i).area) ≤ 2

/-- An arithmetic criterion for the positive-shift inequality with the
rational coefficient 324761/1000000. Neither a sharp continuous Young
inequality nor any bound for the shift sum is a premise. The finite
transport design and reference-number checks remain explicit inputs. -/
theorem shifts_of_design {ι : Type*} {s : Finset ι} {M N : ℕ}
    {Z G : ℕ → ℝ} {Q : ℝ} (design : Design s M N Z G Q)
    (hZ : ∀ i : ℕ, 0 ≤ Z i) (hdec : ∀ n < M, corr M Z (n+1) ≤ corr M Z n)
    (D : ℕ → ℝ) (hD : ∀ k ∈ range (2*N), 0 ≤ D k)
    (hQ : 0 < Q)
    (hcube : ∀ k ∈ range (2*N), referenceCost N G k ≤ D k ^ 3)
    (hbound : 1000000 * (∑ k ∈ range (2*N), D k) ^ 3 ≤ 324761 * 16 * Q ^ 4) :
    (∑ n ∈ range M, corr M Z (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * normMass M Z ^ 4 := by
  have hn (n : ℕ) : 0 ≤ corr M Z n := by
    refine sum_nonneg fun p _ => ?_
    split
    · exact mul_nonneg (hZ _) (hZ _)
    · exact le_rfl
  refine positive_shifts_of_tiles (range (2*N)) (fun _ => s) design.w D M (corr M Z)
    hQ hn hdec hD hbound design.carries ?_ ?_ ?_
  · intro k hk
    rw [reference_bound s (design.w k) N k G design.src hQ design.hsrc
      (design.source k hk) (design.sourceAreas k hk)]
    exact hcube k hk
  · intro k hk
    exact separation_bound s (design.w k) M (corr M Z) (fun i => (design.tag i).2)
      (fun i hi => mem_range.mp (mem_product.mp (design.htag i hi)).2)
      (fun i hi => (design.target k hk i hi).2.2) hn (design.packing k hk)
  · exact transported_sum _ s design.w M Z design.tag design.htag design.target design.targetAreas

/-! ## Packing the reference convolution in a single natural number

The coefficient tested for strip k is the sum of two adjacent coefficients
of the square of a polynomial. Encode this square at a sufficiently large
integer base. The following lemmas establish extraction of its digits
without any assumption that the product was computed by a trusted routine.
-/

def packNat (N B : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, f i * B ^ i

def stripDigit (N : ℕ) (G : ℕ → ℕ) (k : ℕ) :=
  ∑ p ∈ cells N, if p.1+p.2 = k ∨ p.1+p.2+1 = k
    then G p.1 ^ 2 * G p.2 ^ 2 else 0

def encoded (N B : ℕ) (G : ℕ → ℕ) :=
  packNat N B (fun i => G i ^ 2) ^ 2 * (B+1)

theorem packNat_succ (N B : ℕ) (f : ℕ → ℕ) :
    packNat (N+1) B f = f 0 + B * packNat N B (fun i => f (i+1)) := by
  unfold packNat
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem packNat_digit {N B k : ℕ} (f : ℕ → ℕ) (hk : k < N)
    (h : ∀ i < N, f i < B) :
    (packNat N B f / B ^ k) % B = f k := by
  induction N generalizing k f with
  | zero => omega
  | succ N ih =>
    have h₀ := h 0 (Nat.zero_lt_succ N)
    have hB := Nat.zero_lt_of_lt h₀
    rw [packNat_succ]
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt h₀, zero_add]
      exact ih (fun i => f (i+1)) (by omega) (fun i hi => h (i+1) (by omega))

theorem packNat_stripDigit (N B : ℕ) (G : ℕ → ℕ) :
    packNat (2*N) B (stripDigit N G) = encoded N B G := by
  unfold packNat stripDigit
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ cells N, (G p.1 ^ 2 * B ^ p.1) * (G p.2 ^ 2 * B ^ p.2) * (B+1) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      rw [mem_range] at hl hr
      have h₀ : p.1+p.2 ∈ range (2*N) := mem_range.mpr (by omega)
      have h₁ : p.1+p.2+1 ∈ range (2*N) := mem_range.mpr (by omega)
      have he (k : ℕ) :
          (if p.1+p.2 = k ∨ p.1+p.2+1 = k then G p.1 ^ 2 * G p.2 ^ 2 else 0) * B ^ k =
          (if p.1+p.2 = k then G p.1 ^ 2 * G p.2 ^ 2 * B ^ k else 0) +
          (if p.1+p.2+1 = k then G p.1 ^ 2 * G p.2 ^ 2 * B ^ k else 0) := by
        split_ifs <;> omega
      rw [sum_congr rfl (fun k _ => he k), sum_add_distrib, sum_ite_eq, sum_ite_eq,
          if_pos h₀, if_pos h₁, pow_succ, pow_add]
      ring
    _ = _ := by
      rw [cells, sum_product]
      unfold encoded packNat
      rw [sq]
      simp only [sum_mul, mul_sum]
      rw [sum_comm]

theorem stripDigit_bound {N M : ℕ} (G : ℕ → ℕ) (hG : ∀ i < N, G i ≤ M) (k : ℕ) :
    stripDigit N G k ≤ N*N*M^4 := by
  calc
    _ ≤ ∑ _p ∈ cells N, M ^ 4 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      split
      · exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (hG _ (mem_range.mp hl)) 2)
          (Nat.pow_le_pow_left (hG _ (mem_range.mp hr)) 2)) (by rw [← pow_add])
      · exact Nat.zero_le _
    _ = _ := by rw [sum_const, cells, card_product, card_range, smul_eq_mul]

theorem referenceCost_encoded {N M B k : ℕ} (G : ℕ → ℕ)
    (hk : k ∈ range (2*N)) (hG : ∀ i < N, G i ≤ M) (hB : N*N*M^4 < B) :
    referenceCost N (fun i => G i) k = ↑((encoded N B G / B ^ k) % B) := by
  rw [← packNat_stripDigit,
    packNat_digit (stripDigit N G) (mem_range.mp hk)
      (fun i _ => lt_of_le_of_lt (stripDigit_bound G hG i) hB)]
  unfold referenceCost stripDigit
  push_cast
  rfl

/-- Only packed integer comparisons and a geometric transport design
are required for the positive-shift bound in this version. -/
theorem shifts_of_packed {ι : Type*} {s : Finset ι} {M N B H : ℕ}
    {Z : ℕ → ℝ} (G D : ℕ → ℕ)
    (design : Design s M N Z (fun i => G i) (↑(∑ i ∈ range N, G i)))
    (hZ : ∀ i : ℕ, 0 ≤ Z i) (hdec : ∀ n < M, corr M Z (n+1) ≤ corr M Z n)
    (hG : ∀ i < N, G i ≤ H) (hB : N*N*H^4 < B)
    (hQ : 0 < ∑ i ∈ range N, G i)
    (hcube : ∀ k ∈ range (2*N), (encoded N B G / B ^ k) % B ≤ D k ^ 3)
    (hbound : 1000000 * (∑ k ∈ range (2*N), D k) ^ 3 ≤
      324761 * 16 * (∑ i ∈ range N, G i) ^ 4) :
    (∑ n ∈ range M, corr M Z (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * normMass M Z ^ 4 := by
  refine shifts_of_design design hZ hdec (fun i => D i) (fun i _ => Nat.cast_nonneg _)
    (by exact_mod_cast hQ) ?_ ?_
  · intro k hk
    rw [referenceCost_encoded G hk hG hB]
    exact_mod_cast hcube k hk
  · exact_mod_cast hbound

end Peng.Ramps
end

-- Majorization.lean
/-!
# From finite weak majorization to cubes

Comparing the sums above every threshold suffices. We prove this algebraically
by removing a smallest entry of the first family and subtracting its value
from both families, truncating at zero. The tangent lines to the square and
cube at that value give the terms needed to undo the subtraction.
-/

namespace Peng
open Finset

/-- A comparison for each subset controls all nonnegative excess sums.
The comparison subset can be smaller, and its indices can have a different type. -/
theorem excess_le_of_majorization {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ)
    (h : ∀ T ⊆ S, ∃ U ⊆ R, U.card ≤ T.card ∧ (∑ i ∈ T, f i) ≤ ∑ j ∈ U, g j)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ i ∈ S, max (f i - c) 0) ≤ ∑ j ∈ R, max (g j - c) 0 := by
  let T := S.filter fun i => c < f i
  obtain ⟨U, hU, hcard, hsum⟩ := h T (filter_subset _ _)
  calc
    _ = ∑ i ∈ T, (f i - c) := by
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · exact max_eq_left (sub_nonneg.mpr hi.le)
      · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
    _ = (∑ i ∈ T, f i) - T.card * c := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (∑ j ∈ U, g j) - U.card * c :=
      sub_le_sub hsum (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc)
    _ = ∑ j ∈ U, (g j - c) := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ U, max (g j - c) 0 := sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => le_max_right _ _

private lemma shift_excess (a x c : ℝ) (hc : 0 ≤ c) :
    max (max (x - a) 0 - c) 0 = max (x - (a + c)) 0 := by
  rcases le_total a x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), sub_add_eq_sub_sub]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (by linarith : 0 - c ≤ 0),
        max_eq_right (by linarith : x - (a + c) ≤ 0)]

private lemma sq_excess_eq {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    x ^ 2 = max (x - a) 0 ^ 2 + 2 * a * max (x - a / 2) 0 := by
  rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (by linarith : 0 ≤ x - a / 2)]
  ring

private lemma sq_excess_le {a x : ℝ} (ha : 0 ≤ a) :
    max (x - a) 0 ^ 2 + 2 * a * max (x - a / 2) 0 ≤ x ^ 2 := by
  rcases le_total a x with hx | hx
  · exact (sq_excess_eq ha hx).ge
  rw [max_eq_right (sub_nonpos.mpr hx)]
  rcases le_total (a / 2) x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (x - a)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simpa using sq_nonneg x

private lemma cube_excess_eq {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    x ^ 3 = max (x - a) 0 ^ 3 + 3 * a * max (x - a) 0 ^ 2 +
      3 * a ^ 2 * max (x - 2 * a / 3) 0 := by
  rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (by linarith : 0 ≤ x - 2 * a / 3)]
  ring

private lemma cube_excess_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    max (x - a) 0 ^ 3 + 3 * a * max (x - a) 0 ^ 2 +
      3 * a ^ 2 * max (x - 2 * a / 3) 0 ≤ x ^ 3 := by
  rcases le_total a x with h | h
  · exact (cube_excess_eq ha h).ge
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total (2 * a / 3) x with ht | ht
  · rw [max_eq_left (sub_nonneg.mpr ht)]
    have hp : 0 ≤ (x - a) ^ 2 * (x + 2 * a) := mul_nonneg (sq_nonneg _) (by positivity)
    linarith only [hp]
  · rw [max_eq_right (sub_nonpos.mpr ht)]
    simpa using pow_nonneg hx 3

/-- The two moments are proved together because the expansion of a shifted
cube uses the second moment of the shifted family. -/
theorem sq_cube_le_of_excess {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ j ∈ R, 0 ≤ g j)
    (h : ∀ c : ℝ, 0 ≤ c → (∑ i ∈ S, max (f i - c) 0) ≤ ∑ j ∈ R, max (g j - c) 0) :
    (∑ i ∈ S, f i ^ 2) ≤ (∑ j ∈ R, g j ^ 2) ∧
    (∑ i ∈ S, f i ^ 3) ≤ (∑ j ∈ R, g j ^ 3) := by
  classical
  induction S using Finset.eraseInduction generalizing f g with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with hs | hs
    · subst S
      simp only [sum_empty]
      exact ⟨sum_nonneg fun _ _ => sq_nonneg _, sum_nonneg fun j hj => pow_nonneg (hg j hj) _⟩
    obtain ⟨k, hk, hmin⟩ := S.exists_min_image f hs
    let a := f k
    have ha : 0 ≤ a := hf k hk
    have hshift (c : ℝ) (hc : 0 ≤ c) :
        (∑ i ∈ S.erase k, max (max (f i - a) 0 - c) 0) ≤
          ∑ j ∈ R, max (max (g j - a) 0 - c) 0 := by
      simp_rw [shift_excess _ _ _ hc]
      refine le_trans ?_ (h (a + c) (add_nonneg ha hc))
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => le_max_right _ _
    obtain ⟨h₂, h₃⟩ := ih k hk (fun i => max (f i - a) 0) (fun j => max (g j - a) 0)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) hshift
    have restore (n : ℕ) (hn : n ≠ 0) :
        (∑ i ∈ S.erase k, max (f i - a) 0 ^ n) = ∑ i ∈ S, max (f i - a) 0 ^ n := by
      simpa [a, hn] using S.sum_erase_add (fun i => max (f i - a) 0 ^ n) hk
    rw [restore 2 (by decide)] at h₂
    rw [restore 3 (by decide)] at h₃
    constructor
    · calc
        _ = ∑ i ∈ S, (max (f i - a) 0 ^ 2 + 2 * a * max (f i - a / 2) 0) :=
          sum_congr rfl fun i hi => sq_excess_eq ha (hmin i hi)
        _ ≤ ∑ j ∈ R, (max (g j - a) 0 ^ 2 + 2 * a * max (g j - a / 2) 0) := by
          simp only [sum_add_distrib, ← mul_sum]
          exact add_le_add h₂ (mul_le_mul_of_nonneg_left (h (a / 2) (by positivity)) (by positivity))
        _ ≤ _ := sum_le_sum fun _ _ => sq_excess_le ha
    · calc
        _ = ∑ i ∈ S, (max (f i - a) 0 ^ 3 + 3 * a * max (f i - a) 0 ^ 2 +
            3 * a ^ 2 * max (f i - 2 * a / 3) 0) :=
          sum_congr rfl fun i hi => cube_excess_eq ha (hmin i hi)
        _ ≤ ∑ j ∈ R, (max (g j - a) 0 ^ 3 + 3 * a * max (g j - a) 0 ^ 2 +
            3 * a ^ 2 * max (g j - 2 * a / 3) 0) := by
          simp only [sum_add_distrib, ← mul_sum]
          exact add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
            (mul_le_mul_of_nonneg_left (h (2 * a / 3) (by positivity)) (by positivity))
        _ ≤ _ := sum_le_sum fun j hj => cube_excess_le ha (hg j hj)

/-- Finite weak majorization implies the comparison of sums of cubes. -/
theorem cube_le_of_majorization {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ j ∈ R, 0 ≤ g j)
    (h : ∀ T ⊆ S, ∃ U ⊆ R, U.card ≤ T.card ∧ (∑ i ∈ T, f i) ≤ ∑ j ∈ U, g j) :
    (∑ i ∈ S, f i ^ 3) ≤ ∑ j ∈ R, g j ^ 3 :=
  (sq_cube_le_of_excess S R f g hf hg (excess_le_of_majorization S R f g h)).2

end Peng

-- Positive.lean
/-!
# From signed shifts to positive shifts

For a finite set of positive shifts, include both signs and zero. Evenness
doubles its sum, while the central terms cancel in the comparison. Applying
this to every subset gives the weak majorization needed for cubes.
-/

namespace Peng
open Finset

/-- Reindexing by a translation shows that the autocorrelation is even. -/
theorem autocorr_neg (Z : ℤ → ℝ) (n : ℤ) : autocorr Z (-n) = autocorr Z n := by
  calc
    _ = ∑ᶠ i, Z (i + -n) * Z ((i + -n) + n) := by
      refine finsum_congr fun i => ?_
      rw [add_assoc, neg_add_cancel, add_zero, mul_comm]
    _ = _ := finsum_comp_equiv (Equiv.addRight (-n)) (f := fun i => Z i * Z (i + n))

private def signedShifts (T : Finset ℤ) : Finset ℤ :=
  insert 0 (T ∪ T.image (fun n => -n))

private theorem signedShifts_spec (F : ℤ → ℝ) (he : ∀ n, F (-n) = F n)
    (T : Finset ℤ) (hp : ∀ n ∈ T, 0 < n) :
    (signedShifts T).card = 2 * T.card + 1 ∧
    (∑ n ∈ signedShifts T, F n) = F 0 + 2 * ∑ n ∈ T, F n := by
  have hi : Function.Injective (fun n : ℤ => -n) := neg_injective
  have hd : Disjoint T (T.image fun n => -n) := by
    refine disjoint_left.mpr fun n hn hi' => ?_
    obtain ⟨m, hm, heq⟩ := mem_image.mp hi'
    have hm' := hp m hm
    have hn' := hp n hn
    omega
  have h0 : (0 : ℤ) ∉ T ∪ T.image (fun n => -n) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact lt_irrefl 0 (hp 0 h)
    · obtain ⟨m, hm, heq⟩ := mem_image.mp h
      have hm' := hp m hm
      omega
  unfold signedShifts
  constructor
  · rw [card_insert_of_notMem h0, card_union_of_disjoint hd, card_image_of_injective T hi]
    omega
  · rw [sum_insert h0, sum_union hd, sum_image hi.injOn]
    simp only [he, two_mul]

private theorem signedShifts_Icc (k : ℕ) :
    signedShifts (Icc 1 (k : ℤ)) = Icc (-(k : ℤ)) (k : ℤ) := by
  ext n
  simp only [signedShifts, mem_insert, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (h | ⟨h₁, h₂⟩ | ⟨m, ⟨h₁, h₂⟩, he⟩) <;> omega
  · intro hn
    rcases lt_trichotomy n 0 with h | h | h
    · exact Or.inr (Or.inr ⟨-n, by omega, by omega⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))

/-- The comparison on odd signed sets gives the linear comparison on every
positive set. No monotonicity of the second family is required. -/
theorem positive_sum_le_of_signed {F G : ℤ → ℝ}
    (hF : ∀ n, F (-n) = F n) (hG : ∀ n, G (-n) = G n) (h0 : F 0 = G 0)
    (hcmp : ∀ (k : ℕ) (U : Finset ℤ), U.card = 2 * k + 1 →
      (∑ n ∈ U, F n) ≤ ∑ n ∈ Icc (-(k : ℤ)) (k : ℤ), G n)
    (T : Finset ℤ) (hp : ∀ n ∈ T, 0 < n) :
    (∑ n ∈ T, F n) ≤ ∑ n ∈ Icc 1 (T.card : ℤ), G n := by
  obtain ⟨hc, hsum⟩ := signedShifts_spec F hF T hp
  have hr := (signedShifts_spec G hG (Icc 1 (T.card : ℤ))
    (fun n hn => by have := (mem_Icc.mp hn).1; omega)).2
  rw [signedShifts_Icc] at hr
  have h := hcmp T.card _ hc
  rw [hsum, hr, h0] at h
  linarith only [h]

/-- Every finite selection of positive autocorrelations has cubic sum bounded
by the equally long initial segment of the rearranged autocorrelation. -/
theorem autocorr_positive_cube_le {Z Zstar : ℤ → ℝ}
    (hZ : ∀ i, 0 ≤ Z i) (hZstar : ∀ i, 0 ≤ Zstar i)
    (h0 : autocorr Z 0 = autocorr Zstar 0)
    (hcmp : ∀ (k : ℕ) (U : Finset ℤ), U.card = 2 * k + 1 →
      (∑ n ∈ U, autocorr Z n) ≤ ∑ n ∈ Icc (-(k : ℤ)) (k : ℤ), autocorr Zstar n)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, autocorr Z n ^ 3) ≤ ∑ n ∈ Icc 1 (S.card : ℤ), autocorr Zstar n ^ 3 := by
  refine cube_le_of_majorization S (Icc 1 (S.card : ℤ)) (autocorr Z) (autocorr Zstar) ?_ ?_ ?_
  · exact fun n _ => finsum_nonneg fun i => mul_nonneg (hZ i) (hZ (i + n))
  · exact fun n _ => finsum_nonneg fun i => mul_nonneg (hZstar i) (hZstar (i + n))
  intro T hT
  refine ⟨Icc 1 (T.card : ℤ), ?_, ?_, ?_⟩
  · intro n hn
    have hc := card_le_card hT
    rw [mem_Icc] at hn ⊢
    omega
  · rw [Int.card_Icc]
    omega
  · exact positive_sum_le_of_signed (autocorr_neg Z) (autocorr_neg Zstar) h0 hcmp T
      (fun n hn => hS n (hT hn))

end Peng

-- PengCore.lean
/-!
Peng's Problem 3.4. The three definitions are the finite sums of the
Left to Solve statement. No statement placeholder is imported.
-/
noncomputable section

namespace OMA.S_arxiv_2606_27606

/-- `A = ∑_{1 ≤ n ≤ N} xₙ`. -/
def A (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, x n

/-- `E₃ = ∑_{1 ≤ n ≤ N} n³ xₙ²`. -/
def E3 (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3 * x n ^ 2

/-- `C(x) = ∑_{1 ≤ a, b ≤ N} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`. -/
def C (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
    ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) * x a * x b * x (a + b)

end OMA.S_arxiv_2606_27606

namespace Peng
open Finset OMA.S_arxiv_2606_27606

def L : ℝ := 2002927 / 2000000

theorem L_pos : 0 < L := by unfold L; norm_num

def y (x : ℕ → ℝ) (i : ℕ) := (i : ℝ) * x i

def v (x : ℕ → ℝ) (i : ℕ) := (i : ℝ) * Real.sqrt i * x i

def ratio (a b : ℕ) := (b : ℝ) / a

def kernel (a b : ℕ) := ((a : ℝ) + b) * ((a : ℝ)^2 + (a : ℝ)*b + (b : ℝ)^2)

def edge (m h : ℝ → ℝ) (r : ℝ) :=
  Real.sqrt (h r * (m (1+r) - h (1+r)))

def charge (m h : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  edge m h (ratio a b) * x a * v x b * v x (a+b)

def reward (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  W (ratio a b) * y x a * y x b * y x (a+b)

def cost (m : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  m (ratio a b) * x a * (v x b)^2

def cubic (x : ℕ → ℝ) (a b : ℕ) := kernel a b * x a * x b * x (a+b)

theorem v_sq (x : ℕ → ℝ) (n : ℕ) :
    (v x n)^2 = (n : ℝ)^3 * (x n)^2 := by
  unfold v
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem energy (N : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, (v x i)^2 = E3 N x := by simp only [v_sq, E3]

theorem ratio_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 < ratio a b := by
  unfold ratio
  positivity

theorem ratio_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ratio a (a+b) = 1 + ratio a b := by
  unfold ratio
  rw [Nat.cast_add, add_div, div_self (by positivity)]

/-- Reindex the incoming terms of the shift. Based on @dzako's R1.H2 argument. -/
theorem shiftSum (N a : ℕ) (g x : ℕ → ℝ) (cut : ∀ n, N < n → x n = 0) :
    (∑ b ∈ Icc 1 N, g b * x (a+b)^2) =
    ∑ b ∈ Icc 1 N, (if a < b then g (b-a) else 0) * x b^2 := by
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [← sum_filter_of_ne (p := fun b => a+b ≤ N) (s := Icc 1 N)
    (f := fun b => g b * x (a+b)^2) (by
      intro b _ h
      by_contra! h'
      simp [cut _ h'] at h)]
  refine sum_bij' (fun b _ => a+b) (fun b _ => b-a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    simp

def ValidSplit (m h : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → 0 ≤ h r ∧ h r ≤ m r ∧ (r ≤ 1 → h r = m r)

theorem pair_square {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (a b : ℝ) :
    2 * Real.sqrt (u*w) * a * b ≤ u * a^2 + w * b^2 := by
  rw [Real.sqrt_mul hu]
  have z := sq_nonneg (Real.sqrt u * a - Real.sqrt w * b)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hw] at z
  linarith only [z]

theorem shift_charge {m h : ℝ → ℝ} (hsplit : ValidSplit m h)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    {a : ℕ} (ha : 1 ≤ a) :
    2 * (∑ b ∈ Icc 1 N, charge m h x a b) ≤ ∑ b ∈ Icc 1 N, cost m x a b := by
  let g (b : ℕ) := m (ratio a (a+b)) - h (ratio a (a+b))
  have vc : ∀ i, N < i → v x i = 0 := by
    intro i hi
    simp [v, cut i hi]
  calc
    _ ≤ x a * ((∑ b ∈ Icc 1 N, h (ratio a b) * (v x b)^2) +
              ∑ b ∈ Icc 1 N, g b * (v x (a+b))^2) := by
      rw [← sum_add_distrib, mul_sum, mul_sum]
      refine sum_le_sum fun b hb => ?_
      have hp := ratio_pos ha (mem_Icc.mp hb).1
      have z := pair_square (hsplit _ hp).1
        (sub_nonneg.mpr (hsplit (1+ratio a b) (by linarith)).2.1) (v x b) (v x (a+b))
      dsimp [charge, edge, g]
      rw [ratio_add ha]
      linarith only [mul_le_mul_of_nonneg_left z (hx a)]
    _ = _ := by
      rw [shiftSum N a g _ vc, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      unfold cost
      split
      · rename_i hlt
        dsimp only [g]
        rw [Nat.add_sub_of_le hlt.le]
        ring
      · rename_i hle
        have small : ratio a b ≤ 1 := by
          apply (div_le_one (by positivity : 0 < (a:ℝ))).mpr
          exact_mod_cast le_of_not_gt hle
        rw [(hsplit _ (ratio_pos ha (mem_Icc.mp hb).1)).2.2 small]
        ring

end Peng
end

-- Reassembly.lean
/-! The scale normalization and the final finite-sum comparison. -/

noncomputable section
namespace Peng
open Finset OMA.S_arxiv_2606_27606

def scale (r : ℝ) := Real.sqrt (r*(1+r))

def demand (r : ℝ) := (1 + 1/r + 1/r^2) / (L * Real.sqrt (1 + 1/r))

def Coverage (m h W : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → demand r ≤
    edge m h r + (Real.sqrt (1/r)/r) * edge m h (1/r) + W r / scale r

def WindowBound (m W : ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  2 * (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, reward W x a b) +
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, cost m x a b) ≤ 2 * A N x * E3 N x

lemma scale_pos {r : ℝ} (hr : 0 < r) : 0 < scale r := by
  unfold scale
  positivity

lemma scale_eq {r : ℝ} (hr : 0 < r) :
    scale r = r * Real.sqrt (1+1/r) := by
  unfold scale
  rw [show r*(1+r) = r^2*(1+1/r) by field_simp; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]

lemma scale_recip {r : ℝ} (hr : 0 < r) :
    scale r * (Real.sqrt (1/r) / r) = scale (1/r) := by
  rw [scale_eq hr]
  unfold scale
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1/r)]
  field_simp

lemma demand_scale {r : ℝ} (hr : 0 < r) :
    L * scale r * demand r = r + 1 + 1/r := by
  have hp := L_pos
  unfold demand
  rw [scale_eq hr]
  field_simp

lemma rescale {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℕ → ℝ) :
    x a * v x b * v x (a+b) = scale (ratio a b) * (y x a * y x b * y x (a+b)) := by
  have he : ratio a b * (1 + ratio a b) = ((b:ℝ)*(a+b)) / a^2 := by
    unfold ratio
    field_simp
  unfold scale y v
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_add]
  field_simp

lemma rescale_cubic {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℕ → ℝ) :
    cubic x a b = (ratio a b + 1 + 1/ratio a b) * (y x a * y x b * y x (a+b)) := by
  unfold cubic ratio kernel y
  rw [Nat.cast_add]
  field_simp
  ring

lemma cubic_comm (x : ℕ → ℝ) (a b : ℕ) : cubic x a b = cubic x b a := by
  unfold cubic kernel
  rw [Nat.add_comm a b]
  ring

lemma scale_coverage {m h W : ℝ → ℝ} (hc : Coverage m h W)
    {r : ℝ} (hr : 1 ≤ r) :
    r + 1 + 1/r ≤ L*(edge m h r * scale r + edge m h (1/r) * scale (1/r) + W r) := by
  have hp : 0 < r := by linarith
  have hz := scale_pos hp
  rw [← demand_scale hp]
  refine (mul_le_mul_of_nonneg_left (hc r hr) (mul_nonneg L_pos.le hz.le)).trans_eq ?_
  rw [← scale_recip hp, mul_assoc L, mul_add (scale r), mul_div_cancel₀ _ hz.ne']
  ring

lemma reward_nn {W : ℝ → ℝ} (hw : ∀ r, 0 < r → 0 ≤ W r)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ reward W x a b := by
  have hn : ∀ i, 0 ≤ y x i := fun i => mul_nonneg (Nat.cast_nonneg _) (hx i)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw _ (ratio_pos ha hb)) (hn a)) (hn b)) (hn _)

lemma compare_ordered {m h W : ℝ → ℝ} (hc : Coverage m h W)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    cubic x a b ≤ L*(charge m h x a b + charge m h x b a + reward W x a b) := by
  have hb := ha.trans hab
  have hr : 1 ≤ ratio a b := by
    apply (one_le_div (by positivity : 0 < (a:ℝ))).mpr
    exact_mod_cast hab
  have hp : 0 ≤ y x a * y x b * y x (a+b) := by
    unfold y
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx _))
      (mul_nonneg (Nat.cast_nonneg _) (hx _))) (mul_nonneg (Nat.cast_nonneg _) (hx _))
  have hr' : 1 / ratio a b = ratio b a := by
    unfold ratio
    rw [one_div, inv_div]
  have hs := scale_coverage hc hr
  rw [hr'] at hs
  rw [rescale_cubic ha hb, hr']
  refine (mul_le_mul_of_nonneg_right hs hp).trans_eq ?_
  have hcharge (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
      charge m h x i j =
      edge m h (ratio i j) * scale (ratio i j) * (y x i * y x j * y x (i+j)) := by
    unfold charge
    rw [mul_assoc (edge _ _ _) (scale _), ← rescale hi hj x]
    ring
  rw [hcharge a b ha hb, hcharge b a hb ha]
  unfold reward
  rw [Nat.add_comm b a]
  ring

lemma compare_all {m h W : ℝ → ℝ} (hc : Coverage m h W)
    (hw : ∀ r, 0 < r → 0 ≤ W r)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cubic x a b ≤ L*((charge m h x a b + reward W x a b) +
                      (charge m h x b a + reward W x b a)) := by
  rcases le_total a b with hab|hba
  · have z := mul_nonneg L_pos.le (reward_nn hw hx hb ha)
    linarith only [compare_ordered hc hx ha hab, z]
  · have z := mul_nonneg L_pos.le (reward_nn hw hx ha hb)
    rw [cubic_comm x a b]
    linarith only [compare_ordered hc hx hb hba, z]

/-- Assemble the scalar and window estimates at the precise target constant. -/
theorem bound_of_window {m h W : ℝ → ℝ} (split : ValidSplit m h) (hc : Coverage m h W)
    (hw : ∀ r, 0 < r → 0 ≤ W r)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (integrated : WindowBound m W N x) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x := by
  let I := Icc 1 N
  let F (a b : ℕ) := charge m h x a b + reward W x a b
  have h1 : C N x ≤ L * (∑ a ∈ I, ∑ b ∈ I, (F a b + F b a)) := by
    simp only [mul_sum]
    exact sum_le_sum fun a ha => sum_le_sum fun b hb =>
      compare_all hc hw hx (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have h2 : 2 * (∑ a ∈ I, ∑ b ∈ I, charge m h x a b) ≤
      ∑ a ∈ I, ∑ b ∈ I, cost m x a b := by
    rw [mul_sum]
    exact sum_le_sum fun a ha => shift_charge split N x hx cut (mem_Icc.mp ha).1
  have swap : (∑ a ∈ I, ∑ b ∈ I, F b a) = ∑ a ∈ I, ∑ b ∈ I, F a b := sum_comm
  simp only [sum_add_distrib, swap] at h1
  have h3 : (∑ a ∈ I, ∑ b ∈ I, F a b) + (∑ a ∈ I, ∑ b ∈ I, F a b) ≤
      2 * A N x * E3 N x := by
    simp only [F, sum_add_distrib]
    unfold WindowBound at integrated
    dsimp only [I] at h2 ⊢
    linarith only [integrated, h2]
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 L_pos.le).trans_eq ?_)
  unfold L
  ring

end Peng
end

-- Ordinates.lean
/-!
Exact interpolation data for Peng 3.4. The array stores numerators with
common denominator 10^12. Grouping by 64 keeps elaboration costs small.
Source SHA256 c1152a6e744103fa632c2f92ca0bec3605ef86218a6767555be6a04b5cd4e8e9
-/
namespace Peng.Table

private def row0 : Array Nat := #[
  342095042311, 342701307316, 343306758834, 343911397151, 344515105602, 345117987861, 345720057445, 346321148542,
  346921425343, 347520877021, 348119395695, 348717100902, 349313994391, 349909875185, 350504934752, 351099184502,
  351692511119, 352285012194, 352876701708, 353467426200, 354057322848, 354646403172, 355234565660, 355821910232,
  356408445943, 356994008971, 357578725419, 358162636806, 358745639863, 359327812322, 359909174590, 360489611832,
  361069198815, 361647978210, 362225858618, 362802909507, 363379157298, 363954468812, 364528906400, 365102535430,
  365675277356, 366247195495, 366818301901, 367388501977, 367957877494, 368526421947, 369094071529, 369660916502,
  370226943328, 370792052453, 371356351463, 371919786781, 372482341486, 373044104051, 373605045983, 374165076578,
  374724318057, 375282742454, 375840250856, 376396966002, 376952890519, 377507882014, 378062079143, 378615481310
]

private def row1 : Array Nat := #[
  379167950916, 379719626794, 380270514959, 380820486926, 381369660661, 381918054485, 382465569926, 383012251401,
  383558149879, 384103146504, 384647342120, 385190743851, 385733272250, 386275000475, 386815915969, 387355943141,
  387895191486, 388433635719, 388971220766, 389508031210, 390044035249, 390579119249, 391113436505, 391646982191,
  392179633421, 392711511490, 393242626136, 393772822824, 394302231116, 394830873477, 395358659612, 395885663459,
  396411898235, 396937242148, 397461791242, 397985569040, 398508496215, 399030655634, 399552035758, 400072541813,
  400592296051, 401111250275, 401629338628, 402146678553, 402663268084, 403178952236, 403693878759, 404208059734,
  404721379271, 405233928235, 405745727775, 406256663890, 406766827170, 407276249331, 407784836514, 408292661071,
  408799707516, 409305888448, 409811326146, 410316006524, 410819853572, 411322969088, 411825351999, 412326818315
]

private def row2 : Array Nat := #[
  412827550478, 413327554146, 413826732077, 414325166390, 414822862770, 415319699546, 415815775324, 416311107586,
  416805623242, 417299411419, 417792446047, 418284648542, 418776128413, 419266874845, 419756774446, 420245950529,
  420734411601, 421222016417, 421708892057, 422195055831, 422680413303, 423165017700, 423648893533, 424131945431,
  424614287897, 425095896307, 425576696163, 426056789219, 426536178811, 427014684877, 427492484124, 427969582433,
  428445886500, 428921473619, 429396356136, 429870422672, 430343774710, 430816402623, 431288242398, 431759384023,
  432229820065, 432699422685, 433168334391, 433636553750, 434103966020, 434570672211, 435036695416, 435501914006,
  435966434246, 436430264030, 436893323672, 437355693779, 437817350060, 438278172677, 438738313116, 439197769438,
  439656448998, 440114450788, 440571781032, 441028311107, 441484140566, 441939292439, 442393688797, 442847398289
]

private def row3 : Array Nat := #[
  443300428059, 443752663455, 444204239507, 444655134495, 445105244273, 445554678630, 446003455640, 446451448144,
  446898766232, 447345417382, 447791323313, 448236569991, 448681143829, 449124910227, 449568016408, 450010472247,
  450452185215, 450893239112, 451333622544, 451773246521, 452212218600, 452650505499, 453088047611, 453524951412,
  453961217623, 454396687292, 454831518451, 455265715047, 455699180493, 456131966406, 456564119074, 456995525973,
  457426279385, 457856389012, 458285779986, 458714541509, 459142665367, 459570010803, 459996708209, 460422769554,
  460848123611, 461272855437, 461696934079, 462120276161, 462543005567, 462965118028, 463386467871, 463807200757,
  464227324265, 464646692748, 465065440506, 465483571273, 465900990335, 466317801803, 466734000804, 467149434041,
  467564251694, 467978469166, 468391995916, 468804895877, 469217194303, 469628750228, 470039694312, 470450028753
]

private def row4 : Array Nat := #[
  470859664793, 471268687310, 471677118740, 472084843506, 472491941546, 472898452789, 473304288717, 473709516825,
  474114134732, 474518025252, 474921319745, 475324024456, 475726052422, 476127465634, 476528299481, 476928441398,
  477327989444, 477726935418, 478125206309, 478522890663, 478920001501, 479316407208, 479712203165, 480107431120,
  480502009763, 480896005447, 481289407119, 481682098396, 482074207722, 482465758980, 482856664702, 483246970775,
  483636719221, 484025775749, 484414262798, 484802185377, 485189429884, 485576107263, 485962235202, 486347687617,
  486732569303, 487116897417, 487500562868, 487883680566, 488266256680, 488648094608, 489029389350, 489410135496,
  489790236608, 490169794759, 490548790666, 490927117261, 491304908586, 491682147382, 492058745437, 492434797898,
  492810293011, 493185120879, 493559410523, 493933142737, 494306261576, 494678839214, 495050881517, 495422282804
]

private def row5 : Array Nat := #[
  495793097327, 496163392318, 496533074627, 496902216621, 497270837831, 497638775565, 498006191817, 498373093927,
  498739358808, 499105100176, 499470295708, 499834854910, 500198906456, 500562423942, 500925333840, 501287720437,
  501649585478, 502010816784, 502371524936, 502731703006, 503091273349, 503450323952, 503808877016, 504166795047,
  504524191466, 504881080130, 505237366687, 505593161527, 505948449327, 506303073956, 506657193015, 507010799912,
  507363838304, 507716375265, 508068400136, 508419809651, 508770712661, 509121134779, 509470972564, 509820293182,
  510169108403, 510517289627, 510864994920, 511212204619, 511558836524, 511904974798, 512250620475, 512595679118,
  512940242874, 513284320328, 513627804127, 513970804294, 514313335872, 514655242708, 514996680673, 515337618568,
  515677995644, 516017901223, 516357326968, 516696174423, 517034499010, 517372363528, 517709668164, 518046505595
]

private def row6 : Array Nat := #[
  518382883370, 518718636321, 519053933987, 519388750437, 519723030184, 520056845447, 520390179626, 520722926327,
  521055196049, 521387019888, 521718291569, 522049111278, 522379457976, 522709208071, 523038506613, 523367344868,
  523695663058, 524023476525, 524350853001, 524677646891, 525003998397, 525329903446, 525655266294, 525980186565,
  526304643107, 526628535943, 526951971951, 527274970713, 527597415160, 527919420911, 528240984970, 528561991919,
  528882570476, 529202688954, 529522301284, 529841455796, 530160191207, 530478349201, 530796069518, 531113335063,
  531430076091, 531746387329, 532062264209, 532377611150, 532692504802, 533006986517, 533320936580, 533634477110,
  533947585137, 534260139712, 534572251158, 534883941392, 535195124117, 535505885062, 535816235814, 536126034120,
  536435425676, 536744380721, 537052853078, 537360895897, 537668536024, 537975589733, 538282241159, 538588471791
]

private def row7 : Array Nat := #[
  538894216170, 539199550461, 539504469998, 539808862159, 540112841406, 540416419922, 540719506810, 541022201197,
  541324460345, 541626189777, 541927494487, 542228416174, 542528840745, 542828882747, 543128499930, 543427616128,
  543726319903, 544024639879, 544322479798, 544619924290, 544916951192, 545213447288, 545509546618, 545805259154,
  546100505258, 546395355653, 546689813993, 546983758757, 547277318916, 547570490807, 547863207663, 548155516387,
  548447441612, 548738838695, 549029862860, 549320498830, 549610690124, 549900480935, 550189903032, 550478814708,
  550767362576, 551055523838, 551343246534, 551630553949, 551917498412, 552203907706, 552489959845, 552775628512,
  553060865841, 553345705483, 553630190579, 553914173658, 554197805108, 554481057728, 554763881769, 555046303911,
  555328373815, 555609930321, 555891138563, 556171974147, 556452384993, 556732407618, 557012079897, 557291263297
]

private def row8 : Array Nat := #[
  557570099827, 557848571388, 558126618274, 558404280215, 558681587475, 558958394238, 559234854524, 559510959049,
  559786640148, 560061957301, 560336919253, 560611416014, 560885564797, 561159368541, 561432743925, 561705765334,
  561978416970, 562250596557, 562522425145, 562793920892, 563064987655, 563335722935, 563606087397, 563876011590,
  564145580844, 564414829873, 564683643544, 564952137135, 565220250507, 565487897973, 565755201037, 566022179636,
  566288740003, 566554972475, 566820860970, 567086294112, 567351399241, 567616171866, 567880542872, 568144576019,
  568408288063, 568671504514, 568934410857, 569196975057, 569459155907, 569720994219, 569982522740, 570243591349,
  570504342881, 570764768837, 571024799220, 571284507442, 571543890278, 571802813230, 572061390668, 572319663568,
  572577531143, 572835100023, 573092330563, 573349145564, 573605625421, 573861798538, 574117577573, 574373047343
]

private def row9 : Array Nat := #[
  574628206349, 574882913564, 575137315210, 575391380437, 575645078812, 575898448930, 576151528746, 576404167793,
  576656510540, 576908534812, 577160177397, 577411517399, 577662547757, 577913145185, 578163426454, 578413423014,
  578663004432, 578912299682, 579161283665, 579409856214, 579658129560, 579906103565, 580153712014, 580401004387,
  580648017654, 580894568210, 581140840819, 581386810291, 581632422802, 581877731224, 582122734956, 582367337232,
  582611635083, 582855659249, 583099304008, 583342674707, 583585739779, 583828375956, 584070726420, 584312784157,
  584554495968, 584795908387, 585037052440, 585277758976, 585518186594, 585758328640, 585998112793, 586237624168,
  586476843996, 586715666645, 586954178969, 587192423287, 587430311194, 587667923050, 587905264108, 588142204278,
  588378884128, 588615248007, 588851274173, 589087021342, 589322497221, 589557566253, 589792350651, 590026878714
]

private def row10 : Array Nat := #[
  590261028338, 590494918750, 590728535449, 590961771971, 591194746970, 591427439107, 591659802565, 591891863702,
  592123664407, 592355068248, 592586204271, 592817086657, 593047607459, 593277879662, 593507870905, 593737490319,
  593966851036, 594195941577, 594424708711, 594653194796, 594881433635, 595109264198, 595336826591, 595564141068,
  595791105898, 596017828568, 596244284305, 596470375983, 596696213702, 596921779621, 597147032818, 597372014004,
  597596751823, 597821104976, 598045201886, 598269061846, 598492556093, 598715814464, 598938815488, 599161447177,
  599383841075, 599605971851, 599827799419, 600049362896, 600270677069, 600491612533, 600712287798, 600932732263,
  601152853027, 601372734649, 601592373857, 601811625000, 602030647840, 602249417913, 602467884041, 602686114475,
  602904093770, 603121711955, 603339066282, 603556184090, 603772996598, 603989561505, 604205903057, 604421881690
]

private def row11 : Array Nat := #[
  604637629261, 604853141318, 605068317328, 605283272412, 605497984123, 605712332188, 605926453954, 606140327091,
  606353906357, 606567239165, 606780339097, 606993106954, 607205627928, 607417932720, 607629924048, 607841683030,
  608053227238, 608264382748, 608475324406, 608686037564, 608896443374, 609106636720, 609316588825, 609526212205,
  609735612318, 609944771965, 610153650944, 610362294560, 610570718239, 610778793654, 610986632528, 611194263495,
  611401589529, 611608682351, 611815568660, 612022096717, 612228415917, 612434520535, 612640332072, 612845939291,
  613051312204, 613256334362, 613461151734, 613665735677, 613870051093, 614074151494, 614278032351, 614481595884,
  614684916818, 614888025985, 615090862670, 615293473388, 615495885503, 615697945884, 615899790249, 616101437247,
  616302778347, 616503914610, 616704850268, 616905451506, 617105857492, 617306052190, 617505959302, 617705672427
]

private def row12 : Array Nat := #[
  617905151654, 618104301597, 618303255712, 618501988371, 618700458659, 618898723801, 619096777196, 619294528809,
  619492061930, 619689392652, 619886462783, 620083309837, 620279967566, 620476290383, 620672401453, 620868325128,
  621063971558, 621259409173, 621454660637, 621649582941, 621844312723, 622038856020, 622233119828, 622427199456,
  622621082269, 622814618665, 623007972043, 623201125358, 623394014957, 623586722723, 623779225766, 623971428484,
  624163450504, 624355237779, 624546774404, 624738124996, 624929273091, 625120106675, 625310748024, 625501192977,
  625691389286, 625881380958, 626071179874, 626260693386, 626450006174, 626639138133, 626828026382, 627016706274,
  627205211638, 627393404718, 627581387346, 627769196551, 627956755064, 628144120748, 628331314129, 628518201255,
  628704901011, 628891429541, 629077696742, 629263780915, 629449694984, 629635272898, 629820675741, 630005909524
]

private def row13 : Array Nat := #[
  630190877991, 630375677229, 630560303564, 630744607416, 630928744019, 631112706466, 631296409851, 631479947067,
  631663308541, 631846360129, 632029246570, 632211948455, 632394387651, 632576662780, 632758757361, 632940562213,
  633122204019, 633303663959, 633484884764, 633665943569, 633846806877, 634027360084, 634207752312, 634387961033,
  634567940955, 634747760931, 634927393972, 635106744643, 635285936358, 635464933670, 635643707138, 635822322689,
  636000751588, 636178893253, 636356877870, 636534672425, 636712245249, 636889660556, 637066876130, 637243825664,
  637420618430, 637597226759, 637773610609, 637949838375, 638125885075, 638301647198, 638477253344, 638652671789,
  638827872246, 639002918316, 639177783608, 639352386690, 639526836889, 639701109854, 639875168134, 640049074215,
  640222784722, 640396210576, 640569486824, 640742584877, 640915473373, 641088213651, 641260777463, 641433079544
]

private def row14 : Array Nat := #[
  641605234317, 641777205438, 641948963586, 642120575387, 642292016675, 642463174411, 642634186679, 642805028340,
  642975652073, 643146131268, 643316432691, 643486470241, 643656364173, 643826095263, 643995607947, 644164977928,
  644334187788, 644503112395, 644671895167, 644840519760, 645008921523, 645177182367, 645345291616, 645513124925,
  645680818179, 645848365122, 646015691176, 646182878067, 646349921491, 646516652651, 646683245510, 646849700356,
  647015922825, 647182006941, 647347953921, 647513632333, 647679169298, 647844569964, 648009738708, 648174757659,
  648339641198, 648504249542, 648668709403, 648833034666, 648997154365, 649161120265, 649324952422, 649488529935,
  649651936624, 649815210411, 649978291849, 650141214684, 650304004057, 650466525735, 650628892876, 650791120943,
  650953157103, 651115043725, 651276783499, 651438283751, 651599644567, 651760854768, 651921866614, 652082747076
]

private def row15 : Array Nat := #[
  652243472623, 652403947944, 652564294909, 652724479934, 652884468651, 653044329844, 653204046480, 653363513081,
  653522852935, 653682057636, 653841059188, 653999934791, 654158682627, 654317129258, 654475450702, 654633647221,
  654791639039, 654949500332, 655107237486, 655264726766, 655422077329, 655579304506, 655736336042, 655893208604,
  656049958584, 656206460436, 656362816976, 656519048230, 656675094204, 656831002231, 656986775626, 657142317032,
  657297730227, 657452996130, 657608084303, 657763052594, 657917876087, 658072439897, 658226884532, 658381195846,
  658535316448, 658689318624, 658843196160, 658996811984, 659150310114, 659303690794, 659456867468, 659609921105,
  659762858030, 659915544505, 660068099448, 660220538369, 660372799747, 660524908749, 660676902475, 660828668764,
  660980304068, 661131814702, 661283152669, 661434370924, 661585453316, 661736285766, 661887004730, 662037578872
]

private def row16 : Array Nat := #[
  662187973378, 662338255132, 662488415266, 662638335921, 662788144498, 662937841226, 663087333100, 663236710466,
  663385976686, 663534992594, 663683879268, 663832655460, 663981262404, 664129731595, 664278090292, 664426228450,
  664574244191, 664722137653, 664869866111, 665017485492, 665164958917, 665312187761, 665459308533, 665606307624,
  665753126636, 665899838249, 666046442683, 666192806860, 666339064276, 666485215149, 666631179051, 666777017505,
  666922750095, 667068253376, 667213627460, 667358894964, 667503999006, 667648987033, 667793853949, 667938501803,
  668083045426, 668227451618, 668371692796, 668515830415, 668659857279, 668803629803, 668947299367, 669090866181,
  669234252316, 669377528280, 669520702131, 669663660555, 669806488839, 669949215623, 670091780125, 670234227935,
  670376560437, 670518665742, 670660670519, 670802552638, 670944277624, 671085902702, 671227417300, 671368693418
]

private def row17 : Array Nat := #[
  671509870236, 671650947956, 671791852956, 671932650437, 672073349433, 672213818264, 672354163387, 672494410590,
  672634499402, 672774479110, 672914339987, 673053995829, 673193554698, 673332999962, 673472285580, 673611474823,
  673750567888, 673889406304, 674028148904, 674166795882, 674305280258, 674443644267, 674581913263, 674719978848,
  674857933735, 674995783643, 675133480700, 675271083651, 675408570772, 675545832030, 675682999718, 675820068882,
  675956960742, 676093759620, 676230465703, 676366954771, 676503336513, 676639626001, 676775769918, 676911805315,
  677047740737, 677183457229, 677319082334, 677454581157, 677589928041, 677725184121, 677860346579, 677995290706,
  678130144556, 678264908310, 678399513435, 678534011377, 678668419776, 678802607017, 678936688753, 679070667418,
  679204504258, 679338252400, 679471893584, 679605327383, 679738672998, 679871930606, 680005023678, 680138026559
]

private def row18 : Array Nat := #[
  680270941974, 680403644307, 680536224646, 680668718037, 680801065206, 680933320287, 681065468143, 681197421646,
  681329289021, 681461062377, 681592682195, 681724216411, 681855665197, 681986878208, 682117988931, 682249014717,
  682379901213, 682510689675, 682641383957, 682771885778, 682902303458, 683032619808, 683162786151, 683292868866,
  683422868119, 683552636148, 683682313039, 683811906958, 683941366150, 684070721473, 684199990131, 684329061101,
  684458049876, 684586934068, 684715680101, 684844344441, 684972927252, 685101272264, 685229534290, 685357715253,
  685485757630, 685613695001, 685741551140, 685869220253, 685996809059, 686124295155, 686251649761, 686378924549,
  686506119677, 687077119007, 687647157529, 688216032480, 688783926417, 689350486038, 689916098381, 690480538656,
  691044034323, 691606228230, 692167470850, 692727574536, 693286746255, 693844594808, 694401523171, 694957336987
]

private def row19 : Array Nat := #[
  695512203425, 696065812094, 696618512382, 697170086820, 697720746499, 698270164043, 698818675521, 699366059399,
  699912563890, 700457853594, 701002233599, 701545519667, 702087936981, 702629130722, 703169430645, 703708662869,
  704247028785, 704784204508, 705320512465, 705855740783, 706390122140, 706923309662, 707455651110, 707986928871,
  708517370097, 709046654038, 709575110947, 710102501755, 710629075545, 711154471578, 711679046363, 712202602770,
  712725341445, 713246939850, 713767751789, 714287529020, 714806473464, 715324285877, 715841307468, 716357311976,
  716872546039, 717386659374, 717899979106, 718412328254, 718923909032, 719434318125, 719943975979, 720452652670,
  720960557055, 721467392630, 721973457991, 722478549304, 722982901733, 723486135784, 723988629790, 724490141084,
  724990910372, 725490630246, 725989604743, 726487619335, 726984925022, 727481131617, 727976623414, 728471183046
]

private def row20 : Array Nat := #[
  728964999641, 729457783690, 729949857016, 730441011013, 730931472048, 731420827590, 731909505411, 732397269377,
  732884322230, 733370366315, 733855691787, 734340100875, 734823826249, 735306505286, 735788523152, 736269608358,
  736750036003, 737229464808, 737708205585, 738186073507, 738663253520, 739139417016, 739614910107, 740089515335,
  740563489921, 741036436131, 741508748657, 741980191986, 742450992700, 742920782673, 743389901620, 743858178071,
  744325798444, 744792455975, 745258490311, 745723650591, 746188187689, 746651717508, 747114650135, 747576727376,
  748038179694, 748498671272, 748958548603, 749417594254, 749876009733, 750333472347, 750790310508, 751246312575,
  751701716082, 752156190662, 752610076812, 753063108934, 753515567917, 753967047517, 754417950291, 754868011246,
  755317503444, 755766067981, 756214044696, 756661218187, 757107816955, 757553480100, 757998533091, 758442806869
]

private def row21 : Array Nat := #[
  758886497328, 759329299641, 759771511773, 760212944640, 760653805616, 761093740543, 761533114764, 761971711662,
  762409764958, 762846889738, 763283469267, 763719264983, 764154533737, 764588854923, 765022657533, 765455658207,
  765888144911, 766319736982, 766750823463, 767181126659, 767610915436, 768039760022, 768468099295, 768895668690,
  769322723311, 769748895579, 770174561259, 770599461882, 771023849993, 771447331131, 771870312015, 772292546875,
  772714264248, 773135115448, 773555471000, 773975080101, 774394179299, 774812389684, 775230106623, 775647078445,
  776063551987, 776479176755, 776894319720, 777308732241, 777722649923, 778135686254, 778548249660, 778960081988,
  779371432477, 779781939166, 780191981409, 780601288362, 781010128189, 781418095812, 781825612757, 782232395275,
  782638724309, 783044193203, 783449220701, 783853522020, 784257371164, 784660349988, 785062883701, 785464701209
]

private def row22 : Array Nat := #[
  785866064019, 786266615419, 786666717476, 787066123999, 787465074905, 787863179756, 788260819271, 788657783528,
  789054287038, 789450005390, 789845259736, 790239843623, 790633961748, 791027264492, 791420117995, 791812296174,
  792204037021, 792594990080, 792985506200, 793375326858, 793764732330, 794153304684, 794541461218, 794928926195,
  795315986617, 795702248802, 796088084164, 796473251666, 796858000831, 797241960378, 797625478524, 798008344966,
  798390765631, 798772461592, 799153720667, 799534323656, 799914516621, 800293920792, 800672922031, 801051232290,
  801429158570, 801806316264, 802183090712, 802559193752, 802934900437, 803309820642, 803684328364, 804058191324,
  804431626555, 804804345371, 805176661452, 805548343413, 805919619749, 806290108243, 806660225788, 807029684673,
  807398768496, 807767102093, 808135058562, 808502379440, 808869300690, 809235456406, 809601212019, 809966354776
]

private def row23 : Array Nat := #[
  810331115990, 810695151668, 811058817140, 811421829681, 811784488061, 812146372328, 812507881599, 812868770502,
  813229283703, 813589101170, 813948508711, 814307293108, 814665712763, 815023382365, 815380706367, 815737375646,
  816093701541, 816449317349, 816804572729, 817159218892, 817513479389, 817867019670, 818220200089, 818572773705,
  818924995870, 819276479474, 819627629978, 819978161997, 820328347834, 820677803128, 821026893625, 821375397943,
  821723549257, 822070999722, 822418113202, 822764602436, 823110767662, 823456204666, 823801288349, 824145784397,
  824489916320, 824833369517, 825176491998, 825518998673, 825861185618, 826202645697, 826543780340, 826884331236,
  827224514232, 827564049055, 827903253934, 828241869321, 828580171454, 828917732982, 829254981080, 829591646977,
  829927971719, 830263631586, 830598955225, 830933692536, 831268126106, 831601839182, 831935241224, 832268059117
]

private def row24 : Array Nat := #[
  832600543776, 832932381589, 833263899414, 833594828853, 833925453311, 834255365557, 834584976805, 834914015403,
  835242711490, 835570758212, 835898498113, 836225661369, 836552533434, 836878698205, 837204556173, 837529856267,
  837854831193, 838179167052, 838503201227, 838826643790, 839149801180, 839472276245, 839794446519, 840116052897,
  840437346058, 840757989953, 841078352948, 841398141851, 841717637518, 842036459718, 842354971979, 842672933351,
  842990613209, 843307629786, 843624361269, 843940540401, 844256421778, 844571646083, 844886581054, 845200939808,
  845515027576, 845828470475, 846141624097, 846454236200, 846766546330, 847078191718, 847389570117, 847700384457,
  848010924655, 848320843448, 848630463637, 848939541242, 849248355962, 849556492170, 849864355425, 850171677388,
  850478709645, 850785131156, 851091293578, 851396880653, 851702200401, 852006879325, 852311271326, 852615133425
]

private def row25 : Array Nat := #[
  852918740320, 853221625651, 853524317818, 853826480160, 854128414869, 854429591107, 854730576256, 855030993689,
  855331220263, 855630726931, 855930016023, 856228769027, 856527334161, 856825107387, 857122688834, 857419747144,
  857716594014, 858012716505, 858308654099, 858604045525, 858899244970, 859193698739, 859487946834, 859781651094,
  860075173533, 860367971895, 860660575095, 860952650900, 861244535124, 861535656049, 861826597959, 862117016797,
  862407228680, 862696740243, 862986072671, 863274853798, 863563458914, 863851327599, 864138995044, 864426137617,
  864713105990, 864999357896, 865285426066, 865570979764, 865856346861, 866140956893, 866425395398, 866709320758,
  866993054456, 867276103006, 867558981829, 867841303324, 868123456138, 868404882622, 868686120634, 868966844171,
  869247400745, 869527257440, 869806932688, 870086105884, 870365108592, 870643352973, 870921432921, 871199005443
]

private def row26 : Array Nat := #[
  871476391527, 871753103404, 872029652549, 872305678692, 872581528011, 872856656875, 873131619310, 873406055652,
  873680331885, 873953930927, 874227348701, 874500259474, 874773011774, 875045044697, 875316903807, 875588254952,
  875859449201, 876129969011, 876400332736, 876670206884, 876939909552, 877208886427, 877477708772, 877746033108,
  878014181214, 878281664386, 878548994594, 878815804429, 879082451069, 879348396558, 879614185497, 879879469238,
  880144602442, 880409071040, 880673371286, 880937179933, 881200839561, 881463795595, 881726577266, 881988864680,
  882251004551, 882512474966, 882773789509, 883034619667, 883295301194, 883555259533, 883815072474, 884074403086,
  884333572902, 884592088071, 884850459323, 885108338038, 885366049724, 885623072847, 885879953444, 886136350591,
  886392588665, 886648177473, 886903625176, 887158575865, 887413376990, 887667493380, 887921469212, 888174936484
]

private def row27 : Array Nat := #[
  888428264829, 888680959306, 888933506828, 889185568126, 889437491876, 889688731318, 889939812708, 890190403514,
  890440858107, 890690682797, 890940348102, 891189537842, 891438592713, 891686960754, 891935174700, 892182918511,
  892430528740, 892677500019, 892924323102, 893170672239, 893416889115, 893662423164, 893907818261, 894152748235,
  894397547207, 894641688473, 894885696625, 895129238460, 895372648593, 895615368640, 895857959549, 896100077716,
  896342061961, 896583433843, 896824677857, 897065454091, 897306094647, 897546054412, 897785887507, 898025255663,
  898264485289, 898503088727, 898741566730, 898979582672, 899217460493, 899454662181, 899691739605, 899928360327,
  900164842780, 900400713933, 900636462026, 900871744001, 901106883096, 901341357334, 901575709675, 901809599101,
  902043351194, 902276486415, 902509500899, 902742060300, 902974484110, 903206256988, 903437910251, 903669105716
]

private def row28 : Array Nat := #[
  903900163959, 904130610659, 904360938894, 904590813783, 904820556562, 905049648361, 905278622791, 905507137351,
  905735522143, 905963300726, 906190963051, 906418171622, 906645251322, 906871671620, 907097976740, 907323831326,
  907549563480, 907774695291, 907999713017, 908224279456, 908448727293, 908672512588, 908896184832, 909119411354,
  909342523612, 909565027078, 909787418575, 910009353114, 910231176223, 910452349312, 910673408892, 910894016791,
  911114514272, 911334415297, 911554199388, 911773535399, 911992762026, 912211351719, 912429818020, 912647842045,
  912865757692, 913083080002, 913300277139, 913517031729, 913733678948, 913949703953, 914165604063, 914381052165,
  914596393859, 914811179682, 915025846359, 915240061083, 915454170410, 915667659999, 915881040118, 916093957602,
  916306770632, 916519013684, 916731152691, 916942838002, 917154416905, 917365372824, 917576225623, 917786619320
]

private def row29 : Array Nat := #[
  917996897351, 918206615088, 918416230667, 918625408594, 918834465176, 919042903128, 919251239828, 919459139381,
  919666926837, 919874140792, 920081254423, 920287929844, 920494502847, 920700439772, 920906277268, 921111681800,
  921316987373, 921521729714, 921726366214, 921930563078, 922134661889, 922338148762, 922541520669, 922744458229,
  922947298593, 923149585614, 923351763221, 923553487340, 923755115158, 923956141485, 924157071850, 924357550190,
  924557931820, 924757768868, 924957510826, 925156809860, 925356001419, 925554598423, 925753101165, 925951175550,
  926149141899, 926346546305, 926543857305, 926740731661, 926937513038, 927133685070, 927329764502, 927525416743,
  927720976814, 927915985988, 928110889452, 928305361948, 928499743105, 928693531940, 928887217614, 929080468268,
  929273628380, 929466241286, 929658763989, 929850846171, 930042835147, 930234238573, 930425552574, 930616437943
]

private def row30 : Array Nat := #[
  930807216792, 930997475652, 931187645893, 931377392758, 931567047618, 931756105053, 931945074638, 932133618881,
  932322075672, 932509986127, 932697797628, 932885181262, 933072478213, 933259197911, 933445823462, 933632016033,
  933818122661, 934003701332, 934189194384, 934374253694, 934559218131, 934743608280, 934927913548, 935111790261,
  935295572205, 935478818517, 935661980690, 935844723259, 936027382068, 936209461090, 936391450171, 936573016155,
  936754499086, 936935459174, 937116324759, 937296760969, 937477114859, 937656901172, 937836605443, 938015874475,
  938195054503, 938373713635, 938552291437, 938730451950, 938908523791, 939086019711, 939263434979, 939440429021,
  939617342766, 939793737929, 939970040724, 940145927362, 940321734412, 940496982434, 940672147362, 940846878523,
  941021530758, 941195665018, 941369720639, 941543358470, 941716903143, 941889891085, 942062801038, 942235292696
]

private def row31 : Array Nat := #[
  942407706705, 942579600882, 942751414824, 942922814716, 943094137637, 943264903257, 943435582904, 943605839306,
  943776019366, 943945691984, 944115288541, 944284467229, 944453559799, 944622103612, 944790571987, 944958627738,
  945126608377, 945461356852, 945795276214, 946127803662, 946459480537, 946789857186, 947119387532, 947447525530,
  947774840552, 948100854206, 948426038503, 948749852732, 949072820126, 949394504022, 949715344978, 950034815544,
  950353471858, 950670861833, 950987414203, 951302610925, 951616969961, 951930075665, 952242357888, 952553268721,
  952863373244, 953172239909, 953480266384, 953786954291, 954092828075, 954397455641, 954701278588, 955003750401,
  955305402238, 955605845142, 955905465631, 956203755106, 956501242463, 956797500133, 957092945057, 957387084484,
  957680392852, 957972550122, 958263917459, 958553963417, 958843205742, 959131240940, 959418464231, 959704393590
]

private def row32 : Array Nat := #[
  959989537837, 960273472806, 960556622412, 960838483897, 961119533345, 961399399060, 961678473795, 961956253382,
  962233244828, 962509078938, 962784099034, 963057851354, 963330827863, 963602622837, 963873636732, 964143385474,
  964412333776, 964680133837, 964947162476, 965212924921, 965477892971, 965741719540, 966004763010, 966266545241,
  966527552486, 966787425298, 967046512574, 967304369696, 967561459943, 967817389554, 968072547874, 968326483311,
  968579631135, 968831713416, 969083017790, 969333090638, 969582390581, 969830580034, 970078001561, 970324189629,
  970569620524, 970813960463, 971057520301, 971299868954, 971541443359, 971781908286, 972021615275, 972260134170,
  972497887629, 972734545448, 972970446459, 973205161255, 973439103230, 973671962898, 973904062183, 974134968528,
  974365120455, 974594210029, 974822542181, 975049679500, 975276070671, 975501401853, 975725960444, 975949356765
]

private def row33 : Array Nat := #[
  976171991157, 976393571270, 976614396285, 976834068835, 977052998066, 977270854687, 977487966215, 977703932745,
  977919137809, 978133344602, 978346806278, 978559127326, 978770691141, 978981223972, 979191019040, 979399665306,
  979607548738, 979814421273, 980020554682, 980225547944, 980429800717, 980633029936, 980835515310, 981036867017,
  981237485456, 981437109031, 981635983700, 981833734482, 982030747076, 982226760517, 982422018523, 982616171513,
  982809583251, 983002013842, 983193697906, 983384291284, 983574156060, 983763015835, 983951128068, 984138155329,
  984324454815, 984509770256, 984694348852, 984877840216, 985060605368, 985242380674, 985423427830, 985603401713,
  985782642068, 985960950495, 986138535444, 986315055626, 986490847345, 986665662456, 986839742899, 987012766729,
  987185064351, 987356411063, 987527033465, 987696604988, 987865438380, 988033318752, 988200479485, 988366599157
]

private def row34 : Array Nat := #[
  988531991062, 988696441441, 988860166578, 989022854155, 989184806704, 989345821097, 989506118255, 989665377222,
  989823909966, 989981524542, 990138423021, 990294301200, 990449452232, 990603669962, 990757168785, 990909651704,
  991061412341, 991212268085, 991362409930, 991511534281, 991659938033, 991807429557, 991954208249, 992099987090,
  992245053515, 992389120402, 992532627637, 992674991206, 992816791751, 992957533707, 993097713840, 993236748637,
  993375224577, 993512672367, 993649555598, 993785308750, 993920499210, 994054643269, 994188215792, 994320667171,
  994452561455, 994583449477, 994713766051, 994842957025, 994971589030, 995099204387, 995226250193, 995352179281,
  995477552574, 995601928793, 995725738489, 995848435882, 995970578104, 996091720027, 996212302882, 996331774278,
  996450682150, 996568609090, 996685978564, 996802250948, 996917962147, 997032689777, 997146850163, 997259926324
]

private def row35 : Array Nat := #[
  997372433034, 997484018754, 997595051246, 997705009061, 997814401302, 997922807809, 998030660285, 998137438387,
  998243663902, 998348925328, 998453633937, 998557270476, 998660354883, 998762475613, 998864033454, 998964534984,
  999064477715, 999163479831, 999261915432, 999359300025, 999456133313, 999552022118, 999647359064, 999741642248,
  999835363703, 999928157770, 1000020401088, 1000111603252, 1000202241316, 1000291949345, 1000381105467, 1000469225739,
  1000556787955, 1000643432214, 1000729524145, 1000814593201, 1000899112267, 1000982700793, 1001065731448, 1001147745156,
  1001229207901, 1001309815880, 1001389856987, 1001468886780, 1001547362349, 1001624932574, 1001701953231, 1001777957851,
  1001853413364, 1001927984807, 1002002007264, 1002075020290, 1002147464860, 1002219020372, 1002290027173, 1002360046571,
  1002429515740, 1002498102400, 1002566135097, 1002633184203, 1002699684885, 1002765302642, 1002830360899, 1002894440873
]

private def row36 : Array Nat := #[
  1002957972063, 1003020639019, 1003082755084, 1003143887839, 1003204472594, 1003264194150, 1003323364438, 1003381570719,
  1003439211370, 1003496003186, 1003552247314, 1003607533720, 1003662271385, 1003716151592, 1003769481003, 1003821859079,
  1003873679492, 1003924707246, 1003975181817, 1004024708327, 1004073687552, 1004121829008, 1004169423003, 1004216067470,
  1004262152444, 1004307416941, 1004352131059, 1004395913845, 1004439149636, 1004481551224, 1004523399122, 1004564319630,
  1004604693308, 1004644260196, 1004683274036, 1004721362596, 1004758898003, 1004795621313, 1004831792201, 1004867049564,
  1004901749345, 1004935656113, 1004969016435, 1005001472581, 1005033382304, 1005064479493, 1005095022650, 1005124666459,
  1005153763363, 1005182074326, 1005209837430, 1005236698143, 1005263012206, 1005288534581, 1005313510916, 1005337597859,
  1005361129735, 1005383929739, 1005406183864, 1005427556198, 1005448380198, 1005468426142, 1005487914050, 1005506527467
]

private def row37 : Array Nat := #[
  1005524595188, 1005541904774, 1005558665386, 1005574556442, 1005589890514, 1005604462273, 1005618488570, 1005631654280,
  1005644274559, 1005656144542, 1005667462513, 1005677922670, 1005687827781, 1005696982054, 1005705591159, 1005713341237,
  1005720543516, 1005727013792, 1005732939048, 1005738022166, 1005742555734, 1005746344310, 1005749584193, 1005751985659,
  1005753839114, 1005754974111, 1005755564400, 1005755314186, 1005754514820, 1005752990989, 1005750922640, 1005748030450,
  1005744593795, 1005740352894, 1005735715489, 1005730114031, 1005724112378, 1005717241798, 1005709974513, 1005701741261,
  1005693110928, 1005683637390, 1005673766964, 1005662945079, 1005651721486, 1005639633836, 1005627147825, 1005613718736,
  1005599892483, 1005585234983, 1005570180223, 1005554177820, 1005537775604, 1005520530986, 1005502886538, 1005484306883,
  1005465329684, 1005445528667, 1005425325600, 1005404198462, 1005382673598, 1005360321478, 1005337567509, 1005313893505
]

private def row38 : Array Nat := #[
  1005289813637, 1005264924890, 1005239635117, 1005213431843, 1005186830483, 1005159417427, 1005131593247, 1005102861065,
  1005073730635, 1005043848417, 1005013567868, 1004982387693, 1004950804409, 1004918413593, 1004885623047, 1004851933042,
  1004817844447, 1004782975819, 1004747708512, 1004711543842, 1004674980422, 1004637629702, 1004599880142, 1004561248219,
  1004522210583, 1004482401388, 1004442188673, 1004401102212, 1004359616680, 1004317355707, 1004274695580, 1004231167805,
  1004187230487, 1004142533919, 1004097438068, 1004051479104, 1004005117674, 1003957994310, 1003910470080, 1003862082855,
  1003813296129, 1003763764434, 1003713831028, 1003663046974, 1003611863276, 1003559926907, 1003507586149, 1003454400377,
  1003400813628, 1003346536378, 1003291856131, 1003236337382, 1003180414136, 1003123752104, 1003066690163, 1003008795908,
  1002950501671, 1002891488809, 1002832075907, 1002771826366, 1002711169802, 1002649789807, 1002588009711, 1002525412773
]

private def row39 : Array Nat := #[
  1002462415669, 1002398713414, 1002334605755, 1002269684898, 1002204363797, 1002138326006, 1002071887944, 1002004641772,
  1001936994742, 1001868647768, 1001799897920, 1001730346660, 1001660395029, 1001589744421, 1001518690236, 1001446841650,
  1001374588318, 1001301651156, 1001228313572, 1001154187600, 1001079660147, 1001004447180, 1000928833741, 1000852438045,
  1000775632241, 1000698194203, 1000620355693, 1000541743518, 1000462730850, 1000383043336, 1000302955087, 1000222089534,
  1000140821343, 1000058894662, 999976564336, 999893470992, 999809977166, 999725822452, 999641261692, 999555941757,
  999470221370, 999383855539, 999297089263, 999209570606, 999121645432, 999033069879, 998944088459, 998854362978,
  998764237140, 998673478955, 998582320433, 998490425050, 998398129352, 998305190170, 998211846878, 998117771421,
  998023295137, 997928193367, 997832691417, 997736463232, 997639834408, 997542574804, 997444915121, 997346533004
]

private def row40 : Array Nat := #[
  997247748886, 997148394977, 997048641094, 996948172069, 996847300794, 996745811793, 996643920660, 996541321887,
  996438323337, 996334725865, 996230725546, 996126024568, 996020920331, 995915213388, 995809106905, 995702305763,
  995595105154, 995487319422, 995379133510, 995270255724, 995160969494, 995051091620, 994940814572, 994829851748,
  994718489842, 994606554061, 994494219290, 994381207766, 994267793078, 994153800631, 994039406913, 993924340136,
  993808871702, 993692842401, 993576414568, 993459321846, 993341826774, 993223765388, 993105305723, 992986187087,
  992866670297, 992746521898, 992626113416, 992504915385, 992383453870, 992261291701, 992138869326, 992015664568,
  991892199532, 991768058081, 991643656287, 991518477330, 991393033592, 991266903212, 991140512394, 991013352525,
  990885932157, 990757847053, 990629501393, 990500388835, 990371015664, 990240967638, 990110656733, 989979584762
]

private def row41 : Array Nat := #[
  989848252106, 989716266490, 989584020143, 989451023400, 989317765879, 989183848170, 989049665900, 988914739556,
  988779552375, 988643722355, 988507628628, 988370794987, 988233700450, 988095960759, 987957955376, 987819216435,
  987680216553, 987540627426, 987400777331, 987260200864, 987119362789, 986977888059, 986836151182, 986693688408,
  986550964632, 986407625948, 986264026245, 986119712142, 985975137007, 985829940495, 985684482939, 985538316009,
  985391881755, 985244844555, 985097546330, 984949547036, 984801286715, 984652416603, 984503285465, 984353459256,
  984203368952, 984052685352, 983901740754, 983750105601, 983598206602, 983445710918, 983292954270, 983139514479,
  982985813741, 982831532303, 982676987956, 982521765254, 982366281660, 982210213496, 982053884463, 981896882603,
  981739618786, 981581825238, 981423767947, 981265044187, 981106059678, 980946504181, 980786687969, 980626211325
]

private def row42 : Array Nat := #[
  980465474007, 980304181517, 980142628393, 979980416792, 979817940862, 979654905593, 979491609810, 979327668538,
  979163466804, 978998722924, 978833718633, 978668074559, 978502170135, 978335713183, 978168995955, 978001641946,
  977834027233, 977665880164, 977497472960, 977328435461, 977159137898, 976989304742, 976819208665, 976648489093,
  976477509624, 976306012427, 976134255409, 975961880741, 975789245393, 975616087440, 975442669843, 975268642665,
  975094351530, 974919587189, 974744563394, 974568936140, 974393049531, 974216650714, 974039992637, 973862734264,
  973685214757, 973507198387, 973328920061, 973150048698, 972970918414, 972791289343, 972611401457, 972430926924,
  972250193695, 972068976163, 971887500046, 971705441281, 971523118458, 971340308479, 971157240187, 970973597191,
  970789696012, 970605323127, 970420692183, 970235493466, 970050036827, 969864102697, 969677909167, 969491152461
]

private def row43 : Array Nat := #[
  969304137565, 969116657806, 968928920561, 968740625889, 968552073882, 968363058643, 968173786213, 967983960118,
  967793875182, 967603377121, 967412622185, 967221320574, 967029762251, 966837750708, 966645480507, 966452670793,
  966259604700, 966066099189, 965872334584, 965678037160, 965483483711, 965288490106, 965093240644, 964897464134,
  964701431950, 964504973519, 964308258863, 964111019986, 963913521944, 963715593935, 963517410821, 963318709332,
  963119752933, 962920381093, 962720754531, 962520618143, 962320227234, 962119419092, 961918354325, 961716783364,
  961514955533, 961312724670, 961110239907, 960907256704, 960704019817, 960500377045, 960296480796, 960092091768,
  959887449484, 959682339664, 959477103444, 959271254814, 959065279808, 958858777267, 958652148375, 958444913884,
  958237553071, 958029684043, 957821688718, 957613092836, 957404367906, 957195129595, 956985765062, 956775807641
]

private def row44 : Array Nat := #[
  956565724033, 956355143373, 956144436557, 955933139068, 955721715463, 955509790241, 955297737494, 955085099639,
  954872335758, 954659086049, 954445710353, 954231759563, 954017682831, 953803116438, 953588424145, 953373162756,
  953157775515, 952941912128, 952725920338, 952509363481, 952292680882, 952075520216, 951858233857, 951640389079,
  951422418663, 951204021619, 950985498987, 950766424096, 950547223109, 950327552216, 950107755860, 949887411660,
  949666942057, 949446022653, 949224977905, 949003392242, 948781681299, 948559514801, 948337223086, 948114397678,
  947891444276, 947668052369, 947444535387, 947220490050, 946996319709, 946771704755, 946546964865, 946321702290,
  946096314853, 945870500065, 945644560487, 945418102508, 945191517198, 944964499586, 944737357348, 944509703660,
  944281925426, 944053732510, 943825415126, 943596590814, 943367642118, 943138272496, 942908778572, 942678782929
]

private def row45 : Array Nat := #[
  942448662048, 942218170622, 941987555072, 941756446254, 941525213402, 941293572319, 941061807290, 940829552149,
  940597173156, 940364400544, 940131504171, 939898120993, 939664613713, 939430709102, 939196680928, 938962176561,
  938727548733, 938492539432, 938257406766, 938021803244, 937786076460, 937549963168, 937313726714, 937077022244,
  936840194268, 936602993978, 936365670746, 936127885537, 935889977497, 935651694269, 935413288315, 935174428747,
  934935446567, 934696105636, 934456642200, 934216728531, 933976691609, 933736291548, 933495769221, 933254804181,
  933013716993, 932772311971, 932530784915, 932288820757, 932046734687, 931804295129, 931561733777, 931318738285,
  931075619314, 930832162331, 930588583808, 930344577839, 930100450461, 929855981988, 929611392228, 929366380927,
  929121248473, 928875788238, 928630206975, 928384210532, 928138090334, 927891639768, 927645068449, 927398086593
]

private def row46 : Array Nat := #[
  927150984122, 926903565471, 926656026336, 926408083043, 926160019409, 925911636677, 925663133739, 925414230865,
  925165207420, 924915874101, 924666420867, 924416572982, 924166605329, 923916329314, 923665933673, 923415148942,
  923164244735, 922913078063, 922661792057, 922410121250, 922158331262, 921906242085, 921654031947, 921401443565,
  921148736314, 920895744083, 920642633131, 920389150046, 920135548401, 919881659504, 919627652199, 919373278030,
  919118785616, 918864018677, 918609132982, 918353883189, 918098515477, 917842869801, 917587106365, 917330983947,
  917074743938, 916818239245, 916561617120, 916304643812, 916047553242, 915790196311, 915532722283, 915274901773,
  915016961807, 914758768440, 914500458322, 914241807348, 913983039800, 913724016190, 913464876174, 913205400435,
  912945808470, 912426007313, 911905315274, 911383887856, 910861581887, 910338575806, 909814702060, 909290118547
]

private def row47 : Array Nat := #[
  908764679411, 908238560269, 907711589365, 907183929894, 906655432989, 906126276246, 905596295855, 905065648378,
  904534188015, 904002087663, 903469181541, 902935629104, 902401282825, 901866384343, 901330703045, 900794395143,
  900257312219, 899719634015, 899181193198, 898642146252, 898102349629, 897561978928, 897020867997, 896479170373,
  895936742582, 895393759451, 894850056075, 894305787907, 893760809452, 893215298199, 892669084581, 892122326333,
  891574878892, 891026978954, 890478400926, 889929300795, 889379527952, 888829259448, 888278328877, 887726895390,
  887174813871, 886622258151, 886069063753, 885515385463, 884961079043, 884406314350, 883850926334, 883295074300,
  882738613826, 882181719080, 881624225621, 881066289323, 880507763598, 879948877865, 879389412507, 878829521063,
  878269056964, 877708194714, 877146769502, 876584939942, 876022557727, 875459795127, 874896491009, 874332801970
]

private def row48 : Array Nat := #[
  873768579361, 873203996597, 872638891414, 872073420136, 871507433612, 870941101809, 870374263864, 869807078406,
  869239396428, 868671450894, 868103016115, 867534250999, 866965008061, 866395458854, 865825442434, 865255114932,
  864684329266, 864113255342, 863541731960, 862969913312, 862397649660, 861825114575, 861252148174, 860678906579,
  860105241642, 859531324950, 858956994570, 858382406622, 857807413738, 857232172698, 856656537521, 856080654679,
  855504388905, 854927902992, 854351041535, 853773949628, 853196491862, 852618829719, 852040808708, 851462574442,
  850883988164, 850305213237, 849726097551, 849146785052, 848567140231, 847987326509, 847407185635, 846826864138,
  846246224839, 845665490439, 845084446891, 844503237908, 843921729470, 843340083342, 842758143566, 842176054154,
  841593681456, 841011187205, 840428416792, 839845515205, 839262346214, 838679069790, 838095532388, 837511877170
]

private def row49 : Array Nat := #[
  836927968524, 836343970058, 835759725867, 835175381264, 834590799373, 834006198749, 833421369430, 832836455178,
  832251315486, 831666114152, 831080699039, 830495213345, 829909521577, 829323784138, 828737847538, 828151854532,
  827565670367, 826979454839, 826393052652, 825806608956, 825219988745, 824633352867, 824046547686, 823459717090,
  822872723980, 822285784408, 821698689579, 821111581267, 820524322313, 819937074014, 819349682213, 818762293465,
  818174769863, 817587272472, 816999647723, 816412040360, 815824311126, 815236620448, 814648816362, 814061043420,
  813473163409, 812885334502, 812297403452, 811709517025, 811121535463, 810533674830, 809945723898, 809357829761,
  808769855417, 808181960542, 807593991935, 807006094173, 806418129128, 805830254259, 805242318232, 804654463883,
  804066551434, 803478743450, 802890887198, 802303127385, 801715324721, 801127638392, 800539916199, 799952302919
]

private def row50 : Array Nat := #[
  799364659908, 798777136487, 798189591358, 797602160357, 797014716063, 796427409603, 795840094698, 795252905967,
  794665715776, 794078676137, 793491640865, 792904743757, 792317853972, 791731123327, 791144408449, 790557843023,
  789971299166, 789384928999, 788798586217, 788212403907, 787626252544, 787040339707, 786454463833, 785868758530,
  785283097157, 784697630281, 784112211897, 783526976928, 782941796784, 782356822089, 781771906776, 781187185796,
  780602530280, 780018089277, 779433717634, 778849550195, 778265458481, 777681593604, 777097808104, 776514237388,
  775930751822, 775347555674, 774764450616, 774181570676, 773598784294, 773016244234, 772433804954, 771851600030,
  771269500972, 770687657578, 770105924390, 769524434644, 768943060466, 768361952372, 767780963966, 767200228750,
  766619618534, 766039283713, 765459078516, 764879137404, 764299330136, 763719859227, 763140526991, 762561468427
]

private def row51 : Array Nat := #[
  761982550548, 761403924356, 760825443405, 760247244837, 759669197488, 759091452232, 758513863092, 757936565584,
  757359428754, 756782602568, 756205941295, 755629580355, 755053388137, 754477512968, 753901808996, 753326413815,
  752751194273, 752176353519, 751601693538, 751027349825, 750453191510, 749879368529, 749305734897, 748732426311,
  748159310998, 747586536892, 747013959684, 746441713736, 745869667665, 745297972064, 744726481209, 744155331095,
  743584388689, 743013803750, 742443430973, 741873406507, 741303597849, 740734145706, 740164917062, 739596037416,
  739027384831, 738459101615, 737891047904, 737323350383, 736755886839, 736188800515, 735621951551, 735055465935,
  734489220858, 733923357251, 733357737522, 732792487638, 732227485003, 731662873150, 731098511937, 730534526845,
  729970793641, 729407508714, 728844480435, 728281834837, 727719449221, 727157465838, 726595744657, 726034413078
]

private def row52 : Array Nat := #[
  725473347610, 724912690650, 724352302026, 723792309250, 723232588490, 722673282777, 722114250843, 721555620021,
  720997266776, 720439334163, 719881680514, 719324433948, 718767469756, 718210981825, 717654779865, 717098991124,
  716543490737, 715988421409, 715433643134, 714879282459, 714325215618, 713771584706, 713218249710, 712665336942,
  712112723150, 711560551215, 711008680482, 710457239130, 709906101658, 709355410931, 708805026467, 708255075926,
  707705433648, 707156292496, 706607462215, 706059071072, 705510990698, 704963364735, 704416053798, 703869186473,
  703322635967, 702776545902, 702230775348, 701685453244, 701140453024, 700595917536, 700051706004, 699507947368,
  698964514354, 698421549533, 697878911788, 697336731172, 696794878857, 696253548977, 695712550385, 695172012270,
  694631807925, 694092080471, 693552688636, 693013761899, 692475172609, 691937063777, 691399294169, 690861991841
]

private def row53 : Array Nat := #[
  690325029440, 689788550921, 689252415098, 688716751922, 688181432379, 687646599721, 687112113084, 686578102658,
  686044439867, 685511261192, 684978435668, 684446083314, 683914085661, 683382578984, 682851427497, 682320752450,
  681790435042, 681260612544, 680731149096, 680202165366, 679673541906, 679145415598, 678617651183, 678090369151,
  677563450195, 677037032062, 676510978465, 675985409750, 675460204963, 674935553048, 674411267876, 673887470416,
  673364041128, 672841117600, 672318563454, 671796500216, 671274807510, 670753622277, 670232807965, 669712487151,
  669192539059, 668673101344, 668154036313, 667635466457, 667117271221, 666599588381, 666082281309, 665565472006,
  665049038513, 664533168006, 664017675103, 663502682391, 662988067888, 662473969229, 661960249707, 661447031317,
  660934193077, 660421872126, 659909931674, 659398495446, 658887441014, 658376906378, 657866754046, 657357107777
]

private def row54 : Array Nat := #[
  656847844769, 656339103101, 655830745377, 655322894936, 654815428753, 654308533658, 653802023760, 653296023077,
  652790407194, 652285314071, 651780606976, 651276410327, 650772599863, 650269314693, 649766416752, 649264030895,
  648762033007, 648260561548, 647759478522, 647258908874, 646758727733, 646259074004, 645759809571, 645261059639,
  644762697753, 644264912628, 643767516960, 643270636118, 642774145646, 642278184562, 641782614159, 641287560173,
  640792897163, 640298764135, 639805022341, 639311797311, 638818963249, 638326659658, 637834747763, 637343353940,
  636852351277, 636361879214, 635871799210, 635382237969, 634893068937, 634404425021, 633916177298, 633428442599,
  632941104201, 632454295812, 631967883289, 631481984267, 630996481636, 630511509265, 630026933295, 629542871358,
  629059205649, 628576069749, 628093330315, 627611104890, 627129275743, 626647977398, 626167075431, 625686687768
]

private def row55 : Array Nat := #[
  625206695495, 624727282572, 624248265563, 623769762647, 623291655741, 622814079399, 622336898964, 621860233245,
  621383963277, 620908223070, 620432877724, 619958047164, 619483611971, 619009706947, 618536197033, 618063201632,
  617590600961, 617118530035, 616646853740, 616175691598, 615704922900, 615234731424, 614764933963, 614295650702,
  613826760848, 613358399460, 612890431203, 612422975760, 611955913261, 611489379220, 611023237682, 610557609731,
  610092374007, 609627666116, 609163349805, 608699546663, 608236134901, 607773250293, 607310756610, 606848775110,
  606387183720, 605926166479, 605465539180, 605005423837, 604545697380, 604086495974, 603627683134, 603169381350,
  602711467204, 602254077760, 601797075918, 601340584679, 600884480711, 600428900525, 599973707019, 599519023367,
  599064725424, 598610950234, 598157560506, 597704679753, 597252183127, 596800256608, 596348713686, 595897678118
]

private def row56 : Array Nat := #[
  595447026048, 594996894809, 594547146385, 594097904982, 593649045702, 593200705957, 592752747624, 592305294781,
  591858222120, 591411667633, 590965493099, 590519823520, 590074533145, 589629759650, 589185364590, 588741473371,
  588297959810, 587854955521, 587412331936, 586970204731, 586528457432, 586087222535, 585646366220, 585206005039,
  584766022075, 584326550070, 583887455422, 583448854751, 583010630650, 582572916216, 582135577479, 581698731048,
  581262259279, 580826295732, 580390706112, 579955607485, 579520880972, 579086709486, 578652909834, 578219599407,
  577786660099, 577354225666, 576922161454, 576490585555, 576059378928, 575628675397, 575198340171, 574768491827,
  574339010817, 573910031311, 573481418122, 573053290083, 572625527228, 572198264020, 571771365155, 571344949658,
  570918896582, 570493389202, 570068244103, 569643581045, 569219278940, 568795472460, 568372026175, 567949060004
]

private def row57 : Array Nat := #[
  567526452913, 567104340109, 566682585256, 566261309162, 565840390062, 565419963333, 564999892280, 564580298287,
  564161059104, 563742310359, 563323915315, 562905995100, 562488427123, 562071395451, 561654715226, 561238508403,
  560822651896, 560407281718, 559992260355, 559577710314, 559163507544, 558749789205, 558336417499, 557923515519,
  557510959244, 557098885359, 556687156003, 556275894511, 555864975995, 555454537750, 555044441665, 554634811486,
  554225521565, 553816758432, 553408335011, 553000375323, 552592754171, 552185609297, 551778801739, 551372456081,
  550966446514, 550560910936, 550155710214, 549750968876, 549346560644, 548942624077, 548539019884, 548135873591,
  547733058420, 547330712689, 546928696820, 546527136816, 546125905410, 545725135800, 545324697381, 544924706426,
  544525045393, 544125847533, 543726977808, 543328553435, 542930456381, 542532820213, 542135510057, 541738643265
]

private def row58 : Array Nat := #[
  541342101256, 540946018031, 540550258286, 540154939426, 539759942582, 539365402295, 538971182874, 538577402259,
  538183941110, 537790983020, 537398342896, 537006139057, 536614252071, 536222816818, 535831697133, 535441012106,
  535050641314, 534660719774, 534271111126, 533881935017, 533493070457, 533104652886, 532716545488, 532328868229,
  531941499650, 531554575556, 531167958956, 530781770569, 530395887822, 530010495549, 529625408039, 529240746317,
  528856387696, 528472468326, 528088850981, 527705656908, 527322763426, 526940307295, 526558150319, 526176414704,
  525794976982, 525413974153, 525033267599, 524652980176, 524272987873, 523893428012, 523514161879, 523135312580,
  522756755616, 522378677136, 522000889588, 521623516524, 521246432993, 520869776839, 520493408452, 520117452005,
  519741781521, 519366536072, 518991575707, 518617025253, 518242758717, 517868914752, 517495353292, 517122199470
]

private def row59 : Array Nat := #[
  516749326361, 516376873307, 516004699933, 515632931887, 515261442105, 514890419306, 514519673311, 514149330068,
  513779262246, 513409609770, 513040231293, 512671253392, 512302548067, 511934255465, 511566234015, 511198610293,
  510831255775, 510464311344, 510097635216, 509731355039, 509365341736, 508999736005, 508634395720, 508269449071,
  507904766438, 507540484158, 507176468395, 506812837488, 506449471676, 506086506617, 505723804709, 505361485304,
  504999428096, 504637769128, 504276370912, 503915352994, 503554594467, 503194231873, 502834127241, 502474400217,
  502114929564, 501755852429, 501397030401, 501038583723, 500680390633, 500322638383, 499965138381, 499608011474,
  499251135337, 498894647581, 498538409212, 498182541752, 497826922250, 497471688514, 497116701305, 496762082760,
  496407709313, 496053719256, 495699972840, 495346592578, 494993454382, 494640696976, 494288180381, 493936027933
]

private def row60 : Array Nat := #[
  493584114364, 493232628564, 492881380722, 492530494536, 492179844688, 491829570807, 491479532030, 491129852330,
  490780406246, 490431333643, 490082493173, 489734009839, 489385757336, 489037875827, 488690223489, 488342926036,
  487995856568, 487649155632, 487302681260, 486956559472, 486610662827, 486265181919, 485919924740, 485575017812,
  485230333194, 484886012070, 484541911469, 484198158832, 483854625363, 483511453083, 483168498626, 482825889912,
  482483497855, 482141464574, 481799646539, 481458172032, 481116910974, 480776006238, 480435313935, 480094962924,
  479754822940, 479415087549, 479075561751, 478736374754, 478397395985, 478058769013, 477720348871, 477382265458,
  477044387474, 476706858770, 476369534101, 476032543918, 475695755922, 475359314683, 475023074697, 474687167054,
  474351459274, 474016095868, 473680930939, 473346096180, 473011458512, 472677158017, 472343057273, 472009277892
]

private def row61 : Array Nat := #[
  471675696890, 471342453698, 471009406983, 470676679442, 470344147496, 470011951016, 469679948749, 469348263629,
  469016771426, 468685612569, 468354645270, 468023993033, 467693530996, 467363400085, 467033458020, 466703828532,
  466374386443, 466045324440, 465716448586, 465387883274, 465059502716, 464731448570, 464403577883, 464076015776,
  463748635786, 463421579816, 463094704624, 462768136003, 462441746822, 462115679527, 461789790313, 461464205397,
  461138797080, 460813708291, 460488794956, 460164184174, 459839747520, 459515679201, 459191783696, 458868188516,
  458544764634, 458221655994, 457898717535, 457576077087, 457253605444, 456931446833, 456609455658, 456287760850,
  455966232296, 455645014574, 455323961563, 455003202960, 454682608012, 454362321729, 454042197805, 453722366290,
  453402695840, 453083383131, 452764230209, 452445367679, 452126663650, 451808264017, 451490021578, 451172067560
]

private def row62 : Array Nat := #[
  450854269161, 450536773029, 450219431311, 449902376124, 449585474334, 449268872726, 448952423251, 448636258425,
  448320244063, 448004527769, 447688961082, 447373677154, 447058541577, 446743754342, 446429114180, 446114754635,
  445800540950, 445486621521, 445172846710, 444859350807, 444545998278, 444232937842, 443920019544, 443607378276,
  443294877912, 442982667502, 442670596767, 442358801293, 442047144268, 441735775166, 441424543292, 441113584886,
  440802762490, 440492221031, 440181818546, 439871680884, 439561680996, 439251963168, 438942381367, 438633062590,
  438323879147, 438014975812, 437706206607, 437397698799, 437089324003, 436781227601, 436473263031, 436165558180,
  435857983982, 435550686366, 435243518231, 434936608165, 434629826410, 434323372394, 434017045536, 433710974696,
  433405029800, 433099357596, 432793810231, 432488517348, 432183348149, 431878449666, 431573673720, 431269150674
]

private def row63 : Array Nat := #[
  430964749018, 430660616373, 430356603950, 430052842578, 429749200134, 429445824770, 429142567389, 428839559763,
  428536668989, 428234096371, 427931639495, 427629430584, 427327336089, 427025505271, 426723787962, 426422317106,
  426120958645, 425819862093, 425518876701, 425218136209, 424917505902, 424617135750, 424316874435, 424016856515,
  423716946589, 423417295103, 423117750523, 422818447794, 422519250884, 422220363828, 421921581525, 421623039521,
  421324601191, 421026417950, 420728337285, 420430495411, 420132754738, 419835267485, 419537880444, 419240730772,
  418943680514, 418646882058, 418350181965, 418053717834, 417757351013, 417461234343, 417165213941, 416869428081,
  416573737447, 416278349678, 415983056077, 415687995348, 415393027791, 415098307535, 414803679427, 414509282967,
  414214977630, 413920917900, 413626948278, 413333208906, 413039558626, 412746152289, 412452834036, 412159744752
]

private def row64 : Array Nat := #[
  411866742546, 411573982731, 411281308997, 410988862925, 410696501937, 410404376646, 410112339787, 409820522171,
  409528792009, 409237299381, 408945893017, 408654704587, 408363601616, 408072734603, 407781952072, 407491386345,
  407200904210, 406910656814, 406620492057, 406330542923, 406040675476, 405751041449, 405461488166, 405172149354,
  404882890342, 404593918468, 404305025475, 404016345386, 403727743191, 403439371509, 403151076846, 402862994057,
  402574987361, 402287209691, 401999507198, 401712015499, 401424598059, 401137408440, 400850292142, 400563385282,
  400276550866, 399989943013, 399703406703, 399417079048, 399130822038, 398844845071, 398558937874, 398273238041,
  397987606873, 397702199687, 397416860500, 397131727671, 396846661959, 396561818958, 396277042067, 395992470485,
  395707964275, 395423679520, 395139459011, 394855442814, 394571490263, 394287757950, 394004088429, 393720622178
]

private def row65 : Array Nat := #[
  393437217865, 393154087831, 392871018906, 392588152204, 392305345765, 392022757215, 391740228062, 391457900129,
  391175630716, 390893578097, 390611582967, 390329788141, 390048050251, 389766527962, 389485061790, 389203795022,
  388922583552, 388641586531, 388360643999, 388079899957, 387799209595, 387518789093, 387238421449, 386958251120,
  386678132889, 386398227268, 386118372954, 385838715243, 385559108047, 385279712260, 385000366206, 384721215860,
  384442114465, 384163223306, 383884380324, 383605732274, 383327131628, 383048740162, 382770395336, 382492244639,
  382214139818, 381936238157, 381658386129, 381380720022, 381103102802, 380825690818, 380548326757, 380271147806,
  379994016213, 379717088768, 379440207934, 379163511588, 378886861198, 378610414241, 378334012521, 378057794608,
  377781621210, 377505650424, 377229723441, 376953979616, 376678278883, 376402837235, 376127437992, 375852220825
]

private def row66 : Array Nat := #[
  375577045305, 375302070464, 375027136631, 374752384343, 374477672367, 374203160066, 373928687390, 373654395679,
  373380142905, 373106089094, 372832073542, 372558238364, 372284440766, 372010841360, 371737278864, 371463896181,
  371190549738, 370917457714, 370644401285, 370371523861, 370098681148, 369826035012, 369553423156, 369280989791,
  369008590052, 368736386100, 368464214987, 368192221804, 367920260955, 367648495115, 367376760699, 367105203703,
  366833677766, 366562346098, 366291044862, 366019920488, 365748825915, 365477982417, 365207168119, 364936530115,
  364665920688, 364395504132, 364125115510, 363854902658, 363584717084, 363314723770, 363044757204, 362774965970,
  362505200878, 362235627308, 361966079284, 361696706169, 361427358004, 361158200672, 360889067701, 360620109200,
  360351174471, 360082488801, 359813826300, 359545337553, 359276871438, 359008595260, 358740341141, 358472260541
]

private def row67 : Array Nat := #[
  358204201426, 357936331503, 357668482502, 357400806590, 357133151035, 356865683951, 356598236667, 356330962164,
  356063706905, 355796639514, 355529590820, 355262714565, 354995856458, 354729180445, 354462526738, 354196037416,
  353929569870, 353663287071, 353397025525, 353130928093, 352864851332, 352598958672, 352333086150, 352067377495,
  351801688538, 351536183422, 351270697497, 351005375212, 350740071609, 350474951472, 350209849516, 349944911002,
  349679990168, 349415312097, 349150651228, 348886153152, 348621671727, 348357372708, 348093089910, 347828969825,
  347564865473, 347300942953, 347037035686, 346773290997, 346509561081, 346246012720, 345982478660, 345719107028,
  345455749222, 345192572633, 344929409404, 344666408482, 344403420454, 344140672661, 343877937321, 343615363943,
  343352802556, 343090421620, 342828052225, 342565844673, 342303648208, 342041631823, 341779625935, 341517781756
]

private def row68 : Array Nat := #[
  341255947773, 340994293509, 340732648720, 340471165554, 340209691710, 339948397258, 339687111697, 339425987622,
  339164872005, 338903995376, 338643126799, 338382419556, 338121719939, 337861199135, 337600685508, 337340333105,
  337079987416, 336819820338, 336559659639, 336299660141, 336039666610, 335779851351, 335520041655, 335260393148,
  335000749798, 334741284430, 334481823823, 334222524371, 333963229280, 333704173213, 333445121136, 333186230090,
  332927342641, 332668633079, 332409926730, 332151381381, 331892838860, 331634473863, 331376111316, 331117909734,
  330859710224, 330601687897, 330343667270, 330085807696, 329827949450, 329570268165, 329312587844, 329055068627,
  328797550007, 328540202740, 328282860604, 328025671588, 327768487353, 327511477632, 327254472351, 326997620304,
  326740772293, 326484098518, 326227428424, 325970911700, 325714398400, 325458059454, 325201723601, 324945541274
]

private def row69 : Array Nat := #[
  324689361707, 324433356491, 324177353711, 323921504636, 323665657671, 323410047146, 323154438427, 322898983322,
  322643529701, 322388250086, 322132971643, 321877846902, 321622723017, 321367772914, 321112823358, 320858027736,
  320603232353, 320348610834, 320093989250, 319839521814, 319585054009, 319330760080, 319076465486, 318822325276,
  318568184102, 318314278565, 318060371786, 317806619393, 317552865464, 317299285332, 317045703379, 316792276044,
  316538846599, 316285590919, 316032332696, 315779229304, 315526123238, 315273190910, 315020255337, 314767474855,
  314514691146, 314262081183, 314009467723, 313757009555, 313504547618, 313252321744, 313000091850, 312748017431,
  312495938724, 312244034026, 311992124780, 311740371230, 311488612791, 311237028293, 310985438731, 310734005171,
  310482566289, 310231301325, 309980030789, 309728916571, 309477796530, 309226850428, 308975898259, 308725102696
]

private def row70 : Array Nat := #[
  308474300819, 308223736658, 307973165960, 307722752056, 307472331372, 307222085164, 306971831941, 306721735797,
  306471632401, 306221703416, 305971766948, 305721987836, 305472201009, 305222588548, 304972968147, 304723505501,
  304474034687, 304224738314, 303975433554, 303726286904, 303477131646, 303228145299, 302979155212, 302730315239,
  302481471318, 302232799889, 301984124313, 301735599266, 301487069868, 301238713105, 300990351711, 300742141281,
  300493926106, 300245883837, 299997836632, 299749940838, 299502039913, 299254312175, 299006579117, 298758997941,
  298511411255, 298264062527, 298016708117, 297769505772, 297522297558, 297275262727, 297028221847, 296781333401,
  296534438723, 296287717467, 296040989803, 295794415085, 295547833780, 295301426252, 295055011965, 294808751113,
  294562483327, 294316389595, 294070288759, 293824341871, 293578387709, 293332671978, 293086948821, 292841379868
]

private def row71 : Array Nat := #[
  292595803322, 292350401259, 292104991442, 291859736327, 291614473294, 291369384964, 291124288400, 290879347011,
  290634397387, 290389622699, 290144839510, 289900212017, 289655575976, 289411115113, 289166645553, 288922332141,
  288678009881, 288433927701, 288189836538, 287945901949, 287701958228, 287458190430, 287214413357, 286970793325,
  286727163790, 286483710340, 286240247331, 285996941915, 285753626796, 285510487968, 285267339303, 285024348785,
  284781348292, 284538524339, 284295690276, 284053014888, 283810329257, 283567886530, 283325433443, 283083139444,
  282840834955, 282598707997, 282356570423, 282114592448, 281872603730, 281630792689, 281388970782, 281147308975,
  280905636177, 280664141219, 280422635152, 280181289808, 279939933233, 279698754783, 279457564986, 279216536489,
  278975496527, 278734629354, 278493755874, 278253035607, 278012308929, 277771758759, 277531202079, 277290799243
]

private def row72 : Array Nat := #[
  277050389796, 276810157200, 276569917810, 276329832911, 276089741206, 275849826826, 275609905547, 275370139416,
  275130366290, 274890770968, 274651168559, 274411721976, 274172268212, 273933059533, 273693843595, 273454783852,
  273215716758, 272976828034, 272737931871, 272499192468, 272260445538, 272021877196, 271783301243, 271544882759,
  271306456577, 271068209526, 270829954694, 270591858015, 270353753472, 270115828515, 269877895616, 269640121570,
  269402339499, 269164803831, 268927260071, 268689875593, 268452482944, 268215270654, 267978050116, 267740989542,
  267503920643, 267267032495, 267030135949, 266793400017, 266556655612, 266320092352, 266083520434, 265847109824,
  265610690600, 265374452920, 265138206557, 264902122126, 264666028941, 264430184604, 264194331455, 263958640825,
  263722941315, 263487424416, 263251898573, 263016535878, 262781164089, 262545975221, 262310777282, 262075743206
]

private def row73 : Array Nat := #[
  261840699995, 261605840056, 261370970922, 261136266367, 260901552556, 260667022411, 260432482952, 260198108753,
  259963725179, 259729594025, 259495453451, 259261478692, 259027494456, 258793695171, 258559886354, 258326244014,
  258092592087, 257859125388, 257625649051, 257392339835, 257159020926, 256925887539, 256692744409, 256459769169,
  256226784136, 255993985037, 255761176096, 255528535762, 255295885538, 255063416028, 254830942024, 254598628392,
  254366310230, 254134176564, 253902038335, 253670061244, 253438079554, 253206282827, 252974481378, 252742841849,
  252511197655, 252279739020, 252048275690, 251816975067, 251585669715, 251354550522, 251123426570, 250892466132,
  250661500901, 250430791408, 250200077099, 249969526785, 249738971625, 249508603404, 249278230307, 249048021890,
  248817808567, 248587782506, 248357751512, 248127886027, 247898015581, 247668333050, 247438645531, 247209124320
]

private def row74 : Array Nat := #[
  246979598094, 246750260345, 246520917556, 246291741890, 246062561158, 245833637938, 245604709632, 245375948977,
  245147183211, 244918606886, 244690025427, 244461612407, 244233194228, 244004965974, 243776732539, 243548668297,
  243320598851, 243092719816, 242864835554, 242637121310, 242409401817, 242181873225, 241954339364, 241726976214,
  241499607774, 241272499709, 241045386338, 240818444353, 240591497042, 240364741868, 240137981351, 239911392941,
  239684799079, 239458397744, 239231991028, 239005757225, 238779518022, 238553471773, 238327420109, 238101542161,
  237875658780, 237649968821, 237424273414, 237198752488, 236973226098, 236747964035, 236522696497, 236297604070,
  236072506153, 235847603093, 235622694527, 235397961813, 235173223579, 234948680542, 234724131973, 234499759974,
  234275382429, 234051200434, 233827012880, 233603002742, 233378987033, 233155167348, 232931342081, 232707695018
]

private def row75 : Array Nat := #[
  232484042360, 232037118438, 231590534062, 231144338958, 230698485073, 230253021585, 229807901014, 229363172070,
  228918787751, 228474796368, 228031151349, 227588042521, 227145281113, 226702914371, 226260896523, 225819274066,
  225378002276, 224937127275, 224496604647, 224056480015, 223616709489, 223177478973, 222738603689, 222300128464,
  221862010138, 221424292905, 220986934165, 220549977549, 220113381156, 219677187924, 219241356375, 218806070772,
  218371148255, 217936631475, 217502479379, 217068733835, 216635354560, 216202382727, 215769778831, 215337583348,
  214905757387, 214474485439, 214043584301, 213613094516, 213182977065, 212753271661, 212323940068, 211895021239,
  211466477953, 211038348395, 210610595990, 210183252118, 209756279602, 209329729466, 208903552431, 208477798947,
  208052420325, 207627466525, 207202889353, 206778738348, 206354965760, 205931766185, 205508946088, 205086553894
]

private def row76 : Array Nat := #[
  204664542766, 204242960414, 203821760846, 203400991315, 202980606293, 202560652514, 202141084993, 201722094147,
  201303490656, 200885320419, 200467539206, 200050192255, 199633235913, 199216714832, 198800586080, 198384893589,
  197969594862, 197554878478, 197140557207, 196726674669, 196313188810, 195900142438, 195487494291, 195075286455,
  194663478468, 194252111696, 193841146306, 193430770949, 193020798178, 192611269404, 192202144674, 191793464545,
  191385190004, 190977360759, 190569938621, 190162962571, 189756395162, 189350268406, 188944544247, 188539274767,
  188134409543, 187730000058, 187325996500, 186922449842, 186519310778, 186116629844, 185714358194, 185312694490,
  184911440985, 184510647059, 184110264806, 183710342863, 183310834193, 182911786958, 182513154600, 182114984741,
  181717231381, 181320088759, 180923363568, 180527102557, 180131260509, 179735883489, 179340926873, 178946436122
]

private def row77 : Array Nat := #[
  178552367349, 178158765364, 177765586761, 177373023623, 176980884909, 176589215001, 176197970921, 175807196215,
  175416848717, 175026971230, 174637522409, 174248544310, 173859996236, 173472070315, 173084575417, 172697553630,
  172310964139, 171924848157, 171539165831, 171153957498, 170769184153, 170384885383, 170001022941, 169617629313,
  169234665637, 168852184826, 168470135429, 168088569743, 167707436941, 167326788792, 166946574993, 166566846857,
  166187554555, 165808900105, 165430682160, 165052950838, 164675657382, 164298851117, 163922483998, 163546604885,
  163171166303, 162796216554, 162421708736, 162047840214, 161674414294, 161301478378, 160928986366, 160556984957,
  160185428660, 159814363549, 159443744891, 159073618090, 158703938904, 158334902364, 157966314212, 157598219403,
  157230574141, 156863422526, 156496721590, 156130514670, 155764759638, 155399499067, 155034691490, 154670531840
]

private def row78 : Array Nat := #[
  154306825898, 153943616258, 153580861342, 153218602846, 152856800176, 152495494132, 152134644983, 151774292762,
  151414398513, 151054995222, 150696043150, 150337595835, 149979600938, 149622111361, 149265075405, 148908545430,
  148552470274, 148196901825, 147841789407, 147487337700, 147133342392, 146779854143, 146426823381, 146074299954,
  145722235013, 145370677933, 145019580446, 144668991353, 144318862973, 143969395129, 143620388360, 143271890538,
  142923854810, 142576328329, 142229264863, 141882710928, 141536621063, 141191041098, 140845926076, 140501473317,
  140157485960, 139814009364, 139470999039, 139128499470, 138786467011, 138444945369, 138103891752, 137763349178,
  137423275514, 137083867770, 136744929255, 136406502906, 136068546504, 135731102072, 135394128392, 135057666573,
  134721676276, 134386197831, 134051191683, 133716691034, 133382655543, 133049139187, 132716088890, 132383557977
]

private def row79 : Array Nat := #[
  132051494027, 131719949810, 131388873453, 131058317243, 130728229805, 130398817816, 130069874637, 129741451301,
  129413497559, 129086063619, 128759099969, 128432656329, 128106683784, 127781231467, 127456251060, 127131944205,
  126808109291, 126484794503, 126161952369, 125839630343, 125517781587, 125196452904, 124875598240, 124555263707,
  124235403888, 123916217644, 123597506112, 123279314914, 122961598989, 122644403071, 122327682960, 122011482596,
  121695758646, 121380554351, 121065827048, 120751775294, 120438200519, 120125145874, 119812568618, 119500510974,
  119188931216, 118877870641, 118567288416, 118257225044, 117947640491, 117638568069, 117329966958, 117021891405,
  116714287757, 116407209603, 116100603952, 115794523828, 115488916801, 115183835400, 114879227703, 114575301773,
  114271849256, 113968921409, 113666467456, 113364537814, 113063082457, 112762151307, 112461694943, 112161762690
]

private def row80 : Array Nat := #[
  111862305737, 111563526960, 111265223238, 110967442963, 110670138104, 110373356279, 110077050182, 109781266773,
  109485959541, 109191174744, 108896866518, 108603234832, 108310079394, 108017445959, 107725289033, 107433653475,
  107142494658, 106851856641, 106561695676, 106272055109, 105982891876, 105694405529, 105406396186, 105118907092,
  104831895115, 104545402562, 104259387327, 103973890785, 103688871729, 103404370732, 103120347397, 102836835063,
  102553792548, 102271274235, 101989226045, 101707701692, 101426647771, 101146117422, 100866057808, 100586521571,
  100307456388, 100029071165, 99751156399, 99473763443, 99196841137, 98920439987, 98644509595, 98369100005,
  98094161474, 97819743316, 97545796360, 97272524205, 96999722709, 96727440325, 96455628679, 96184335443,
  95913512978, 95643208290, 95373374542, 95104058034, 94835212582, 94567038769, 94299335397, 94032148249
]

private def row81 : Array Nat := #[
  93765431528, 93499230114, 93233499083, 92968282511, 92703536361, 92439303988, 92175542046, 91912450609,
  91649828985, 91387720424, 91126081520, 90864954580, 90604297229, 90344150836, 90084473934, 89825307085,
  89566609638, 89308414895, 89050681425, 88793463632, 88536707154, 88280465720, 88024685650, 87769420093,
  87514615945, 87260325849, 87006497222, 86753339347, 86500642072, 86248456743, 85996731954, 85745518269,
  85494765005, 85244522161, 84994739760, 84745467092, 84496654760, 84248506642, 84000818052, 83753637413,
  83506916134, 83260701853, 83014946717, 82769697695, 82524907743, 82280623120, 82036797439, 81793631486,
  81550923605, 81308719533, 81066973280, 80825729673, 80584943604, 80344659091, 80104831916, 79865505376,
  79626635949, 79388423834, 79150667968, 78913411535, 78676610963, 78440308488, 78204461578, 77969111525
]

private def row82 : Array Nat := #[
  77734216708, 77499817613, 77265873436, 77032417399, 76799407921, 76566899336, 76334837129, 76103274957,
  75872158989, 75641542300, 75411371641, 75181699575, 74952473381, 74723902336, 74495776065, 74268145831,
  74040960095, 73814269362, 73588022862, 73362270437, 73136961988, 72912146714, 72687775097, 72464050951,
  72240769438, 72017978883, 71795630585, 71573772085, 71352355424, 71131427467, 70910941072, 70690942391,
  70471384941, 70252469381, 70033993972, 69816004344, 69598454417, 69381388908, 69164762623, 68948619469,
  68732915144, 68517692833, 68302908932, 68088763460, 67875055336, 67661827628, 67449036689, 67236724642,
  67024848881, 66813450583, 66602488058, 66392001673, 66181950559, 65972367824, 65763211824, 65554536765,
  65346288080, 65138519294, 64931176532, 64724312733, 64517874605, 64311914578, 64106379888, 63901479527
]

private def row83 : Array Nat := #[
  63697003227, 63493002113, 63289424613, 63086321094, 62883640753, 62681433295, 62479648590, 62278335774,
  62077445244, 61877180472, 61677336774, 61477962336, 61279008434, 61080522467, 60882456458, 60684857132,
  60487677326, 60290963053, 60094667814, 59898991909, 59703733798, 59508938967, 59314561325, 59120645449,
  58927146133, 58734107144, 58541484171, 58349320259, 58157571797, 57966438411, 57775719259, 57585457270,
  57395608795, 57206215814, 57017235721, 56828709551, 56640595615, 56452934141, 56265684261, 56078878953,
  55892476581, 55706531182, 55520988223, 55335901061, 55151215852, 54966985371, 54783156358, 54599781079,
  54416806803, 54234442058, 54052476909, 53870962319, 53689846751, 53509180410, 53328912531, 53149092657,
  52969670696, 52790695624, 52612117875, 52434140449, 52256559012, 52079421593, 51902679509, 51726380001
]

private def row84 : Array Nat := #[
  51550475206, 51375011619, 51199942121, 51025312568, 50851076503, 50677433742, 50504183116, 50331369959,
  50158948223, 49986962334, 49815367131, 49644206230, 49473435365, 49303097433, 49133148865, 48963788790,
  48794816763, 48626275561, 48458121585, 48290396670, 48123058255, 47956147234, 47789621964, 47623522530,
  47457808111, 47292511561, 47127591293, 46963101170, 46798986740, 46635301190, 46471990754, 46309108039,
  46146599865, 45984518329, 45822810781, 45661685215, 45500932144, 45340602369, 45180644431, 45021108376,
  44861943515, 44703199234, 44544825516, 44386871183, 44229286745, 44072274685, 43915631110, 43759403896,
  43603544437, 43448099825, 43293022272, 43138358126, 42984060340, 42830174629, 42676654606, 42523699586,
  42371108834, 42218927543, 42067109740, 41915699712, 41764652406, 41614011300, 41463732166, 41313857767
]

private def row85 : Array Nat := #[
  41164344605, 41015391313, 40866797881, 40718606957, 40570775013, 40423343756, 40276270695, 40129596599,
  39983279892, 39837360539, 39691797784, 39546624379, 39401798803, 39257374770, 39113297925, 38969621306,
  38826291245, 38683360203, 38540775094, 38398587875, 38256745986, 38115456944, 37974511698, 37833960915,
  37693753225, 37553938543, 37414466267, 37275385654, 37136646775, 36998298324, 36860290896, 36722826534,
  36585701751, 36448964304, 36312565667, 36176552818, 36040878046, 35905587589, 35770634475, 35636064311,
  35501830785, 35368132809, 35234770022, 35101787518, 34969139392, 34836869835, 34704933862, 34573374857,
  34442148658, 34311297935, 34180779257, 34050790889, 33921133169, 33791848657, 33662893890, 33534310490,
  33406056028, 33278171194, 33150614470, 33023425744, 32896564318, 32770062946, 32643880098, 32518069394
]

private def row86 : Array Nat := #[
  32392576553, 32267454523, 32142649712, 32018214491, 31894095847, 31770345651, 31646911415, 31524000360,
  31401403725, 31279172102, 31157254185, 31035699817, 30914458457, 30793579296, 30673012459, 30552806581,
  30432912309, 30313531458, 30194460772, 30075747953, 29957344525, 29839297414, 29721558957, 29604175344,
  29487099649, 29370377434, 29253962427, 29138053374, 29022450092, 28907197635, 28792250138, 28677651759,
  28563357546, 28449410856, 28335767557, 28222470297, 28109475670, 27996981838, 27884789258, 27772940474,
  27661392046, 27550185581, 27439278676, 27328712006, 27218444075, 27108514763, 26998883389, 26889582704,
  26780571194, 26671902472, 26563522275, 26455483550, 26347732715, 26240322148, 26133198843, 26026414681,
  25919917176, 25813913593, 25708195157, 25602812479, 25497714248, 25392950333, 25288470185, 25184323024
]

private def row87 : Array Nat := #[
  25080458965, 24976926675, 24873676839, 24770911352, 24668426858, 24566271102, 24464395589, 24362847289,
  24261578516, 24160635511, 24059971320, 23959631558, 23859569926, 23759985388, 23660677579, 23561691617,
  23462981601, 23364591754, 23266477086, 23168681023, 23071159393, 22973954914, 22877024139, 22780565541,
  22684379309, 22588508067, 22492908327, 22397621780, 22302605969, 22207901657, 22113467294, 22019342849,
  21925487586, 21831934335, 21738641519, 21645662878, 21552944055, 21460538130, 21368391423, 21276556450,
  21184980100, 21093714400, 21002706756, 20912164988, 20821879819, 20731902013, 20642180147, 20552764245,
  20463603639, 20374747712, 20286146456, 20197848707, 20109805019, 20022217959, 19934883558, 19847849742,
  19761067877, 19674585116, 19588353635, 19502419858, 19416736690, 19331349937, 19246213152, 19161526092
]

private def row88 : Array Nat := #[
  19077087662, 18992943182, 18909046595, 18825442328, 18742085234, 18659018945, 18576199130, 18493668716,
  18411384095, 18329544662, 18247949750, 18166642213, 18085578422, 18004800252, 17924265072, 17844013871,
  17764004923, 17684278426, 17604793465, 17525583068, 17446605468, 17367914719, 17289456201, 17211283312,
  17133342106, 17055685421, 16978259876, 16901117826, 16824206399, 16747734704, 16671492250, 16595530144,
  16519796673, 16444342208, 16369115789, 16294167150, 16219445987, 16145001490, 16070783915, 15996997261,
  15923436205, 15850149039, 15777086817, 15704297065, 15631731644, 15559437352, 15487366778, 15415566104,
  15343988565, 15272835513, 15201904338, 15131240754, 15060798368, 14990622002, 14920666176, 14850974915,
  14781503554, 14712295418, 14643306560, 14574738154, 14506387841, 14438298888, 14370427313, 14302815404
]

private def row89 : Array Nat := #[
  14235420180, 14168283041, 14101361912, 14034697403, 13968248249, 13902047827, 13836054005, 13770321397,
  13704794882, 13639528428, 13574467580, 13509665752, 13445069049, 13380730411, 13316596443, 13252878557,
  13189364051, 13126104625, 13063048036, 13000245254, 12937644782, 12875296959, 12813150940, 12751256527,
  12689563426, 12628278132, 12567192921, 12506356744, 12445720073, 12385331048, 12325140969, 12265197264,
  12205451957, 12145951864, 12086649651, 12027749380, 11969045828, 11910585358, 11852320997, 11794298213,
  11736470945, 11678883866, 11621491730, 11564338511, 11507379678, 11450819366, 11394452353, 11338322582,
  11282385465, 11226683959, 11171174482, 11115899100, 11060815139, 11005963874, 10951303442, 10896867784,
  10842614139, 10788598033, 10734763501, 10681165426, 10627748504, 10574567073, 10521566380, 10468800296
]

private def row90 : Array Nat := #[
  10416214562, 10364024296, 10312013192, 10260233897, 10208633289, 10157263284, 10106071508, 10055109250,
  10004324780, 9953768858, 9903390300, 9853399554, 9803585046, 9753996706, 9704584096, 9655396332,
  9606383806, 9557594924, 9508980799, 9460589229, 9412371967, 9364537315, 9316875919, 9269435144,
  9222167082, 9175118200, 9128241505, 9081582670, 9035095515, 8988825016, 8942725710, 8897006320,
  8851457149, 8806123166, 8760958825, 8716008102, 8671226463, 8626656988, 8582256057, 8538065954,
  8494043875, 8450224609, 8406564409, 8363120188, 8319834660, 8276764100, 8233851877, 8191153731,
  8148613582, 8106286729, 8064117539, 8022326787, 7980692623, 7939269124, 7898001805, 7856944012,
  7816042006, 7775348510, 7734810425, 7694479954, 7654304535, 7614500599, 7574850707, 7535406251
]

private def row91 : Array Nat := #[
  7496115393, 7457028711, 7418095201, 7379364730, 7340787014, 7302411316, 7264187986, 7226331716,
  7188626882, 7151122347, 7113768770, 7076614107, 7039609941, 7002803428, 6966146969, 6929687021,
  6893376702, 6857431606, 6821635289, 6786034245, 6750581465, 6715322439, 6680211183, 6645292278,
  6610520667, 6575940125, 6541506418, 6507255584, 6473142387, 6439225786, 6405446509, 6371862883,
  6338416282, 6305164512, 6272049486, 6239128584, 6206344147, 6173925341, 6141642052, 6109550456,
  6077594027, 6045828213, 6014197230, 5982755910, 5951449102, 5920331126, 5889347360, 5858723084,
  5828232138, 5797928059, 5767756923, 5737771448, 5707918544, 5678250219, 5648714105, 5619361607,
  5590140989, 5561276350, 5532542791, 5503991360, 5475570586, 5447330600, 5419220865, 5391290702
]

private def row92 : Array Nat := #[
  5363490401, 5335868582, 5308376253, 5281239105, 5254230735, 5227399861, 5200697306, 5174170760,
  5147772090, 5121548063, 5095451489, 5069528316, 5043732189, 5018100995, 4992587253, 4967252913,
  4942035759, 4916997120, 4892075416, 4867331468, 4842704219, 4818254086, 4793920420, 4769944662,
  4746084564, 4722399360, 4698829511, 4675433525, 4652152604, 4629044645, 4606051476, 4583230499,
  4560524052, 4538170339, 4515930422, 4493860960, 4471904951, 4450118226, 4428444627, 4406939271,
  4385546722, 4364321501, 4343208798, 4322446430, 4301795931, 4281311525, 4260938608, 4240730467,
  4220633451, 4200700023, 4180877372, 4161217253, 4141667579, 4122468733, 4103379778, 4084452654,
  4065635003, 4046977705, 4028429477, 4010040251, 3991759709, 3973636947, 3955622501, 3937756884
]

private def row93 : Array Nat := #[
  3919989381, 3902386268, 3884881036, 3867539350, 3850295326, 3833214140, 3816230411, 3799408942,
  3782684725, 3766316993, 3750045869, 3733935005, 3717920477, 3702065208, 3686306015, 3670705220,
  3655200255, 3639852962, 3624601269, 3609702063, 3594897888, 3580249902, 3565696635, 3551298400,
  3536994587, 3522844788, 3508789119, 3494886580, 3481077911, 3467620710, 3454256904, 3441045280,
  3427926700, 3414958982, 3402083973, 3389358644, 3376725702, 3364241400, 3351849178, 3339810541,
  3327863615, 3316064956, 3304357619, 3292797048, 3281327424, 3270003201, 3258769564, 3247680102,
  3236680880, 3225816195, 3215030648, 3204396696, 3193841668, 3183437421, 3173111896, 3162936488,
  3152839614, 3142892330, 3133023389, 3123517410, 3114089320, 3104809062, 3095606439, 3086550659
]

private def row94 : Array Nat := #[
  3077572273, 3068739890, 3059984674, 3051374773, 3042841822, 3034669250, 3026573253, 3018621364,
  3010745760, 3003013097, 2995356440, 2987841711, 2980402712, 2973104773, 2965882321, 2959020895,
  2952234681, 2945588897, 2939017996, 2932586173, 2926228917, 2920009539, 2913864423, 2907856138,
  2901921826, 2896352614, 2890857214, 2885498640, 2880213511, 2875063650, 2869986878, 2865043962,
  2860173794, 2855436223, 2850771073, 2846227855, 2841744692, 2837402623, 2833120407, 2828978489,
  2824896236, 2820953650, 2817070550, 2813326641, 2809642037, 2806336382, 2803089785, 2799980856,
  2796930749, 2794017311, 2791162470, 2788443468, 2785782851, 2783257410, 2780790153, 2778700775,
  2776669409, 2774772283, 2772932900, 2771226554, 2769577693, 2768060836, 2766601206, 2765272711
]

private def row95 : Array Nat := #[
  2764001218, 2763110024, 2762275755, 2761572306, 2760925481, 2760408055, 2759946961, 2759614016,
  2759337125, 2759187303, 2759093267, 2759385654, 2759733855, 2760209486, 2760740594, 2761397470,
  2762109499, 2762945799, 2763836939, 2764851026, 2765919653, 2767099193, 2768319253, 2769672138,
  2771065368, 2772590628, 2774156068, 2775852928, 2777589814, 2779457695, 2781365457, 2783678144,
  2786030630, 2788512739, 2791034447, 2793684746, 2796374451, 2799191906, 2802048586, 2805032365,
  2808055198, 2811483089, 2814950021, 2818543307, 2822175407, 2825932589, 2829728369, 2833648152,
  2837606313, 2841687585, 2845807050, 2850335401, 2854902006, 2859591630, 2864319256, 2869168374,
  2874055252, 2879062292, 2884106859, 2889270450, 2894471348, 2900088888, 2905743874, 2911518503
]

private def row96 : Array Nat := #[
  2917330302, 2923259937, 2929226476, 2935309233, 2941428637, 2947662839, 2953933441, 2960305140,
  2966697256, 2973215690, 2979754428, 2986418667, 2993103106, 2999912442, 3006741878, 3013695820,
  3020669767, 3028082683, 3035515615, 3043071687, 3050647649, 3058345658, 3066063438, 3073902392,
  3081761002, 3089740132, 3097738811, 3106177002, 3114634788, 3123212380, 3131809427, 3140524914,
  3149259722, 3158111822, 3166983102, 3175970739, 3184977449, 3194428078, 3203897865, 3213483980,
  3223089101, 3232808889, 3242547537, 3252399417, 3262270016, 3272252634, 3282253837, 3292707470,
  3303179812, 3313764891, 3324368515, 3335082900, 3345815670, 3356657442, 3367517448, 3378484923,
  3389470486, 3411625484, 3434022060, 3456658515, 3479533636, 3502646688, 3526713832, 3551015836
]

private def row97 : Array Nat := #[
  3575550376, 3600315627, 3625310258, 3651259008, 3677435441, 3703836619, 3730460098, 3757303931,
  3785110000, 3813136165, 3841378836, 3869834933, 3898501879, 3928147757, 3958005813, 3988071767,
  4018341831, 4048812731, 4079429598, 4110237451, 4141234831, 4172420800, 4203794937, 4236159579,
  4268708855, 4301440641, 4334353350, 4367445925, 4401527594, 4435787024, 4470221437, 4504828596,
  4539606789, 4575381212, 4611326050, 4647437846, 4683713691, 4720151213, 4757601102, 4795213681,
  4832984772, 4870910731, 4908988457, 4947157978, 4985469448, 5023921701, 5062514115, 5101246611,
  5141001226, 5180891774, 5220916388, 5261073761, 5301363145, 5342671157, 5384108521, 5425672687,
  5467361663, 5509174012, 5552010507, 5594969260, 5638047010, 5681241068, 5724549308, 5768896619
]

private def row98 : Array Nat := #[
  5813358676, 5857931472, 5902611555, 5947396043, 5992220477, 6037139639, 6082152658, 6127259243,
  6172459646, 6218706369, 6265042090, 6311465206, 6357974692, 6404570096, 6452206064, 6499924705,
  6547723705, 6595601325, 6643556395, 6692555700, 6741630807, 6790778667, 6839996818, 6889283378,
  6939627613, 6990040328, 7040517707, 7091056507, 7141654064, 7192242084, 7242879361, 7293565296,
  7344299876, 7395083636, 7446929630, 7498819365, 7550751485, 7602725217, 7654740370, 7707809818,
  7760916877, 7814059454, 7867236045, 7920445716, 7974711518, 8029008230, 8083333007, 8137683601,
  8192058347, 8247501126, 8302967642, 8358454266, 8413957950, 8469476234, 8524937599, 8580404237,
  8635875780, 8691352447, 8746835009, 8803387561, 8859940012, 8916491218, 8973040624, 9029588254
]

private def row99 : Array Nat := #[
  9087195964, 9144797574, 9202391190, 9259975506, 9317549792, 9376184296, 9434806119, 9493412598,
  9552001673, 9610571869, 9670212717, 9729833815, 9789431706, 9849003521, 9908546977, 9967987907,
  10027391306, 10086756997, 10146085389, 10205377441, 10265739727, 10326059197, 10386334886, 10446566417,
  10506753994, 10568000184, 10629197645, 10690344653, 10751440070, 10812483337, 10874583852, 10936629137,
  10998616694, 11060544624, 11122411614, 11185344950, 11248216065, 11311021659, 11373759020, 11436426023,
  11498946298, 11561387179, 11623748648, 11686031264, 11748236138, 11811504860, 11874688962, 11937787631,
  12000800637, 12063728330, 12127706814, 12191594829, 12255390799, 12319093730, 12382703205, 12447360814,
  12511921522, 12576382975, 12640743417, 12705001673, 12770315989, 12835526481, 12900629997, 12965623964
]

private def row100 : Array Nat := #[
  13030506399, 13095199140, 13159771441, 13224223410, 13288555737, 13352769649, 13418035368, 13483175473,
  13548189282, 13613076694, 13677838177, 13743637236, 13809304901, 13874839727, 13940240849, 14005507970,
  14071808934, 14137972152, 14203995402, 14269877057, 14335616067, 14402395842, 14469031037, 14535518634,
  14601856194, 14668041859, 14733996034, 14799789533, 14865422580, 14930895972, 14996211059, 15062561238,
  15128745645, 15194763717, 15260615463, 15326301458, 15393007392, 15459541870, 15525903570, 15592091742,
  15658106198, 15725135997, 15791988101, 15858660413, 15925151428, 15991460211, 16058790434, 16125936254,
  16192894785, 16259663715, 16326241310, 16392546843, 16458652395, 16524558293, 16590265432, 16655775252,
  16722299750, 16788619292, 16854733425, 16920642262, 16986346476, 17053049532, 17119542091, 17185822947
]

private def row101 : Array Nat := #[
  17251891463, 17317747556, 17384597235, 17451230340, 17517644901, 17583839532, 17649813410, 17716786322,
  17783536133, 17850060095, 17916356024, 17982422304, 18048177344, 18113694242, 18178973429, 18244015890,
  18308823154, 18374621929, 18440177769, 18505490332, 18570559833, 18635387043, 18701189463, 18766743614,
  18832048410, 18897103326, 18961908383, 19027682931, 19093203362, 19158467836, 19223475090, 19288224414,
  19353948198, 19419411591, 19484611984, 19549547326, 19614216127, 19678536151, 19742581318, 19806352158,
  19869849751, 19933075713, 19997268175, 20061181238, 20124814673, 20188168802, 20251244493, 20315270126,
  20379011307, 20442467074, 20505637018, 20568521271, 20632349468, 20695887678, 20759134206, 20822087899,
  20884748171, 20948357043, 21011669977, 21074684511, 21137398735, 21199811293, 21261839500, 21323557925
]

private def row102 : Array Nat := #[
  21384967206, 21446068525, 21506863587, 21568599160, 21630020744, 21691128230, 21751922052, 21812403182,
  21873808201, 21934894539, 21995661367, 22056108401, 22116235890, 22177281163, 22238002611, 22298398680,
  22358468358, 22418211185, 22478876300, 22539212051, 22599216135, 22658886789, 22718222801, 22777141206,
  22835717084, 22893951188, 22951844807, 23009399744, 23067869049, 23125992037, 23183768729, 23241199677,
  23298285969, 23356270118, 23413903704, 23471186041, 23528116978, 23584696888, 23642168610, 23699285098,
  23756044955, 23812447312, 23868491850, 23925432701, 23982013276, 24038231442, 24094085598, 24149574681,
  24204615593, 24259283810, 24313580209, 24367506195, 24421063679, 24475509999, 24529580335, 24583274845,
  24636594214, 24689539649, 24743357686, 24796796022, 24849854123, 24902531981, 24954830104, 25007994993
]

private def row103 : Array Nat := #[
  25060776067, 25113172091, 25165182355, 25216806689, 25269302425, 25321409884, 25373127110, 25424452673,
  25475385674, 25525843004, 25575900438, 25625558989, 25674820185, 25723686056, 25773416554, 25822744449,
  25871670047, 25920194173, 25968318165, 26017290973, 26065858070, 26114019082, 26161774155, 26209123948,
  26257317078, 26305101014, 26352474699, 26399437588, 26445989668, 26493389977, 26540377285, 26586949828,
  26633106358, 26678846145, 26724086177, 26768902449, 26813296118, 26857268845, 26900822787, 26945219115,
  26989189630, 27032734797, 27075855588, 27118553481, 27162078506, 27205175288, 27247843627, 27290083830,
  27331896709, 27374531708, 27416735686, 27458507770, 27499847591, 27540755302, 27582490404, 27623791402,
  27664656730, 27705085328, 27745076651, 27784547863, 27823575121, 27862159730, 27900303494, 27938008703
]

private def row104 : Array Nat := #[
  27976536599, 28014619204, 28052257147, 28089451559, 28126204064, 28163764671, 28200878298, 28237544924,
  28273765024, 28309539573, 28346117790, 28382247011, 28417926553, 28453156233, 28487936377, 28523525938,
  28558664203, 28593349809, 28627581893, 28661360098, 28694601840, 28727383379, 28759706177, 28791572189,
  28822983844, 28855201529, 28886958447, 28918255397, 28949093670, 28979475047, 29010648639, 29041360566,
  29071610988, 29101400558, 29130730417, 29160848724, 29190504160, 29219696238, 29248424961, 29276690838,
  29305751478, 29334347771, 29362478567, 29390143203, 29417341513, 29443991219, 29470168644, 29495875413,
  29521113632, 29545885875, 29571450960, 29596544010, 29621166001, 29645318389, 29669003113, 29693467712,
  29717460208, 29740980949, 29764030766, 29786610968, 29809968026, 29832852617, 29855264456, 29877203738
]

private def row105 : Array Nat := #[
  29898671151, 29920922371, 29942700508, 29964004624, 29984834262, 30005189448, 30024988262, 30044307046,
  30063147586, 30081512144, 30099403439, 30118078202, 30136274017, 30153992036, 30171233884, 30188001656,
  30205540843, 30222601866, 30239185261, 30255292038, 30270923679, 30287324518, 30303247694, 30318693123,
  30333661190, 30348152766, 30363421185, 30378212202, 30392525090, 30406359596, 30419715940, 30432512569,
  30444825831, 30456657679, 30468010525, 30478887236, 30490542121, 30501715574, 30512408919, 30522623950,
  30532362917, 30542868969, 30552895233, 30562442431, 30571511751, 30580104843, 30589463651, 30598344045,
  30606746136, 30614670499, 30622118183, 30630339965, 30638084472, 30645351187, 30652140055, 30658451490,
  30664204311, 30669474863, 30674265256, 30678578054, 30682416266, 30687031634, 30691167514, 30694825402
]

private def row106 : Array Nat := #[
  30698007253, 30700715472, 30704190753, 30707189046, 30709711256, 30711758744, 30713333323, 30715674476,
  30717540878, 30718932835, 30719851105, 30720296910, 30721518434, 30722267219, 30722542948, 30722345762,
  30721676259, 30720453629, 30718754202, 30716580242, 30713934460, 30710820000, 30708486077, 30705678971,
  30702400344, 30698652304, 30694437406, 30690993964, 30687080676, 30682698624, 30677849335, 30672534777,
  30667992083, 30662982624, 30657506891, 30651565817, 30645160792, 30639537556, 30633450413, 30626899240,
  30619884365, 30612406562, 30604385367, 30595897102, 30586944175, 30577529435, 30567656151, 30558571244,
  30549023682, 30539015285, 30528548307, 30517625441, 30507482886, 30496881822, 30485823494, 30474309586,
  30462342215, 30451156465, 30439516095, 30427421769, 30414874586, 30401876092, 30389669933, 30377012820
]

private def row107 : Array Nat := #[
  30363904815, 30350346420, 30336338575, 30321801138, 30306810420, 30291368965, 30275479747, 30259146154,
  30243613233, 30227632210, 30211205047, 30194334136, 30177022295, 30160504072, 30143542655, 30126139443,
  30108296263, 30090015368, 30072530297, 30054606685, 30036245356, 30017447561, 29998214993, 29979789747,
  29960930387, 29941637143, 29921910680, 29901752090, 29881081488, 29859975210, 29838435921, 29816466706,
  29794071060, 29772492791, 29750484735, 29728048983, 29705188050, 29681904867, 29659433003, 29636536969,
  29613218300, 29589478955, 29565321306, 29541978069, 29518216019, 29494036127, 29469439784, 29444428808,
  29420244516, 29395646542, 29370635271, 29345211512, 29319376495, 29293050523, 29266309988, 29239157662,
  29211596728, 29183630771, 29156503221, 29128967646, 29101026251, 29072681657, 29043936894, 29016025454
]

private def row108 : Array Nat := #[
  28987712250, 28958998939, 28929887595, 28900380694, 28871711074, 28842645688, 28813185638, 28783332432,
  28753088005, 28723693891, 28693909777, 28663736186, 28633174055, 28602224734, 28570808624, 28539002221,
  28506808386, 28474230384, 28441271871, 28409177009, 28376698969, 28343840054, 28310602972, 28276990836,
  28244238211, 28211109243, 28177605693, 28143729728, 28109483915, 28076102415, 28042351137, 28008231293,
  27973744493, 27938892765, 27904919132, 27870582046, 27835882150, 27800820487, 27765398509, 27729536612,
  27693311453, 27656725964, 27619783471, 27582487687, 27546084883, 27509326432, 27472214715, 27434752512,
  27396942993, 27360023233, 27322755155, 27285140605, 27247181826, 27208881452, 27171476461, 27133730204,
  27095643984, 27057219495, 27018458837, 26980608074, 26942422853, 26903903912, 26865052382, 26825869795
]

private def row109 : Array Nat := #[
  26786276414, 26746349132, 26706090932, 26665505186, 26624595639, 26584612361, 26544303214, 26503670640,
  26462717465, 26421446904, 26381100279, 26340435526, 26299454555, 26258159664, 26216553534, 26175877768,
  26134891330, 26093595593, 26051992316, 26010083645, 25969120575, 25927854035, 25886284838, 25844414183,
  25802243658, 25759693242, 25716840159, 25673687425, 25630238429, 25586496933, 25543718843, 25500646450,
  25457282231, 25413629041, 25369690115, 25326713126, 25283449899, 25239902384, 25196072913, 25151964192,
  25108824626, 25065406594, 25021711513, 24977741182, 24933497777, 24890239485, 24846710237, 24802910895,
  24758842702, 24714507280, 24669824147, 24624870976, 24579650787, 24534166973, 24488423286, 24443683905,
  24398683092, 24353423336, 24307907496, 24262138806, 24217373805, 24172355668, 24127086366, 24081568239
]

private def row110 : Array Nat := #[
  24035803996, 23991051444, 23946053757, 23900812374, 23855329106, 23809606137, 23764911551, 23719979556,
  23674811044, 23629407273, 23583769879, 23537817707, 23491629023, 23445206831, 23398554499, 23351675749,
  23305845937, 23259788369, 23213505523, 23167000241, 23120275731, 23074600385, 23028705724, 22982593711,
  22936266672, 22889727296, 22844245882, 22798553289, 22752650954, 22706540677, 22660224626, 22614983984,
  22569540020, 22523893624, 22478046050, 22431998919, 22385670165, 22339138814, 22292407830, 22245480535,
  22198360595, 22152337984, 22106121593, 22059713866, 22013117602, 21966335958, 21920652722, 21874784201,
  21828732327, 21782499387, 21736088024, 21690784689, 21645304251, 21599648120, 21553818061, 21507816198,
  21462940612, 21417895821, 21372682689, 21327302440, 21281756656, 21235962074, 21189998690, 21143869402
]

private def row111 : Array Nat := #[
  21097577459, 21051126449, 21005825030, 20960363596, 20914744531, 20868970566, 20823044783, 20778270551,
  20733344765, 20688269298, 20643046375, 20597678566, 20553472796, 20509123614, 20464632372, 20420000778,
  20375230884, 20331642148, 20287917849, 20244058802, 20200066171, 20155941473, 20111599922, 20067122727,
  20022512696, 19977772979, 19932907062, 19889247081, 19845460128, 19801548499, 19757514832, 19713362110,
  19670418216, 19627355689, 19584176319, 19540882239, 19497475925, 19455289866, 19412993190, 19370587169,
  19328073422, 19285453909, 19244074732, 19202592657, 19161008421, 19119323104, 19077538131, 19035566810,
  18993491857, 18951315963, 18909042154, 18866673785, 18825572111, 18784375278, 18743085469, 18701705205,
  18660237338, 18620040066, 18579755768, 18539386125, 18498933154, 18458399204, 18419148314, 18379818207
]

private def row112 : Array Nat := #[
  18340410048, 18300925343, 18261365929, 18223110738, 18184783841, 18146385870, 18107917794, 18069380918,
  18030686201, 17991918215, 17953079507, 17914172952, 17875201746, 17837562867, 17799858911, 17762091922,
  17724264274, 17686378664, 17649830390, 17613224890, 17576563708, 17539848717, 17503082117, 17467666482,
  17432201145, 17396687139, 17361125828, 17325518904, 17291285341, 17257009304, 17222691295, 17188332145,
  17153933016, 17119402003, 17084825945, 17050207218, 17015548517, 16980852854, 16947560615, 16914231168,
  16880866389, 16847468478, 16814039953, 16782021100, 16749972533, 16717895634, 16685792106, 16653663971,
  16622960454, 16592234392, 16561486662, 16530718458, 16499931301, 16470592568, 16441238167, 16411868447,
  16382484074, 16353086041, 16323578995, 16294052519, 16264508792, 16234950305, 16205379856, 16177290109
]

private def row113 : Array Nat := #[
  16149188345, 16121076249, 16092955820, 16064829369, 16038191259, 16011548205, 15984901400, 15958252354,
  15931602888, 15906458196, 15881315311, 15856174926, 15831038048, 15805905998, 15782304133, 15758710540,
  15735125389, 15711549162, 15687982661, 15664326419, 15640673317, 15617025313, 15593384665, 15569753934,
  15547688171, 15525632475, 15503588317, 15481557472, 15459542019, 15439100727, 15418676095, 15398269109,
  15377881059, 15357513543, 15338738292, 15319985979, 15301257094, 15282552434, 15263873103, 15246813247,
  15229782327, 15212780319, 15195807503, 15178864469, 15161846900, 15144851606, 15127880297, 15110934980,
  15094017952, 15078757980, 15063526667, 15048325251, 15033155264, 15018018533, 15004549764, 14991115716,
  14977717153, 14964355131, 14951031004, 14939394778, 14927799032, 14916244042, 14904730380, 14893258916
]

private def row114 : Array Nat := #[
  14883504534, 14873796120, 14864133444, 14854516575, 14844945877, 14835311384, 14825714527, 14816156758,
  14806639814, 14797165708, 14789449318, 14781776368, 14774147847, 14766565032, 14759029479, 14753264393,
  14747548237, 14741881539, 14736265113, 14730700058, 14726927371, 14723208812, 14719544438, 14715934591,
  14712379901, 14710648843, 14708976854, 14707363500, 14705808635, 14704312399, 14702758324, 14701253225,
  14699798285, 14698394957, 14697044962, 14697562457, 14698134113, 14698760669, 14699443138, 14700182800,
  14702804613, 14705485473, 14708225677, 14711025795, 14713886666, 14718653598, 14723484186, 14728378274,
  14733335980, 14738357696, 14745318840, 14752348004, 14759444564, 14766608171, 14773838748, 14781012475,
  14788242335, 14795529244, 14802874372, 14810279139, 14819670437, 14829122407, 14838635548, 14848210612
]

private def row115 : Array Nat := #[
  14857848606, 14869489676, 14881195676, 14892966687, 14904803047, 14916705345, 14930636569, 14944636723,
  14958705460, 14972842693, 14987048590, 15003318767, 15019661643, 15036076431, 15052562605, 15069119895,
  15085616294, 15102171752, 15118786931, 15135462727, 15152200268, 15171052261, 15189967187, 15208945325,
  15227987187, 15247093518, 15268332578, 15289638188, 15311010241, 15332448866, 15353954427, 15377620302,
  15401356103, 15425161330, 15449035725, 15472979262, 15499120185, 15525334197, 15551620396, 15577978119,
  15604406944, 15630765929, 15657182740, 15683657811, 15710191786, 15736785517, 15765629466, 15794534442,
  15823500536, 15852528049, 15881617494, 15912976883, 15944400265, 15975887390, 16007438219, 16039052925,
  16072966540, 16106946899, 16140993404, 16175105671, 16209283528, 16245798651, 16282383076, 16319035849
]

private def row116 : Array Nat := #[
  16355756230, 16392543693, 16429247747, 16466004434, 16502813996, 16539676860, 16576593628, 16615902524,
  16655266576, 16694685738, 16734160144, 16773690106, 16815632962, 16857633296, 16899690773, 16941805236,
  16983976712, 17028590941, 17073264784, 17117997610, 17162788971, 17207638603, 17254970060, 17302363098,
  17349816785, 17397330374, 17444903305, 17492375093, 17539890676, 17587450157, 17635053784, 17682701946,
  17732888006, 17783119717, 17833396954, 17883719732, 17934088214, 17987015894, 18039990921, 18093012936,
  18146081730, 18199197236, 18254902114, 18310655878, 18366457942, 18422307863, 18478205349, 18536731329,
  18595307599, 18653933337, 18712607867, 18771330663, 18829931013, 18888563103, 18947226946, 19005922661,
  19064650466, 19126063111, 19187508705, 19248987100, 19310498252, 19372042221, 19436292319, 19500576456
]

private def row117 : Array Nat := #[
  19564894326, 19629245727, 19693630558, 19760751376, 19827907214, 19895097606, 19962322191, 20029580711,
  20099613686, 20169682564, 20239786715, 20309925617, 20380098853, 20450125460, 20520169030, 20590229544,
  20660307038, 20730401599, 20803326270, 20876268490, 20949228157, 21022205224, 21095199695, 21171045000,
  21246908377, 21322789644, 21398688669, 21474605377, 21553401841, 21632216844, 21711050119, 21789901454,
  21868770691, 21950556815, 22032361891, 22114185567, 22196027550, 22277887598, 22686323085, 23109613188,
  23547856164, 24001189141, 24469787992, 24937197603, 25419754984, 25917543237, 26430683277, 26959333499,
  27486258358, 28028557340, 28586297647, 29159583158, 29748553905, 30335246789, 30937473845, 31555286080,
  32188769958, 32838046742, 33484486845, 34146556447, 34824290434, 35517757892, 36227061324, 36932970979
]

private def row118 : Array Nat := #[
  37654543185, 38391797110, 39144784834, 39913590464, 40678453085, 41458952169, 42255091826, 43066907776,
  43894466388, 44717545074, 45556178642, 46410357009, 47280100384, 48165458275, 49045814686, 49941592920,
  50852769698, 51779350729, 52721369687, 53657882908, 54609637660, 55576598559, 56558757920, 57556134720,
  58547519907, 59553923471, 60575299063, 61611626765, 62662912062, 63707738721, 64767322143, 65841606174,
  66930559849, 68034176386, 69130886163, 70242056994, 71367624068, 72507546560, 73661806648, 74808730536,
  75969789945, 77144912527, 78334048757, 79537170976, 80732545820, 81941704954, 83164569573, 84401082570,
  85651207617, 86893191912, 88148587521, 89417310207, 90699296347, 91994502062, 93281190937, 94580900155,
  95893541011, 97219044378, 98557359877, 99886799235, 101228853498, 102583430395, 103950456237, 105329875138
]

private def row119 : Array Nat := #[
  106700074905, 108082472971, 109476974328, 110883501607, 112301994338, 113710940805, 115131660851, 116564057500,
  118008050512, 119463575681, 120909242916, 122366253710, 123834509820, 125313928875, 126804443721, 128284804042,
  129776075179, 131278158251, 132790969432, 134314439336, 135827472862, 137350984068, 138884874005, 140429058003,
  141983465092, 143527168363, 145080917884, 146644615151, 148218175197, 149801526052, 151373919749, 152955931851,
  154547464749, 156148433667, 157758766157, 159357901944, 160966233535, 162583664610, 164210111017, 165845500297,
  167469466817, 169102213237, 170743644877, 172393678581, 174052242286, 175699170350, 177354470358, 179018049567,
  180689826148, 182369728799, 184037795773, 185713835762, 187397758211, 189089482903, 190788939605, 192476373099,
  194171390608, 195873903972, 197583834831, 199301114284, 201006195145, 202718481688, 204437888324, 206164338747
]

private def row120 : Array Nat := #[
  207897765618, 209618830280, 211346733550, 213081392553, 214822733199, 216570689902, 218306132141, 220048057636,
  221796386327, 223551046479, 225311974406, 227060246561, 228814658668, 230575133569, 232341601979, 234114002240,
  235873615924, 237639038532, 239410195855, 241187021137, 242969454843, 244738981212, 246513997867, 248294433583,
  250080224183, 251871312323, 253649381938, 255432635623, 257221005146, 259014428938, 260812851897, 262598154224,
  264388346776, 266183364306, 267983147864, 269787644618, 271578927215, 273374818440, 275175256009, 276980183587,
  278789550619, 280585618045, 282386024568, 284190710830, 285999623091, 287812713071, 289612425556, 291416219438,
  293224038239, 295035830780, 296851551039, 298653822956, 300459930124, 302269818884, 304083440579, 305900751413,
  307704549587, 309511948100, 311322896052, 313137347251, 314955260096, 316759601977, 318567320178, 320378366484
]

private def row121 : Array Nat := #[
  322192697112, 324010272607, 325814224331, 327621338879, 329431570643, 331244878187, 333061224149, 334863898535,
  336669532386, 338478082621, 340289510083, 342103779446, 343904333936, 345707654270, 347513699813, 349322433616,
  351133822329, 352931456900, 354731673029, 356534432442, 358339700325, 360147445241, 361941400309, 363737761575,
  365536493043, 367337561958, 369140938732, 370930493063, 372722286753, 374516285999, 376312460030, 378110781043,
  379895249696, 381681798985, 383470397218, 385261015535, 387053627852, 388832360152, 390613022090, 392395584000,
  394180018862, 395966302246, 397738679820, 399512843369, 401288765178, 403066419995, 404845784978, 406611219844,
  408378303988, 410147011567, 411917319027, 413689205057, 415447137790, 417206589708, 418967536767, 420729957047,
  422493830705, 424243728678, 425995022004, 427747688368, 429501707418, 431257060727, 432998416434, 434741049597
]

private def row122 : Array Nat := #[
  436484939561, 438230067483, 439976416297, 441708745771, 443442240424, 445176881203, 446912650714, 448649533202,
  450372374513, 452096274059, 453821214325, 455547179317, 457274154541, 458987066396, 460700934597, 462415743114,
  464131477304, 465848123887, 467550684318, 469254104009, 470958368361, 472663464035, 474369378927, 476061184077,
  477753755962, 479447081372, 481141148227, 482835945563, 484516608557, 486197950110, 487879958352, 489562622427,
  491245932475, 492915082392, 494584826837, 496255155241, 497926057936, 499597526137, 501254807065, 502912602450,
  504570902996, 506229700189, 507888986287, 509534056467, 511179564831, 512825503320, 514471864547, 516118641793,
  517751172839, 519384069444, 521017324757, 522650932497, 524284886944, 525904563150, 527524535806, 529144799245,
  530765348267, 532386178137, 533992695859, 535599444320, 537206419016, 538813615810, 540421030935, 542014098045
]

private def row123 : Array Nat := #[
  543607333475, 545200733869, 546794296138, 548388017470, 549967352872, 551546797382, 553126348773, 554706004994,
  556285764178, 557851097395, 559416483634, 560981921787, 562547410833, 564112949839, 571868303903, 579550605080,
  587158680160, 594691403065, 602147694087, 609526519299, 616826890131, 624047863069, 631188539477, 638248065512,
  645225632124, 652120475117, 658931875262, 665659158444, 672301695832, 678858904059, 685330245406, 691715227967,
  698013405803, 704224379064, 710347794082, 716383343428, 722330765894, 728189846457, 733960416177, 739642352042,
  745235576751, 750740058432, 756155810310, 761482890295, 766721400529, 771871486848, 776933338204, 781907186013,
  786793303451, 791592004696, 796303644108, 800928615367, 805467350557, 809920319204, 814288027278, 818571016144,
  822769861486, 826885172195, 830917589226, 834867784427, 838736459351, 842524344042, 846232195805, 849860797967
]

private def row124 : Array Nat := #[
  853410958621, 856883509370, 860279304059, 863599217516, 866844144281, 870014997350, 873112706924, 876138219159,
  879092494941, 881976508659, 884791247010, 887537707813, 890216898832, 892829836639, 895377545490, 897861056226,
  900281405198, 902639633225, 904936784565, 907173905936, 909352045542, 911472252149, 913535574178, 915543058838,
  917495751282, 919394693803, 921240925055, 923035479308, 924779385737, 926473667740, 928119342292, 929717419320,
  931268901125, 932774781822, 934236046814, 935653672303, 937028624818, 938361860784, 939654326112, 940906955825,
  942120673697, 943296391937, 944435010887, 945537418748, 946604491330, 947637091831, 948636070635, 949602265131,
  950536499556, 951439584864, 952312318603, 953155484824, 953969854003, 954756182979, 955515214915, 956247679269,
  956954291788, 957635754510, 958292755784, 958925970304, 959536059156, 960123669872, 960689436505, 961233979705
]

private def row125 : Array Nat := #[
  961757906813, 962261811962, 962746276183, 963211867527, 963659141188, 964088639640, 964500892772, 964896418042,
  965275720621, 965639293552, 965987617917, 966321162997, 966640386449, 966945734475, 967237642000, 967516532856,
  967782819958, 968036905492, 968279181101, 968510028070, 968729817516, 968938910577, 969137658599, 969326403329,
  969505477106, 969675203044, 969835895227, 969987858896, 970131390635, 970266778559, 970394302498, 970514234184,
  970626837429, 970732368308, 970831075338, 970923199656, 971008975192, 971088628844, 971162380648, 971230443944,
  971293025548, 971350325912, 971402539285, 971449853871, 971492451991, 971530510231, 971564199593, 971593685648,
  971619128677, 971640683817, 971658501198, 971672726086, 971683499013, 971690955909, 971695228235, 971696443108,
  971694723423, 971690187977, 971682951587, 971673125202, 971660816025, 971646127613, 971629159994, 971610009768
]

private def row126 : Array Nat := #[
  971588770209, 971565531370, 971540380176, 971513400522, 971484673368, 971454276824, 971422286245, 971388774314,
  971353811123, 971317464262, 971279798891, 971240877821, 971200761589, 971159508530, 971117174851, 971073814695,
  971029480213, 970984221626, 970938087292, 970891123764, 970843375851, 970794886677, 970745697737, 970695848950,
  970645378715, 970594323960, 970542720194, 970490601552, 970438000848, 970384949613, 970331478146, 970277615551,
  970223389783, 970168827686, 970113955032, 970058796558, 970003376005, 969947716149, 969891838840, 969835765031,
  969779514813, 969723107443, 969666561379, 969609894303, 969553123152, 969496264145, 969439332808, 969382344002,
  969325311943, 969268250230, 969211171867, 969154089281, 969097014351, 969039958422, 968982932325, 968925946402,
  968869010519, 968812134086, 968755326074, 968698595034, 968641949107, 968585396047, 968528943232, 968472597676
]

private def row127 : Array Nat := #[
  968416366050, 968360254690, 968304269610, 968248416519, 968192700829, 968137127666, 968081701885, 968026428079,
  967971310588, 967916353513, 967861560721, 967806935857, 967752482353, 967698203435, 967644102136, 967590181297,
  967536443581, 967482891476, 967429527307, 967376353237, 967323371280, 967270583303, 967217991033, 967165596064,
  967113399864, 967061403778, 967009609032, 966958016744, 966906627924, 966855443480, 966804464225, 966753690875,
  966703124063, 966652764334, 966602612154, 966552667914, 966502931931, 966453404454, 966404085665, 966354975685,
  966306074577, 966257382348, 966208898951, 966160624291, 966112558226, 966064700569, 966017051092, 965969609531,
  965922375583, 965875348913, 965828529155, 965781915913, 965735508768, 965689307274, 965643310966, 965597519359,
  965551931950, 965506548225, 965461367653, 965416389696, 965371613808, 965327039437, 965282666029, 965238493028
]

private def row128 : Array Nat := #[
  965194519881, 965150746037, 965107170954, 965063794100, 965020614951, 964977633002, 964934847764, 964892258769,
  964849865571, 964807667754, 964765664932, 964723856751, 964682242897, 964640823098, 964599597128, 964558564812,
  964517726032, 964477080728, 964436628911, 964396370660, 964356306135, 964316435582, 964276759338, 964237277841,
  964197991639, 964158901394, 964120007899, 964081312081, 964042815019, 964004517948, 963966422279, 963928529609,
  963890841736, 963853360676, 963816088679, 963779028249, 963742182163, 963705553491, 963669145623, 963632962291,
  963597007598, 963561286043, 963525802560, 963490562544, 963455571893, 963420837044, 963386365019, 963352163468,
  963318240722, 963284605844, 963251268687, 963218239958, 963185531286, 963153155294, 963121125676, 963089457286,
  963058166227, 963027269952, 962996787369, 962966738957, 962937146894, 962908035187, 962879429822, 962851358917
]

private def row129 : Array Nat := #[
  962823852893, 962796944658, 962770669804, 962745066815, 962720177306, 962696046263, 962672722310, 962650258003,
  962628710134, 962608140068, 962588614104, 962570203862, 962552986699, 962537046163, 962522472471, 962509363035,
  962497823015, 962487965928, 962479914282, 962473800279, 962469766548, 962467966947, 962468567411, 962471746863,
  962477698187, 962486629268, 962498764097, 962514343955, 962533628659, 962556897900, 962584452648, 962616616646,
  962653737981, 962696190736, 962744376736, 962798727355, 962859705418, 962927807163, 963003564276, 963087545980,
  963180361167, 963282660568, 963395138920, 963518537140, 963653644447, 963801300415, 963962396922, 964137879936,
  964328751094, 964536069013, 964760950257, 965004569886, 965268161500, 965553016668, 965860483648, 966191965269,
  966548915850, 966932837019, 967345272301, 967787800307, 968262026410, 968769572740, 969312066387, 969891125686
]

private def row130 : Array Nat := #[
  970508344503, 971165274457, 971863405071, 972604141887, 973388782639, 974218491685, 975094272920, 976016941561,
  976987095233, 978005084906, 979070986348, 980184572827, 981345289879, 982552233022, 983804129327, 985099323745,
  986435771050, 987811034174, 989222289576, 990666340104, 992139635608, 993638301294, 995158173542, 996694842641,
  998243701608, 999800000000
]

private def rows : Array (Array Nat) := #[
  row0, row1, row2, row3, row4, row5, row6, row7,
  row8, row9, row10, row11, row12, row13, row14, row15,
  row16, row17, row18, row19, row20, row21, row22, row23,
  row24, row25, row26, row27, row28, row29, row30, row31,
  row32, row33, row34, row35, row36, row37, row38, row39,
  row40, row41, row42, row43, row44, row45, row46, row47,
  row48, row49, row50, row51, row52, row53, row54, row55,
  row56, row57, row58, row59, row60, row61, row62, row63,
  row64, row65, row66, row67, row68, row69, row70, row71,
  row72, row73, row74, row75, row76, row77, row78, row79,
  row80, row81, row82, row83, row84, row85, row86, row87,
  row88, row89, row90, row91, row92, row93, row94, row95,
  row96, row97, row98, row99, row100, row101, row102, row103,
  row104, row105, row106, row107, row108, row109, row110, row111,
  row112, row113, row114, row115, row116, row117, row118, row119,
  row120, row121, row122, row123, row124, row125, row126, row127,
  row128, row129, row130
]

def ordinate (i : Nat) : Nat :=
  ((rows[i / 64]?).getD #[])[i % 64]?.getD 0

theorem first_ordinate : ordinate 0 = 342095042311 := by decide +kernel
theorem last_ordinate : ordinate 8345 = 999800000000 := by decide +kernel

end Peng.Table

-- Certificate.lean
/-!
The four rational windows and all knot values from the accepted Arb input.
No floating point values enter the mathematical statements.
-/
noncomputable section
namespace Peng.Cert
open Finset Real MeasureTheory

def ell := Real.log 2

lemma ell_pos : 0 < ell := Real.log_pos (by norm_num)

lemma ell_window : 69/100 < ell ∧ ell < 7/10 := by
  unfold ell
  constructor
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

structure Row where
  p : ℝ
  R : ℝ
  alpha : ℝ
  s : ℝ
  z : ℝ
  u : ℝ
  t : ℝ

def row1 : Row := ⟨(192353113 / 1000000000), (22909491433 / 1000000000), (155116247561 / 500000000), (1112457 / 1953125), (1637997 / 1250000), (-783186017 / 500000000), (-257538089 / 250000000)⟩

def row2 : Row := ⟨(101894867 / 500000000), (13629345671 / 250000000), (384203101903 / 250000000), (585405601 / 1000000000), (666098841 / 500000000), (-313085321 / 200000000), (-509256459 / 500000000)⟩

def row3 : Row := ⟨(30452073 / 250000000), (78756449 / 781250), (3371097472013 / 1000000000), (428216431 / 1000000000), (557547077 / 500000000), (-62669787 / 40000000), (-1146870061 / 1000000000)⟩

def row4 : Row := ⟨(26427131 / 200000000), (600050369 / 4000000), (5534418498069 / 1000000000), (152770121 / 500000000), (7361967 / 8000000), (-1567252033 / 1000000000), (-86726027 / 62500000)⟩

def Row.Regular (w : Row) : Prop :=
  0 < w.p ∧ 2 ≤ w.R ∧ w.R ≤ 160 ∧ 1 < w.alpha ∧ w.alpha ≤ 75^2 ∧
  0 < w.s ∧ w.s ≤ 1 ∧ 0 < w.z ∧ -2 ≤ w.t ∧ w.t ≤ 2

theorem regular1 : row1.Regular := by norm_num [row1, Row.Regular]
theorem regular2 : row2.Regular := by norm_num [row2, Row.Regular]
theorem regular3 : row3.Regular := by norm_num [row3, Row.Regular]
theorem regular4 : row4.Regular := by norm_num [row4, Row.Regular]

def Row.weight (w : Row) (j : ℕ) := (max (w.alpha - (j:ℝ)^2) 0)^2

def Row.norm (w : Row) := ∑ j ∈ Icc 1 74, w.weight j

def Row.lam (w : Row) (j : ℕ) := w.weight j / w.norm

def Row.M (w : Row) := ∑ j ∈ Icc (1:ℕ) 74, (j:ℝ)^2 * w.lam j

/-- The conservative rational constant from the finite transport calculation.
This is slightly larger than 3 sqrt(3)/16. Both Arb programs in replay/
use exactly this value. -/
def gamma : ℝ := 324761 / 1000000

def Row.B (w : Row) : ℝ :=
  (gamma * (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j))^2) ^ (1 / 3 : ℝ)

lemma Row.weight_nn (w : Row) (j : ℕ) : 0 ≤ w.weight j := sq_nonneg _

lemma Row.norm_pos {w : Row} (hw : w.Regular) : 0 < w.norm := by
  have ha := hw.2.2.2.1
  apply sum_pos' (fun j _ => w.weight_nn j)
  refine ⟨1, by simp, ?_⟩
  have hh : 0 < max (w.alpha - (↑(1:ℕ):ℝ)^2) 0 := by
    exact lt_of_lt_of_le (by push_cast; linarith) (le_max_left _ _)
  exact pow_pos hh _

lemma Row.lam_nonneg {w : Row} (hw : w.Regular) (j : ℕ) : 0 ≤ w.lam j :=
  div_nonneg (w.weight_nn _) (Row.norm_pos hw).le

lemma Row.lam_sum {w : Row} (hw : w.Regular) : ∑ j ∈ Icc 1 74, w.lam j = 1 := by
  unfold Row.lam
  rw [← sum_div]
  exact div_self (Row.norm_pos hw).ne'

lemma Row.lam_zero {w : Row} (hw : w.Regular) {j : ℕ} (hj : 75 ≤ j) :
    w.lam j = 0 := by
  have he : (75:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr; exact_mod_cast hj
  have ht := hw.2.2.2.2.1
  simp [Row.lam, Row.weight, max_eq_right (sub_nonpos.mpr (ht.trans he))]

lemma Row.M_ge {w : Row} (hw : w.Regular) : 1 ≤ w.M := by
  rw [← Row.lam_sum hw]
  unfold Row.M
  refine sum_le_sum fun j hj => ?_
  apply le_mul_of_one_le_left (Row.lam_nonneg hw j)
  have h : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  exact one_le_pow₀ h

lemma Row.B_nn (w : Row) : 0 ≤ w.B := by
  unfold Row.B gamma
  positivity

lemma Row.B_cube (w : Row) :
    w.B^3 = gamma * (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j))^2 := by
  unfold Row.B
  rw [← Real.rpow_mul_natCast (by unfold gamma; positivity)]
  norm_num

def G (s q : ℝ) : ℝ :=
  (∫ t in -(ell/2)..ell/2, Real.exp (-((q+t)^2/s^2))) / ell

lemma G_nn (s q : ℝ) : 0 ≤ G s q := by
  apply div_nonneg _ ell_pos.le
  exact intervalIntegral.integral_nonneg (by linarith [ell_pos]) fun _ _ => (Real.exp_pos _).le

def Row.D (w : Row) (r : ℝ) : ℝ :=
  max (1 - |Real.log r|/ell) 0 * Real.exp (w.u * Real.log r)

def Row.E (w : Row) (r : ℝ) : ℝ :=
  w.s * Real.sqrt (2*Real.pi/3) / ell *
    Real.exp (w.t * Real.log r - 3*(Real.log r)^2 / (8*w.s^2))

def Row.used (w : Row) (r : ℝ) : ℝ :=
  w.p * ((w.M-1)*G w.s (Real.log (r/w.R))/r + w.B/3*(w.z^2*w.D r + 2*w.E r/w.z))

def Row.bonus (w : Row) (r : ℝ) : ℝ :=
  w.p*w.M*G w.s (Real.log (scale r/w.R)) *
    Real.exp (-((Real.log (1+1/r))^2 / (4*w.s^2)))

lemma Row.bonus_nn {w : Row} (hw : w.Regular) (r : ℝ) : 0 ≤ w.bonus r :=
  mul_nonneg (mul_nonneg (mul_nonneg hw.1.le (le_trans zero_le_one (Row.M_ge hw)))
    (G_nn _ _)) (Real.exp_pos _).le

def m (r : ℝ) := 2 - 2*(row1.used r + row2.used r + row3.used r + row4.used r)
def W (r : ℝ) := row1.bonus r + row2.bonus r + row3.bonus r + row4.bonus r

lemma W_nn (r : ℝ) : 0 ≤ W r :=
  add_nonneg (add_nonneg (add_nonneg (Row.bonus_nn regular1 r) (Row.bonus_nn regular2 r))
    (Row.bonus_nn regular3 r)) (Row.bonus_nn regular4 r)

def address (r : ℝ) : ℝ :=
  if r < 2 then 1200*(r-1)
  else if r < 4 then 1200+400*(r-2)
  else if r < 9 then 2000+200*(r-4)
  else if r < 27 then 3000+100*(r-9)
  else if r < 55 then 4800+50*(r-27)
  else if r < 108 then 6200+25*(r-55)
  else if r < 180 then 7525+5*(r-108)
  else 7885+(r-180)

def plateau : ℝ := 4999 / 5000

lemma plateau_pos : 0 < plateau := by unfold plateau; norm_num

def interp (r : ℝ) : ℝ :=
  if 640 ≤ r then plateau else
    let a := address r
    let i := ⌊a⌋₊
    let t := min 1 (max 0 (a-i))
    ((1-t)*(Peng.Table.ordinate i:ℝ) + t*(Peng.Table.ordinate (i+1):ℝ)) / 10^12

lemma interp_nn (r : ℝ) : 0 ≤ interp r := by
  unfold interp
  split
  · exact plateau_pos.le
  · dsimp only
    exact div_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (Nat.cast_nonneg _))
      (mul_nonneg (le_min zero_le_one (le_max_left _ _)) (Nat.cast_nonneg _))) (by norm_num)

def h (r : ℝ) := if r ≤ 1 then m r else interp r

lemma h_tail {r : ℝ} (hr : 640 ≤ r) : h r = plateau := by
  simp [h, interp, if_neg (show ¬r ≤ 1 by linarith), hr]

lemma h_lower {r : ℝ} (hr : r ≤ 1) : h r = m r := if_pos hr

end Peng.Cert
end

-- Averages.lean
/-!
Use q = -log t as the integration variable. The half-open intervals are
chosen so a forward step is strictly larger than the width of the window.
-/
noncomputable section
namespace Peng.Cert
open Real MeasureTheory

def Avg (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Integrable f ∧ (∫ t, f t) = c * ell

namespace Avg
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma add (hf : Avg f a) (hg : Avg g b) : Avg (fun t => f t + g t) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_mul]⟩

lemma mul (hf : Avg f a) (c : ℝ) : Avg (fun t => f t * c) (a*c) :=
  ⟨hf.1.mul_const c, by rw [integral_mul_const,hf.2]; ring⟩

lemma smul (c : ℝ) (hf : Avg f a) : Avg (fun t => c * f t) (c*a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul,hf.2]; ring⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Avg (F i) (A i)) :
    Avg (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  have hi := fun i h' => (h i h').1
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i h' => (h i h').2

lemma mono (hf : Avg f a) (hg : Avg g b) (h : ∀ t, f t ≤ g t) : a ≤ b := by
  have hu := integral_mono hf.1 hg.1 h
  rw [hf.2,hg.2] at hu
  exact le_of_mul_le_mul_right hu ell_pos

lemma congr (hf : Avg f a) (he : ∀ t, f t = g t) (ha : a = b) : Avg g b :=
  (funext he : f = g) ▸ ha ▸ hf

end Avg

def band (c : ℝ) := Set.Ioc (c + -(ell/2)) (c + ell/2)
def mark (c : ℝ) := (band c).indicator (fun _ => (1:ℝ))

lemma avg_band (c q s : ℝ) : Avg
    (fun t => mark c t * Real.exp (-((q+(t-c))^2/s^2))) (G s q) := by
  let f := fun t => Real.exp (-((q+(t-c))^2/s^2))
  have hi : Continuous f := by unfold f; fun_prop
  have e : (fun t => mark c t * f t) = (band c).indicator f := by
    funext t
    by_cases h : t ∈ band c <;> simp [mark,h]
  change Avg (fun t => mark c t * f t) _
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr hi.integrableOn_Ioc, ?_⟩
  unfold G band
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
      (by linarith only [ell_pos]), ← intervalIntegral.integral_comp_add_left,
    div_mul_cancel₀ _ ell_pos.ne']
  simp only [f, add_sub_cancel_left]

lemma avg_overlap (a b : ℝ) :
    Avg (fun t => mark a t * mark b t) (max (1 - |a-b|/ell) 0) := by
  have he : (fun t => mark a t * mark b t) =
      (band a ∩ band b).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ha : t ∈ band a <;> by_cases hb : t ∈ band b <;> simp [ha,hb,mark]
  rw [he,band,band,Set.Ioc_inter_Ioc]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc, ?_⟩
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
    smul_eq_mul,mul_one,max_mul_of_nonneg _ _ ell_pos.le,zero_mul,sub_mul,one_mul,
    div_mul_cancel₀ _ ell_pos.ne']
  congr 1
  rcases le_total a b with hab|hab
  · rw [min_eq_left (by linarith),max_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith),max_eq_left (by linarith),
      abs_of_nonneg (by linarith)]
    ring

lemma avg_gauss (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Avg (fun t => Real.exp (-(3/(2*s^2))*(c+t)^2)) (s * Real.sqrt (2*Real.pi/3) / ell) := by
  have hb : 0 < 3/(2*s^2) := by positivity
  refine ⟨(integrable_exp_neg_mul_sq hb).comp_add_left c,?_⟩
  rw [integral_add_left_eq_self (fun t => Real.exp (-(3/(2*s^2))*t^2)) c,integral_gaussian,
    div_mul_cancel₀ _ ell_pos.ne',show Real.pi / (3/(2*s^2)) = s^2*(2*Real.pi/3) by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]

end Peng.Cert
end

-- Kernels.lean
/-! Scale integrals for each ordered pair. -/
noncomputable section
namespace Peng.Cert
open Real

def hit (i : ℕ) := mark (-Real.log i)
def Row.shift (w : Row) (i : ℕ) (q : ℝ) := Real.log i - Real.log w.R + q
def Row.phi (w : Row) (i : ℕ) (q : ℝ) :=
  Real.exp (-((w.shift i q)^2/(2*w.s^2)))
def Row.psi (w : Row) (i : ℕ) (q : ℝ) :=
  w.phi i q * Real.sqrt (w.phi i q)

variable {a b : ℕ} {w : Row}

lemma lr (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (ratio a b) = Real.log b - Real.log a :=
  Real.log_div (by positivity) (by positivity)

lemma lscale (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (scale (ratio a b)) =
      (Real.log b + Real.log (↑(a+b:ℕ)))/2 - Real.log a := by
  have hr := ratio_pos ha hb
  unfold scale
  rw [Real.log_sqrt (by positivity),Real.log_mul hr.ne' (by positivity),
    ← ratio_add ha b,lr ha hb,lr ha (by omega : 1 ≤ a+b)]
  ring

lemma ldelta (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (1+1/ratio a b) = Real.log (↑(a+b:ℕ)) - Real.log b := by
  rw [show 1/ratio a b = ratio b a by unfold ratio; rw [one_div, inv_div],
    ← ratio_add hb a, Nat.add_comm b a,lr hb (by omega : 1 ≤ a+b)]

lemma avg_square (hw : w.Regular) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => hit a q * (w.phi b q)^2) (G w.s (Real.log (ratio a b/w.R))) := by
  have hr := ratio_pos ha hb
  have hR : 0 < w.R := by linarith only [hw.2.1]
  refine (avg_band (-Real.log a) (Real.log (ratio a b/w.R)) w.s).congr ?_ rfl
  intro q
  unfold hit Row.phi Row.shift
  rw [Real.log_div hr.ne' hR.ne', lr ha hb, pow_two (Real.exp _),← Real.exp_add]
  congr 2
  ring

lemma avg_reward (hw : w.Regular) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => hit a q * w.phi b q * w.phi (a+b) q)
      (G w.s (Real.log (scale (ratio a b)/w.R)) *
        Real.exp (-((Real.log (1+1/ratio a b))^2 / (4*w.s^2)))) := by
  have hR : 0 < w.R := by linarith only [hw.2.1]
  have hs := scale_pos (ratio_pos ha hb)
  refine ((avg_band (-Real.log a) (Real.log (scale (ratio a b)/w.R)) w.s).mul _).congr ?_ rfl
  intro q
  unfold hit Row.phi Row.shift
  rw [Real.log_div hs.ne' hR.ne', lscale ha hb, ldelta ha hb,
    mul_assoc,mul_assoc (mark _ _) (Real.exp _) (Real.exp _),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

lemma avg_D (w : Row) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => (hit a q * Real.exp (-(w.u*Real.log a))) *
      (hit b q * Real.exp (w.u*Real.log b))) (w.D (ratio a b)) := by
  refine ((avg_overlap (-Real.log a) (-Real.log b)).mul
    (Real.exp (w.u * Real.log (ratio a b)))).congr ?_ ?_
  · intro q
    unfold hit
    rw [lr ha hb, mul_sub, sub_eq_neg_add, Real.exp_add]
    ring
  · rw [Row.D,lr ha hb,show -Real.log a - -Real.log b = Real.log b - Real.log a by ring]

lemma avg_E (hw : w.Regular) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (fun q => (w.psi a q * Real.exp (-(w.t*Real.log a))) *
      (w.psi b q * Real.exp (w.t*Real.log b))) (w.E (ratio a b)) := by
  unfold Row.E
  rw [lr ha hb]
  refine ((avg_gauss ((Real.log a + Real.log b)/2 - Real.log w.R)
    hw.2.2.2.2.2.1).mul _).congr ?_ rfl
  intro q
  unfold Row.psi Row.phi Row.shift
  simp only [← Real.exp_half, ← Real.exp_add]
  congr 1
  ring

end Peng.Cert
end

-- Tail.lean
/-!
The infinite tail of the certificate. No numerical enclosure at infinity is assumed.
-/
noncomputable section
namespace Peng.Cert
open Real MeasureTheory

lemma demand_tail {r : ℝ} (hr : 640 ≤ r) : demand r ≤ plateau := by
  have hp : 0 < r := by linarith
  have hq : 0 < 1/r := by positivity
  have hu : 1/r ≤ 1/640 := one_div_le_one_div_of_le (by norm_num) hr
  have hu' := mul_le_mul_of_nonneg_left hu hq.le
  have hs : 1+(1/r)/3 ≤ Real.sqrt (1+1/r) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith
  unfold demand
  rw [show 1/r^2 = (1/r)^2 by ring]
  apply (div_le_iff₀ (mul_pos L_pos (by positivity))).mpr
  unfold plateau L
  nlinarith

lemma log_base : 6 < Real.log 640 := by
  have g : Real.log ((2:ℝ)^9) ≤ Real.log 640 := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at g
  norm_num at g
  have h := ell_window.1
  unfold ell at h
  linarith

lemma log_bounds {r : ℝ} (hr : 640 ≤ r) :
    6 < Real.log r ∧ Real.log 640 ≤ Real.log r := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<640) hr
  exact ⟨log_base.trans_le hh,hh⟩

lemma exp_tilt {x y t s : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) (ht : t ≤ 2)
    (hs : 0 < s) (hs' : s ≤ 1) :
    Real.exp (t*y - 3*y^2/(8*s^2)) ≤ Real.exp (t*x - 3*x^2/(8*s^2)) := by
  apply Real.exp_le_exp.mpr
  have hh : t*(8*s^2) ≤ 3*(x+y) := by
    have hu := mul_le_mul_of_nonneg_right ht (show 0 ≤ 8*s^2 by positivity)
    nlinarith [sq_nonneg (1-s)]
  have he := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy)
  field_simp
  nlinarith only [he]

lemma Row.E_tail {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    w.E r ≤ w.E 640 ∧ w.E (1/r) ≤ w.E (1/640) := by
  obtain ⟨_,_,_,_,_,hs,hs',_,hlo,hhi⟩ := hw
  have he := (log_bounds hr).2
  have hpos : 0 ≤ w.s * Real.sqrt (2*Real.pi/3) / ell :=
    div_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg _)) ell_pos.le
  unfold Row.E
  constructor
  · exact mul_le_mul_of_nonneg_left (exp_tilt log_base.le he hhi hs hs') hpos
  · apply mul_le_mul_of_nonneg_left _ hpos
    simp only [one_div, Real.log_inv, neg_sq, mul_neg]
    simpa only [neg_mul] using exp_tilt log_base.le he (show -w.t ≤ 2 by linarith) hs hs'

lemma Row.D_tail (w : Row) {r : ℝ} (hr : 640 ≤ r) :
    w.D r = 0 ∧ w.D (1/r) = 0 := by
  have hl := (log_bounds hr).1
  have h0 : 1 - |Real.log r| / ell ≤ 0 := sub_nonpos.mpr
    ((one_le_div ell_pos).mpr (le_trans (by linarith [ell_window.2]) (le_abs_self _)))
  simp [Row.D, one_div, Real.log_inv, abs_neg, max_eq_right h0]

lemma Row.forward_G {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    G w.s (Real.log (r/w.R)) ≤ G w.s (Real.log (640/w.R)) := by
  have low := hw.2.1
  have high := hw.2.2.1
  have hp : 0 < w.R := by linarith
  have h2 : (2:ℝ) ≤ 640/w.R := (le_div_iff₀ hp).mpr (by linarith)
  have he := Real.log_le_log (by positivity : 0 < 640/w.R)
    (div_le_div_of_nonneg_right hr hp.le)
  have le : ell ≤ Real.log (640/w.R) := Real.log_le_log (by norm_num) h2
  apply div_le_div_of_nonneg_right _ ell_pos.le
  apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by linarith [hx.1, ell_pos]) (by linarith) _

lemma reverse_point {x y c s : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c)
    (hs : 0 < s) (hs' : s ≤ 1) :
    Real.exp (y + -((-y-c)^2/s^2)) ≤ Real.exp (x + -((-x-c)^2/s^2)) := by
  apply Real.exp_le_exp.mpr
  have hh : s^2 ≤ y+x+2*c := by nlinarith
  have he := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy)
  field_simp
  nlinarith only [he]

lemma Row.reverse_G {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    r * G w.s (Real.log ((1/r)/w.R)) ≤ 640 * G w.s (Real.log ((1/640)/w.R)) := by
  obtain ⟨_,hR,_,_,_,hs,hs',_,_,_⟩ := hw
  have hRp : 0 < w.R := by linarith
  have hp : 0 < r := by linarith
  have hc : ell ≤ Real.log w.R := Real.log_le_log (by norm_num) hR
  unfold G
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ell_pos.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  have hb : 0 ≤ Real.log w.R - x := by linarith [ell_pos,hx.2]
  have z := reverse_point log_base.le (log_bounds hr).2 hb hs hs'
  rw [Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log (by norm_num : (0:ℝ)<640)] at z
  rw [Real.log_div (by positivity) hRp.ne', Real.log_div (by positivity) hRp.ne',
      one_div, one_div, Real.log_inv, Real.log_inv]
  simpa only [sub_sub_eq_add_sub, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc,
    add_left_comm, add_comm] using z

lemma Row.used_tail {w : Row} (hw : w.Regular) {r : ℝ} (hr : 640 ≤ r) :
    w.used r ≤ w.used 640 ∧ w.used (1/r) ≤ w.used (1/640) := by
  have p := hw.1.le
  have hz := hw.2.2.2.2.2.2.2.1
  have hB := w.B_nn
  have hm := sub_nonneg.mpr (Row.M_ge hw)
  have he := Row.E_tail hw hr
  have hd := w.D_tail hr
  have hd0 := w.D_tail (le_refl 640)
  have hrp : 0 < r := by linarith
  unfold Row.used
  rw [hd.1, hd.2, hd0.1, hd0.2]
  constructor
  · apply mul_le_mul_of_nonneg_left _ p
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Row.forward_G hw hr) hm) hrp.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hm (G_nn _ _)) (by norm_num) hr)
    · gcongr
      exact he.1
  · apply mul_le_mul_of_nonneg_left _ p
    apply add_le_add
    · have cmp := mul_le_mul_of_nonneg_left (Row.reverse_G hw hr) hm
      simp only [one_div, div_inv_eq_mul] at cmp ⊢
      linarith only [cmp]
    · gcongr
      exact he.2

theorem budget_tail {r : ℝ} (hr : 640 ≤ r) :
    m 640 ≤ m r ∧ m (1/640) ≤ m (1/r) := by
  have h1 := Row.used_tail regular1 hr
  have h2 := Row.used_tail regular2 hr
  have h3 := Row.used_tail regular3 hr
  have h4 := Row.used_tail regular4 hr
  unfold m
  constructor <;> linarith only [h1.1,h2.1,h3.1,h4.1,h1.2,h2.2,h3.2,h4.2]

end Peng.Cert
end

-- Coverage.lean
/-! Reduction from global scalar coverage to the compact interval in the checker. -/

noncomputable section
namespace Peng.Cert
open Real

/-- The five nonnegative margins of verify.py. The expression uses the
right-hand value at r = 1 for the forward term. -/
def Margins (r : ℝ) : Prop :=
  interp r ≤ m r ∧ interp (r+1) ≤ m (r+1) ∧ 0 ≤ m (1/r) ∧
  interp (1+1/r) ≤ m (1+1/r) ∧
  demand r ≤ Real.sqrt (interp r * (m (r+1) - interp (r+1))) +
    Real.sqrt (m (1/r) * (m (1+1/r) - interp (1+1/r))) / (r * Real.sqrt r) +
    W r / scale r

def CompactMargins : Prop :=
  ∀ r : ℝ, 1 ≤ r → r ≤ 640 → Margins r

lemma restricted_split (box : CompactMargins) (endpt : 2*plateau ≤ m 640) :
    ValidSplit m h := by
  intro r hr
  by_cases small : r ≤ 1
  · rw [h_lower small]
    refine ⟨?_, le_rfl, fun _ => rfl⟩
    have hu : 1 ≤ 1/r := (one_le_div hr).mpr small
    have hlo : 0 ≤ m (1/(1/r)) := by
      rcases le_total (1/r) 640 with hl|hl
      · exact (box _ hu hl).2.2.1
      · exact (box 640 (by norm_num) le_rfl).2.2.1.trans (budget_tail hl).2
    simpa only [one_div, inv_inv] using hlo
  · have eq : h r = interp r := if_neg small
    refine ⟨eq.symm ▸ interp_nn r, ?_, fun hle => False.elim (small hle)⟩
    rcases le_total r 640 with hr'|hr'
    · exact eq.trans_le (box r (le_of_not_ge small) hr').1
    · rw [h_tail hr']
      exact le_trans (by linarith [plateau_pos] : plateau ≤ 2*plateau)
        (endpt.trans (budget_tail hr').1)

lemma compact_coverage {r : ℝ} (hr : 1 ≤ r) (bounds : Margins r) :
    demand r ≤ edge m h r + (Real.sqrt (1/r) / r) * edge m h (1/r) + W r / scale r := by
  have hp : 0 < r := by linarith
  have invpos : 0 < 1/r := by positivity
  have a : h (1+r) = interp (r+1) := by
    rw [add_comm 1 r]
    exact if_neg (by linarith)
  have b : h (1+1/r) = interp (1+1/r) := if_neg (by linarith)
  have c : h (1/r) = m (1/r) := h_lower ((div_le_one hp).mpr hr)
  have d : interp r ≤ h r := by
    unfold h
    split
    · exact bounds.1
    · exact le_rfl
  have hscale : Real.sqrt (1/r) / r = 1/(r * Real.sqrt r) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  refine bounds.2.2.2.2.trans ?_
  unfold edge
  rw [a,b,c,hscale,add_comm 1 r,one_div_mul_eq_div]
  exact add_le_add_left (add_le_add_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right d (sub_nonneg.mpr bounds.2.1))) _) _

lemma unbounded_coverage {r : ℝ} (hr : 640 ≤ r) (endpt : 2*plateau ≤ m 640) :
    demand r ≤ edge m h r + (Real.sqrt (1/r) / r) * edge m h (1/r) + W r / scale r := by
  have hp : 0 < r := by linarith
  have hr' : 640 ≤ 1+r := by linarith
  have he : plateau ≤ edge m h r := by
    unfold edge
    rw [h_tail hr, h_tail hr']
    have hv : plateau ≤ m (1+r) - plateau := by linarith [(budget_tail hr').1]
    have hz := plateau_pos.le
    have hu := mul_le_mul_of_nonneg_left hv hz
    rw [← pow_two] at hu
    exact (Real.le_sqrt hz ((sq_nonneg _).trans hu)).mpr hu
  have he1 : 0 ≤ (Real.sqrt (1/r) / r) * edge m h (1/r) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le) (Real.sqrt_nonneg _)
  have he2 := div_nonneg (W_nn r) (scale_pos hp).le
  linarith only [demand_tail hr,he,he1,he2]

theorem coverage (box : CompactMargins) (endpt : 2*plateau ≤ m 640) :
    Coverage m h W := by
  intro r hr
  rcases le_total r 640 with hle|hge
  · exact compact_coverage hr (box r hr hle)
  · exact unbounded_coverage hge endpt

end Peng.Cert
end

-- Endpoint.lean
/-! The numerical endpoint at 640 by explicit rational estimates. -/
noncomputable section
namespace Peng.Cert
open Finset Real MeasureTheory

lemma Row.M_le {w : Row} (hw : w.Regular) : w.M ≤ w.alpha := by
  calc
    w.M ≤ ∑ j ∈ Icc (1:ℕ) 74, w.alpha*w.lam j := by
      refine sum_le_sum fun j hj => ?_
      rcases le_total ((j:ℝ)^2) w.alpha with h|h
      · exact mul_le_mul_of_nonneg_right h (Row.lam_nonneg hw _)
      · simp [Row.lam, Row.weight, max_eq_right (sub_nonpos.mpr h)]
    _ = _ := by rw [← mul_sum, Row.lam_sum hw, mul_one]

lemma Row.B_le {w : Row} (hw : w.Regular) : w.B ≤ 1 := by
  have hs : (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j)) ≤ 1 := by
    rw [← Row.lam_sum hw]
    refine sum_le_sum fun j hj => mul_le_of_le_one_right (Row.lam_nonneg hw _) ?_
    apply Real.sqrt_le_one.mpr
    rw [← Row.lam_sum hw]
    exact single_le_sum (fun i _ => Row.lam_nonneg hw i) hj
  have hn := sum_nonneg (s := Icc 1 74) (fun i _ =>
    mul_nonneg (Row.lam_nonneg hw i) (Real.sqrt_nonneg (w.lam i)))
  have hg : gamma ≤ 1 := by norm_num [gamma]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) zero_le_one
  rw [Row.B_cube, one_pow]
  simpa only [one_pow, one_mul] using
    mul_le_mul hg (pow_le_pow_left₀ hn hs 2) (sq_nonneg _) zero_le_one

lemma log_lower (k : ℕ) {R : ℝ} (hR : 0 < R) :
    (k:ℝ)*(69/100)+1-2^k*R/640 ≤ Real.log (640/R) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^k * R / 640 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) hR.ne', Real.log_pow] at h
  rw [Real.log_div (by norm_num) hR.ne']
  have hi := mul_le_mul_of_nonneg_left ell_window.1.le (Nat.cast_nonneg (α := ℝ) k)
  unfold ell at hi
  linarith only [h,hi]

lemma exp_neg_ten : Real.exp (-10) ≤ 1/20000 := by
  have h : (20000:ℝ) ≤ Real.exp 10 := by
    have hu : (27:ℝ)/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [show (10:ℝ) = (↑(10:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu 10)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

def qlo (k : ℕ) (R : ℝ) : ℝ := (k:ℝ)*(69/100) + 1 - 2^k*R/640 - 7/20

lemma G_upper (k : ℕ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hq : 0 ≤ qlo k R) (hq2 : 10*s^2 ≤ (qlo k R)^2) :
    G s (Real.log (640/R)) ≤ 1/20000 := by
  unfold G
  apply (div_le_iff₀ ell_pos).mpr
  calc
    _ ≤ ∫ _ in -(ell/2)..ell/2, (1/20000:ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      have hh : qlo k R ≤ Real.log (640/R) + t := by
        unfold qlo
        linarith only [log_lower k hR, ht.1, ell_window.2]
      apply le_trans _ exp_neg_ten
      apply Real.exp_le_exp.mpr
      exact neg_le_neg ((le_div_iff₀ (by positivity : 0 < s^2)).mpr
        (hq2.trans (pow_le_pow_left₀ hq hh 2)))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma Row.E_upper {w : Row} (hw : w.Regular) (hs : w.s ≤ 3/5) (ht : w.t ≤ -1) :
    w.E 640 ≤ 3/400000000 := by
  have hp := hw.2.2.2.2.2.1
  have hpi : Real.sqrt (2*Real.pi/3) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have h1 : w.s * Real.sqrt (2*Real.pi/3) / ell ≤ 3 := by
    apply (div_le_iff₀ ell_pos).mpr
    linarith only [ell_window.1,mul_le_mul hs hpi (Real.sqrt_nonneg _) (by norm_num)]
  have h2 : w.t * Real.log 640 - 3*(Real.log 640)^2 / (8*w.s^2) ≤ -10 + -10 := by
    have h3 : 20 ≤ 3*(Real.log 640)^2 / (8*w.s^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [pow_le_pow_left₀ hp.le hs 2,
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) log_base.le 2]
    linarith only [h3,log_base,mul_le_mul_of_nonneg_right ht
      (show 0 ≤ Real.log 640 by linarith only [log_base])]
  have h4 := Real.exp_le_exp.mpr h2
  rw [Real.exp_add] at h4
  unfold Row.E
  refine le_trans (mul_le_mul h1
    (h4.trans (mul_le_mul exp_neg_ten exp_neg_ten (Real.exp_pos _).le (by norm_num)))
    (Real.exp_pos _).le (by norm_num)) ?_
  norm_num

def Row.cap (w : Row) : ℝ :=
  w.p * (w.alpha*(1/20000)/640 + 1/3*(2*(3/400000000)/w.z))

lemma Row.endpoint (k : ℕ) {w : Row} (hw : w.Regular) (hs : w.s ≤ 3/5)
    (ht : w.t ≤ -1) (hq : 0 ≤ qlo k w.R) (hq2 : 10*w.s^2 ≤ (qlo k w.R)^2) :
    w.used 640 ≤ w.cap := by
  have hp := hw.1.le
  have hz := hw.2.2.2.2.2.2.2.1
  have hR : 0 < w.R := by linarith only [hw.2.1]
  have ha : 0 ≤ w.alpha := by linarith only [hw.2.2.2.1]
  have hg := G_upper k hR hw.2.2.2.2.2.1 hq hq2
  have he := Row.E_upper hw hs ht
  have hE : 0 ≤ w.E 640 := mul_nonneg
    (div_nonneg (mul_nonneg hw.2.2.2.2.2.1.le (Real.sqrt_nonneg _)) ell_pos.le)
    (Real.exp_pos _).le
  unfold Row.used Row.cap
  rw [(w.D_tail (le_refl 640)).1, mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ hp
  apply add_le_add
  · exact div_le_div_of_nonneg_right (mul_le_mul (by linarith only [Row.M_le hw])
      hg (G_nn _ _) ha) (by norm_num)
  · apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_div_of_nonneg_right (Row.B_le hw) (by norm_num)
    · gcongr

theorem endpoint : 2*plateau ≤ m 640 := by
  have h1 := Row.endpoint 4 regular1 (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [qlo,row1]) (by norm_num [qlo,row1])
  have h2 := Row.endpoint 3 regular2 (by norm_num [row2]) (by norm_num [row2])
    (by norm_num [qlo,row2]) (by norm_num [qlo,row2])
  have h3 := Row.endpoint 2 regular3 (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [qlo,row3]) (by norm_num [qlo,row3])
  have h4 := Row.endpoint 2 regular4 (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [qlo,row4]) (by norm_num [qlo,row4])
  have hc : row1.cap + row2.cap + row3.cap + row4.cap ≤ 1/5000 := by
    norm_num [Row.cap, row1, row2, row3, row4]
  unfold m plateau
  linarith only [hc,h1,h2,h3,h4]

theorem coverage_tail {r : ℝ} (hr : 640 ≤ r) :
    demand r ≤ edge m h r + (Real.sqrt (1/r) / r) * edge m h (1/r) + W r / scale r :=
  unbounded_coverage hr endpoint

end Peng.Cert
end

-- Window.lean
/-! Sum the four row estimates. This stage uses only finite sums. -/
noncomputable section
namespace Peng.Cert
open Finset OMA.S_arxiv_2606_27606

def Row.Estimate (w : Row) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, reward w.bonus x a b) ≤
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, cost w.used x a b

theorem window_sum {N : ℕ} {x : ℕ → ℝ}
    (h1 : row1.Estimate N x) (h2 : row2.Estimate N x)
    (h3 : row3.Estimate N x) (h4 : row4.Estimate N x) :
    WindowBound m W N x := by
  have hc (a b : ℕ) :
      cost m x a b = 2*(x a * (v x b)^2) - 2*(
        cost row1.used x a b + cost row2.used x a b +
        cost row3.used x a b + cost row4.used x a b) := by
    unfold cost m
    ring
  have hb (a b : ℕ) :
      reward W x a b =
        reward row1.bonus x a b + reward row2.bonus x a b +
        reward row3.bonus x a b + reward row4.bonus x a b := by
    unfold reward W
    ring
  have he : (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, x a * (v x b)^2) = A N x * E3 N x := by
    simp only [← mul_sum, energy, ← sum_mul, A]
  unfold WindowBound
  unfold Row.Estimate at h1 h2 h3 h4
  simp only [hc, hb, sum_add_distrib, sum_sub_distrib,
    ← mul_sum  _ _ (2:ℝ), he]
  linarith only [h1,h2,h3,h4]

theorem bound_of_rows (box : CompactMargins)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (h1 : row1.Estimate N x) (h2 : row2.Estimate N x)
    (h3 : row3.Estimate N x) (h4 : row4.Estimate N x) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  bound_of_window (restricted_split box endpoint) (coverage box endpoint)
    (fun r _ => W_nn r) N x hx cut (window_sum h1 h2 h3 h4)

end Peng.Cert
end

-- Integrate.lean
/-! Integrate each pair, then sum by linearity. -/
noncomputable section
namespace Peng.Cert
open Real Finset

def Row.Z (w : Row) (x : ℕ → ℝ) (q : ℝ) (i : ℕ) := y x i * w.phi i q
def Row.dX (w : Row) (x : ℕ → ℝ) (i : ℕ) :=
  x i * Real.exp (-(w.u*Real.log i))
def Row.dV (w : Row) (x : ℕ → ℝ) (i : ℕ) :=
  v x i ^ 2 * Real.exp (w.u*Real.log i)
def Row.jX (w : Row) (x : ℕ → ℝ) (q : ℝ) (i : ℕ) :=
  x i * w.psi i q * Real.exp (-(w.t*Real.log i))
def Row.jV (w : Row) (x : ℕ → ℝ) (q : ℝ) (i : ℕ) :=
  v x i ^ 2 * w.psi i q * Real.exp (w.t*Real.log i)

def Row.left (w : Row) (x : ℕ → ℝ) (a b : ℕ) (q : ℝ) :=
  w.p * (w.M * (hit a q * (y x a * (w.Z x q b * w.Z x q (a+b)))))
def Row.right (w : Row) (x : ℕ → ℝ) (a b : ℕ) (q : ℝ) :=
  w.p * ((w.M-1) * ((hit a q * y x a) * (w.Z x q b)^2) + w.B *
    (w.z^2 * ((hit a q * w.dX x a) * (hit b q * w.dV x b)) +
    2 * (w.jX x q a * w.jV x q b) / w.z) / 3)

namespace Row
variable {a b : ℕ} {w : Row}

lemma left_avg (hw : w.Regular) (x : ℕ → ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (w.left x a b) (reward w.bonus x a b) := by
  refine ((avg_reward hw ha hb).mul (w.p*w.M*y x a*y x b*y x (a+b))).congr ?_ ?_
  · intro q
    unfold left Z
    ring
  · unfold reward bonus
    ring

lemma right_avg (hw : w.Regular) (x : ℕ → ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Avg (w.right x a b) (cost w.used x a b) := by
  have hc : y x a * (y x b)^2 = x a * (v x b)^2 / (ratio a b) := by
    rw [v_sq]
    unfold y ratio
    have hpa : 0 < (a:ℝ) := by positivity
    have hpb : 0 < (b:ℝ) := by positivity
    field_simp
  have h1 := (avg_square hw ha hb).mul ((w.M-1)*(y x a*(y x b)^2))
  have h2 := (avg_D w ha hb).mul (w.B/3*w.z^2*x a*(v x b)^2)
  have h3 := (avg_E hw ha hb).mul (w.B/3*2/w.z*x a*(v x b)^2)
  refine (Avg.smul w.p (h1.add (h2.add h3))).congr ?_ ?_
  · intro q
    unfold right Z dX dV jX jV
    ring
  · unfold cost used
    rw [hc]
    ring

def Pointwise (w : Row) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.left x a b q) ≤
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.right x a b q

theorem integrate (hw : w.Regular) {N : ℕ} {x : ℕ → ℝ} (h : w.Pointwise N x) :
    w.Estimate N x := by
  let I := Icc 1 N
  have hL : Avg (fun q => ∑ a ∈ I, ∑ b ∈ I, w.left x a b q)
      (∑ a ∈ I, ∑ b ∈ I, reward w.bonus x a b) := by
    refine Avg.sum I (F := fun a q => ∑ b ∈ I, w.left x a b q) fun a ha =>
      Avg.sum I (F := w.left x a) fun b hb => left_avg hw x
        (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have hR : Avg (fun q => ∑ a ∈ I, ∑ b ∈ I, w.right x a b q)
      (∑ a ∈ I, ∑ b ∈ I, cost w.used x a b) := by
    refine Avg.sum I (F := fun a q => ∑ b ∈ I, w.right x a b q) fun a ha =>
      Avg.sum I (F := w.right x a) fun b hb => right_avg hw x
        (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  exact hL.mono hR h

end Row
end Peng.Cert
end

-- Weighted.lean
/-!
# Weighted Cauchy–Schwarz for the walk windows

The exponential weights cancel in each pair of factors. The cubic identity
`(y x i)^3 = x i * (v x i)^2` then yields the required square, even at zero.
-/

namespace Peng
open Finset

/-- The window product estimate for J, with arbitrary nonnegative cutoff
`phi` and real tilt `f`. Only values on the summation set matter. -/
theorem weighted_cauchy (I : Finset ℕ) (x phi f : ℕ → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hphi : ∀ i ∈ I, 0 ≤ phi i) :
    (∑ i ∈ I, (y x i * phi i) * Real.sqrt (y x i * phi i)) ≤
      Real.sqrt ((∑ i ∈ I, x i * (phi i * Real.sqrt (phi i)) * Real.exp (-(f i))) *
        (∑ i ∈ I, (v x i) ^ 2 * (phi i * Real.sqrt (phi i)) * Real.exp (f i))) := by
  have hw (i : ℕ) (hi : i ∈ I) : 0 ≤ phi i * Real.sqrt (phi i) :=
    mul_nonneg (hphi i hi) (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul I ?_ ?_ ?_
  · intro i hi
    exact mul_nonneg (mul_nonneg (hx i hi) (hw i hi)) (Real.exp_pos _).le
  · intro i hi
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hw i hi)) (Real.exp_pos _).le
  · intro i hi
    have hy : 0 ≤ y x i * phi i :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (hx i hi)) (hphi i hi)
    have he : Real.exp (-(f i)) * Real.exp (f i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    apply le_of_eq
    rw [mul_pow, Real.sq_sqrt hy, v_sq]
    unfold y
    calc
      _ = (i : ℝ) ^ 3 * x i ^ 3 * phi i ^ 2 * Real.sqrt (phi i) ^ 2 *
          (Real.exp (-(f i)) * Real.exp (f i)) := by
        rw [Real.sq_sqrt (hphi i hi), he]
        ring
      _ = _ := by ring

/-- The window product estimate for D is the constant-cutoff case. -/
theorem weighted_cauchy_one (I : Finset ℕ) (x f : ℕ → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, y x i * Real.sqrt (y x i)) ≤
      Real.sqrt ((∑ i ∈ I, x i * Real.exp (-(f i))) *
        (∑ i ∈ I, (v x i) ^ 2 * Real.exp (f i))) := by
  simpa using weighted_cauchy I x (fun _ => 1) f hx (fun _ _ => zero_le_one)

end Peng

-- Embedding.lean
/-! Zero extension, the step set, and the two products in a fixed window. -/
noncomputable section
namespace Peng.Cert
open Finset Function Real
open scoped Classical

def liftZ (N : ℕ) (Z : ℕ → ℝ) (i : ℤ) := if 1 ≤ i ∧ i ≤ N then Z i.toNat else 0

def asInts (N : ℕ) : Finset ℤ := (Icc 1 N).image (fun i : ℕ => (i:ℤ))

lemma asInts_mem {N : ℕ} {i : ℤ} : i ∈ asInts N ↔ 1 ≤ i ∧ i ≤ N := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp hj
    omega
  · intro h
    exact mem_image.mpr ⟨i.toNat,mem_Icc.mpr (by omega),by omega⟩

lemma liftZ_support (N : ℕ) (Z : ℕ → ℝ) : support (liftZ N Z) ⊆ ↑(asInts N) := by
  intro i hi
  rw [mem_support,liftZ] at hi
  exact asInts_mem.mpr (by split at hi <;> simp_all)

lemma liftZ_finite (N : ℕ) (Z : ℕ → ℝ) : HasFiniteSupport (liftZ N Z) :=
  (asInts N).finite_toSet.subset (liftZ_support N Z)

lemma liftZ_nn (N : ℕ) {Z : ℕ → ℝ} (hz : ∀ i, 0 ≤ Z i) (i : ℤ) :
    0 ≤ liftZ N Z i := by
  unfold liftZ
  split
  · exact hz _
  · exact le_rfl

lemma liftZ_cast {N : ℕ} {Z : ℕ → ℝ} (cut : ∀ i, N < i → Z i = 0)
    {i : ℕ} (hi : 1 ≤ i) : liftZ N Z i = Z i := by
  unfold liftZ
  split
  · simp
  · exact (cut _ (by omega)).symm

lemma corr_shift {N : ℕ} {Z : ℕ → ℝ} (cut : ∀ i, N < i → Z i = 0) (a : ℕ) :
    autocorr (liftZ N Z) a = ∑ b ∈ Icc 1 N, Z b * Z (a+b) := by
  let f := fun i : ℤ => liftZ N Z i * liftZ N Z (i+a)
  have he : support f ⊆ ↑(asInts N) := by
    intro i hi
    exact liftZ_support N Z (show i ∈ support (liftZ N Z) from
      fun hz => hi (by simp [f,hz]))
  change (∑ᶠ i, f i) = _
  rw [finsum_eq_sum_of_support_subset f he, asInts, sum_image (by
    intro i _ j _ h; exact Int.ofNat_injective h)]
  refine sum_congr rfl fun b hb => ?_
  have hi := (mem_Icc.mp hb).1
  unfold f
  rw [liftZ_cast cut hi, ← Nat.cast_add, liftZ_cast cut (by omega : 1 ≤ b+a),
    Nat.add_comm]

def indices (N : ℕ) (q : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun i => q ∈ band (-Real.log i))

lemma indices_pos {N : ℕ} {q : ℝ} {a : ℕ} (ha : a ∈ indices N q) : 0 < a :=
  (mem_Icc.mp (mem_filter.mp ha).1).1

lemma indices_double {N : ℕ} {q : ℝ} {a b : ℕ} (ha : a ∈ indices N q)
    (hb : b ∈ indices N q) : a < b+b := by
  have hp := indices_pos ha
  have hp' := indices_pos hb
  have h1 := (Set.mem_Ioc.mp (mem_filter.mp ha).2).2
  have h2 := (Set.mem_Ioc.mp (mem_filter.mp hb).2).1
  have hu : Real.log a < Real.log (2*(b:ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log a < ell + _
    linarith only [h1,h2]
  have hv := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hu
  rw [two_mul] at hv
  exact_mod_cast hv

lemma sum_hits (N : ℕ) (q : ℝ) (F : ℕ → ℝ) :
    (∑ i ∈ Icc 1 N, hit i q * F i) = ∑ i ∈ indices N q, F i := by
  unfold indices
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by
    by_cases h : q ∈ band (-Real.log i) <;> simp [hit,mark,h]

end Peng.Cert
end

-- WalkJensen.lean
/-!
# The mass of a finite mixture of integer walks

We evaluate 3/2 powers as x times the square root of x. Splitting off the
first step gives a single-step term supported below twice the smallest
allowed step, plus an average of translated shorter walks supported at or
above that threshold. Their contributions therefore add exactly. Jensen's
inequality bounds the second contribution recursively.
-/

noncomputable section

namespace Peng

open Finset Function

variable {α : Type*} [Fintype α] {p : α → ℝ} {a : α → ℤ}

/-- Split off the first increment of a path. -/
theorem walkLaw_succ (p : α → ℝ) (a : α → ℤ) (l : ℕ) (n : ℤ) :
    walkLaw p a (l+1) n = ∑ x, p x * walkLaw p a l (n - a x) := by
  let e : α × (Fin l → α) ≃ (Fin (l + 1) → α) := Fin.consEquiv (fun _ => α)
  unfold walkLaw
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  change (if n = ∑ j : Fin (l+1), a (Fin.cons (α := fun _ => α) x f j)
    then pathMass p (Fin.cons (α := fun _ => α) x f) else 0) = _
  unfold pathMass
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero,
    sub_eq_iff_eq_add', add_comm (a x)]

theorem walkLaw_one (p : α → ℝ) (a : α → ℤ) (n : ℤ) :
    walkLaw p a 1 n = ∑ x, if n = a x then p x else 0 := by
  rw [walkLaw_succ]
  simp [walkLaw, pathMass, sub_eq_zero]

theorem walkLaw_nonneg (hp₀ : ∀ x, 0 ≤ p x) (a : α → ℤ) (l : ℕ) (n : ℤ) :
    0 ≤ walkLaw p a l n := by
  refine sum_nonneg fun f _ => ?_
  split
  · exact prod_nonneg fun i _ => hp₀ (f i)
  · exact le_rfl

namespace WalkJensen

def psi (x : ℝ) := x * Real.sqrt x

@[simp] theorem psi_zero : psi 0 = 0 := zero_mul _

theorem psi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psi x :=
  mul_nonneg hx (Real.sqrt_nonneg _)

theorem psi_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : psi (x*y) = psi x * psi y := by
  unfold psi
  rw [Real.sqrt_mul hx]
  ring

/-- Supporting line inequality for the 3/2 power at b. -/
theorem tangent {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * Real.sqrt b * c - psi b ≤ 2 * psi c := by
  rw [← sub_nonneg]
  calc
    _ = (Real.sqrt c - Real.sqrt b)^2 * (2 * Real.sqrt c + Real.sqrt b) := by
      calc
        _ = 2 * (Real.sqrt c)^2 * Real.sqrt c -
            (3 * Real.sqrt b * (Real.sqrt c)^2 - (Real.sqrt b)^2 * Real.sqrt b) := by
          rw [Real.sq_sqrt hc, Real.sq_sqrt hb]
          unfold psi
          ring
        _ = _ := by ring
    _ ≥ 0 := mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem jensen (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (F : α → ℝ) (hF : ∀ x, 0 ≤ F x) :
    psi (∑ x, p x * F x) ≤ ∑ x, p x * psi (F x) := by
  let b := ∑ x, p x * F x
  have hb : 0 ≤ b := sum_nonneg fun x _ => mul_nonneg (hp₀ x) (hF x)
  have H : 3 * Real.sqrt b * b - psi b ≤ 2 * ∑ x, p x * psi (F x) := by
    calc
      _ = ∑ x, (3 * Real.sqrt b * (p x * F x) - psi b * p x) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hp, mul_one]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        calc
          _ = p x * (3 * Real.sqrt b * F x - psi b) := by ring
          _ ≤ p x * (2 * psi (F x)) := mul_le_mul_of_nonneg_left (tangent hb (hF x)) (hp₀ x)
          _ = _ := by ring
  change psi b ≤ _
  rw [show 3 * Real.sqrt b * b - psi b = 2 * psi b by unfold psi; ring] at H
  exact le_of_mul_le_mul_left H (by norm_num)

/-- Distinct labels represent distinct possible increments. -/
theorem one_step (hp₀ : ∀ x, 0 ≤ p x) (hinj : Injective a) (S : Finset ℤ) :
    (∑ n ∈ S, psi (walkLaw p a 1 n)) ≤ ∑ x, psi (p x) := by
  have point (n : ℤ) : psi (walkLaw p a 1 n) =
      ∑ x, if n = a x then psi (p x) else 0 := by
    rw [walkLaw_one]
    by_cases hn : ∃ x, n = a x
    · obtain ⟨x, rfl⟩ := hn
      have hx (y : α) (_ : y ∈ univ) (hy : y ≠ x) : a x ≠ a y :=
        fun he => hy (hinj he).symm
      rw [sum_eq_single_of_mem x (mem_univ x) (fun y h hy => if_neg (hx y h hy)),
        sum_eq_single_of_mem x (mem_univ x) (fun y h hy => if_neg (hx y h hy))]
      simp
    · push Not at hn
      simp [hn]
  simp only [point]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact psi_nonneg (hp₀ x)

/-- A convex combination of translates has no larger 3/2 mass. -/
theorem average_translate (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (a : α → ℤ) (F : ℤ → ℝ) (hF : ∀ n, 0 ≤ F n)
    {B : ℝ} (hB : ∀ T : Finset ℤ, ∑ n ∈ T, psi (F n) ≤ B) (S : Finset ℤ) :
    (∑ n ∈ S, psi (∑ x, p x * F (n - a x))) ≤ B := by
  calc
    _ ≤ ∑ n ∈ S, ∑ x, p x * psi (F (n - a x)) :=
      sum_le_sum fun n _ => jensen hp₀ hp (fun x => F (n - a x)) (fun _ => hF _)
    _ = ∑ x, p x * ∑ n ∈ S, psi (F (n - a x)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ x, p x * B := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp₀ x)
      have h := hB (S.image (fun i => i - a x))
      have hi : Set.InjOn (fun i => i - a x) (S : Set ℤ) := by
        intro i _ j _ he
        change i - a x = j - a x at he
        omega
      rw [sum_image hi] at h
      exact h
    _ = _ := by rw [← sum_mul, hp, one_mul]

/-- Weights in this auxiliary sum are indexed starting at zero. -/
def block (p : α → ℝ) (a : α → ℤ) (w : ℕ → ℝ) (L : ℕ) (n : ℤ) :=
  ∑ j ∈ range L, w j * walkLaw p a (j+1) n

theorem block_nonneg (hp₀ : ∀ x, 0 ≤ p x) (a : α → ℤ)
    {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (L : ℕ) (n : ℤ) :
    0 ≤ block p a w L n :=
  sum_nonneg fun j _ => mul_nonneg (hw j) (walkLaw_nonneg hp₀ a _ _)

theorem block_succ (p : α → ℝ) (a : α → ℤ) (w : ℕ → ℝ) (L : ℕ) (n : ℤ) :
    block p a w (L+1) n =
      (∑ x, p x * block p a (fun j => w (j+1)) L (n - a x)) +
        w 0 * walkLaw p a 1 n := by
  unfold block
  rw [sum_range_succ']
  apply congrArg (· + w 0 * walkLaw p a 1 n)
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset α))]
  refine sum_congr rfl fun j _ => ?_
  rw [walkLaw_succ, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {lo : ℤ}

/-- Every component of the block has at least one increment. -/
theorem block_vanish (p : α → ℝ) (hlo : 0 ≤ lo) (ha : ∀ x, lo ≤ a x)
    (w : ℕ → ℝ) (L : ℕ) {n : ℤ} (hn : n < lo) : block p a w L n = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have hsum (f : Fin (j+1) → α) : lo ≤ ∑ k, a (f k) := by
    rw [Fin.sum_univ_succ]
    exact (ha _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => hlo.trans (ha _)))
  have he : walkLaw p a (j+1) n = 0 :=
    sum_eq_zero fun f _ => if_neg (hn.trans_le (hsum f)).ne
  rw [he, mul_zero]

/-- Split the mass exactly at the jump from one to two increments. -/
theorem block_psi (p : α → ℝ) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    (w : ℕ → ℝ) (L : ℕ) (n : ℤ) :
    psi (block p a w (L+1) n) =
      psi (∑ x, p x * block p a (fun j => w (j+1)) L (n - a x)) +
        psi (w 0 * walkLaw p a 1 n) := by
  rw [block_succ]
  rcases lt_or_ge n (2 * lo) with hn | hn
  · have hzero (x : α) : block p a (fun j => w (j+1)) L (n - a x) = 0 :=
      block_vanish p hlo ha _ _ (by have := ha x; omega)
    simp [hzero]
  · have hzero : walkLaw p a 1 n = 0 := by
      rw [walkLaw_one]
      exact sum_eq_zero fun x _ => if_neg (hb x |>.trans_le hn).ne'
    simp [hzero]

theorem block_bound (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hinj : Injective a) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    (L : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (S : Finset ℤ) :
    (∑ n ∈ S, psi (block p a w L n)) ≤
      (∑ j ∈ range L, psi (w j)) * ∑ x, psi (p x) := by
  induction L generalizing w S with
  | zero => simp [block]
  | succ L ih =>
    simp only [block_psi p hlo ha hb w L, sum_add_distrib, psi_mul (hw 0)]
    rw [sum_range_succ', add_mul, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (one_step hp₀ hinj S) (psi_nonneg (hw 0)))
    let v := fun j => w (j+1)
    have hv (j : ℕ) := hw (j+1)
    exact average_translate hp₀ hp a (block p a v L) (block_nonneg hp₀ a hv L)
      (ih v hv) S

/-- Pad an arbitrary finite set of positive lengths to a consecutive range. -/
theorem sum_pad {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j) (F : ℕ → ℝ) :
    (∑ j ∈ range (J.sup id), if j+1 ∈ J then F (j+1) else 0) = ∑ j ∈ J, F j := by
  let G := fun j => if j ∈ J then F j else 0
  have hsub : J ⊆ Ico 1 (J.sup id + 1) := by
    intro j hj
    exact mem_Ico.mpr ⟨hJ j hj, Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  have h : (∑ j ∈ J, G j) = ∑ j ∈ Ico 1 (J.sup id + 1), G j :=
    sum_subset hsub (fun _ _ hj => if_neg hj)
  rw [sum_Ico_eq_sum_range] at h
  simp only [Nat.add_sub_cancel, add_comm 1] at h
  exact h.symm.trans (sum_congr rfl fun j hj => if_pos hj)

theorem mixture_bound (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hinj : Injective a) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j) {w : ℕ → ℝ} (hw : ∀ j ∈ J, 0 ≤ w j)
    (S : Finset ℤ) :
    (∑ n ∈ S, psi (walkMixture p a J w n)) ≤
      (∑ j ∈ J, psi (w j)) * ∑ x, psi (p x) := by
  let v := fun j => if j+1 ∈ J then w (j+1) else 0
  have hv (j : ℕ) : 0 ≤ v j := by
    unfold v
    split
    · exact hw _ ‹_›
    · exact le_rfl
  have hblock (n : ℤ) : block p a v (J.sup id) n = walkMixture p a J w n := by
    unfold block walkMixture
    simpa only [v, ite_mul, zero_mul] using
      sum_pad hJ (fun j => w j * walkLaw p a j n)
  have hweight : (∑ j ∈ range (J.sup id), psi (v j)) = ∑ j ∈ J, psi (w j) := by
    rw [← sum_pad hJ (fun j => psi (w j))]
    exact sum_congr rfl fun j _ => by unfold v; split <;> simp
  simpa only [hblock, hweight] using block_bound hp₀ hp hinj hlo ha hb (J.sup id) v hv S

theorem weighted_bound (y : α → ℝ) (hy : ∀ x, 0 ≤ y x)
    (hinj : Injective a) (hlo : 0 ≤ lo)
    (ha : ∀ x, lo ≤ a x) (hb : ∀ x, a x < 2 * lo)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, 0 < j) {w : ℕ → ℝ} (hw : ∀ j ∈ J, 0 ≤ w j)
    (S : Finset ℤ) :
    let Y := ∑ x, y x
    let Q := walkMixture (fun x => y x / Y) a J w
    (∑ n ∈ S, psi (Y * Q n)) ≤ (∑ j ∈ J, psi (w j)) * ∑ x, psi (y x) := by
  intro Y Q
  have hY : 0 ≤ Y := sum_nonneg fun x _ => hy x
  rcases hY.eq_or_lt with h0 | hpos
  · simp only [← h0, zero_mul, psi_zero, sum_const_zero]
    exact mul_nonneg (sum_nonneg fun _ hj => psi_nonneg (hw _ hj))
      (sum_nonneg fun x _ => psi_nonneg (hy x))
  · let P := fun x => y x / Y
    have hP₀ (x : α) : 0 ≤ P x := div_nonneg (hy x) hpos.le
    have hP : ∑ x, P x = 1 := by
      simp only [P, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hpos.ne'
    have hval : psi Y * ∑ x, psi (P x) = ∑ x, psi (y x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by
        rw [← psi_mul hY, mul_div_cancel₀ (y x) hpos.ne']
    have H := mul_le_mul_of_nonneg_left (mixture_bound hP₀ hP hinj hlo ha hb hJ hw S)
      (psi_nonneg hY)
    rw [mul_left_comm (psi Y) (∑ j ∈ J, psi (w j)), hval] at H
    simp only [psi_mul hY, ← mul_sum]
    exact H

end WalkJensen

variable {I J : Finset ℕ} {y w : ℕ → ℝ}

/-- The 3/2-mass estimate for any set of increments in [lo, 2 lo) and any
finite set of observed shifts. The weights on positive lengths need only be
nonnegative. Zero total step mass and empty windows are allowed. -/
theorem walkMixture_jensen (S : Finset ℤ)
    {lo : ℕ} (hI : ∀ x ∈ I, lo ≤ x ∧ x < 2 * lo) (hy : ∀ x ∈ I, 0 ≤ y x)
    (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * ∑ x ∈ I, y x * Real.sqrt (y x) := by
  let a := fun x : I => (x.val : ℤ)
  have hinj : Injective a := fun _ _ he => Subtype.ext (Nat.cast_inj.mp he)
  have ha (x : I) : (lo : ℤ) ≤ a x := Int.ofNat_le.mpr (hI _ x.property).1
  have hb (x : I) : a x < 2 * (lo : ℤ) := by
    simpa only [a, Nat.cast_mul, Nat.cast_ofNat] using Int.ofNat_lt.mpr (hI _ x.property).2
  have H := WalkJensen.weighted_bound (fun x : I => y x) (fun x => hy _ x.property)
    hinj (Int.natCast_nonneg lo) ha hb hJ hw S
  simpa only [WalkJensen.psi, sum_coe_sort I y,
    sum_coe_sort I (fun x => y x * Real.sqrt (y x))] using H

/-- Apply the interval estimate at the actual scale t of a walk window,
using the least integer at least t / √2 as the lower bound. -/
theorem walkMixture_jensen_window (S : Finset ℤ) {t : ℝ}
    (hI : ∀ x ∈ I, t / Real.sqrt 2 ≤ x ∧ (x : ℝ) < t * Real.sqrt 2)
    (hy : ∀ x ∈ I, 0 ≤ y x) (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * ∑ x ∈ I, y x * Real.sqrt (y x) := by
  let r := t / Real.sqrt 2
  have hscale : t * Real.sqrt 2 = 2 * r := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    unfold r
    rw [← mul_div_assoc, eq_div_iff hs, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    ring
  refine walkMixture_jensen S (lo := ⌈r⌉₊) ?_ hy hJ hw
  intro x hx
  refine ⟨Nat.ceil_le.mpr (hI _ hx).1, ?_⟩
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ((hI _ hx).2.trans_eq hscale).trans_le
    (mul_le_mul_of_nonneg_left (Nat.le_ceil r) (by norm_num))

/-- Form used in the Hölder estimate, after bounding the step mass by √D. -/
theorem walkMixture_jensen_sqrt (S : Finset ℤ) {t D : ℝ}
    (hI : ∀ x ∈ I, t / Real.sqrt 2 ≤ x ∧ (x : ℝ) < t * Real.sqrt 2)
    (hy : ∀ x ∈ I, 0 ≤ y x) (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hD : (∑ x ∈ I, y x * Real.sqrt (y x)) ≤ Real.sqrt D) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * Real.sqrt D := by
  exact (walkMixture_jensen_window S hI hy hJ hw).trans (mul_le_mul_of_nonneg_left hD
    (sum_nonneg fun j hj => mul_nonneg (hw j hj) (Real.sqrt_nonneg _)))

/-- The window estimate summed over all integer shifts. -/
theorem walkMixture_jensen_finsum {t : ℝ}
    (hI : ∀ x ∈ I, t / Real.sqrt 2 ≤ x ∧ (x : ℝ) < t * Real.sqrt 2)
    (hy : ∀ x ∈ I, 0 ≤ y x) (hJ : ∀ j ∈ J, 0 < j) (hw : ∀ j ∈ J, 0 ≤ w j) :
    let Y := ∑ x ∈ I, y x
    let Q := walkMixture (fun x : I => y x / Y) (fun x => (x.val : ℤ)) J w
    (∑ᶠ n, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * ∑ x ∈ I, y x * Real.sqrt (y x) := by
  intro Y Q
  have hQ : HasFiniteSupport Q := walkMixture_finite _ _ _ _
  have h : HasFiniteSupport (fun n => (Y * Q n) * Real.sqrt (Y * Q n)) :=
    (hQ.fun_mul_right (fun _ => Y)).fun_mul_left _
  rw [finsum_eq_sum_of_support_subset _ (s := h.toFinset) (by rw [h.coe_toFinset])]
  exact walkMixture_jensen_window _ hI hy hJ hw

end Peng
end

-- Holder.lean
/-!
The scalar estimate in the walk window. We write the three-halves power of a
nonnegative real `x` as `x * Real.sqrt x`. Two Cauchy–Schwarz inequalities
give the cubed form of Hölder without introducing any fractional powers.
-/

namespace Peng
open Finset

/-- Finite Hölder for the conjugate exponents 3/2 and 3. -/
theorem holder_three_halves {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, x i * y i) ^ 3 ≤
      (∑ i ∈ s, x i * Real.sqrt (x i)) ^ 2 * ∑ i ∈ s, y i ^ 3 := by
  let S := ∑ i ∈ s, x i * y i
  let A := ∑ i ∈ s, x i * Real.sqrt (x i)
  let U := ∑ i ∈ s, Real.sqrt (x i) * y i ^ 2
  let V := ∑ i ∈ s, y i ^ 3
  have hxy : ∀ i ∈ s, 0 ≤ x i * y i := fun i hi => mul_nonneg (hx i hi) (hy i hi)
  have hu : ∀ i ∈ s, 0 ≤ Real.sqrt (x i) * y i ^ 2 :=
    fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hv : ∀ i ∈ s, 0 ≤ y i ^ 3 := fun i hi => pow_nonneg (hy i hi) _
  have h₁ : S ^ 2 ≤ A * U := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hx i hi) (Real.sqrt_nonneg (x i))) hu ?_
    intro i hi
    apply le_of_eq
    calc
      _ = x i * Real.sqrt (x i) ^ 2 * y i ^ 2 := by rw [Real.sq_sqrt (hx i hi)]; ring
      _ = _ := by ring
  have h₂ : U ^ 2 ≤ S * V := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hxy hv ?_
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hx i hi)]
    exact le_of_eq (by ring)
  change S ^ 3 ≤ A ^ 2 * V
  rcases (show 0 ≤ S from sum_nonneg hxy).eq_or_lt with hS | hS
  · rw [← hS, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg hv)
  apply le_of_mul_le_mul_of_pos_right _ hS
  calc
    S ^ 3 * S = (S ^ 2) ^ 2 := by ring
    _ ≤ (A * U) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = A ^ 2 * U ^ 2 := mul_pow _ _ _
    _ ≤ A ^ 2 * (S * V) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = A ^ 2 * V * S := by ring

/-- Weighted AM-GM in the scale used to integrate the walk windows. -/
theorem window_amgm {D J z : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) (hz : 0 < z) :
    D * J ^ 2 ≤ ((z ^ 2 * D + 2 * J / z) / 3) ^ 3 := by
  have ham (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a * b ^ 2 ≤ ((a + 2 * b) / 3) ^ 3 := by
    have h : 0 ≤ (a - b) ^ 2 * (a + 8 * b) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith only [h]
  calc
    D * J ^ 2 = (z ^ 2 * D) * (J / z) ^ 2 := by field_simp
    _ ≤ ((z ^ 2 * D + 2 * (J / z)) / 3) ^ 3 :=
      ham _ _ (by positivity) (by positivity)
    _ = _ := by rw [mul_div_assoc]

/-- The window estimate for any upper mass factor `W`. No division by the
walk mass `Y` is used, so an empty window is included. -/
theorem holder_window_of_mass {ι : Type*} (s : Finset ι) (Q T : ι → ℝ)
    {Y W γ D J B z : ℝ}
    (hY : 0 ≤ Y) (hQ : ∀ i ∈ s, 0 ≤ Q i) (hT : ∀ i ∈ s, 0 ≤ T i)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hz : 0 < z)
    (hwalk : (∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i)) ≤ W * Real.sqrt D)
    (hshift : (∑ i ∈ s, T i ^ 3) ≤ γ * J ^ 2)
    (hscale : B ^ 3 = γ * W ^ 2) :
    Y * (∑ i ∈ s, Q i * T i) ≤ B * (z ^ 2 * D + 2 * J / z) / 3 := by
  have hX : ∀ i ∈ s, 0 ≤ Y * Q i := fun i hi => mul_nonneg hY (hQ i hi)
  have hmass : 0 ≤ ∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i) :=
    sum_nonneg fun i hi => mul_nonneg (hX i hi) (Real.sqrt_nonneg _)
  have hcube : 0 ≤ ∑ i ∈ s, T i ^ 3 :=
    sum_nonneg fun i hi => pow_nonneg (hT i hi) _
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  calc
    (Y * (∑ i ∈ s, Q i * T i)) ^ 3 = (∑ i ∈ s, (Y * Q i) * T i) ^ 3 := by
      simp only [mul_sum, mul_assoc]
    _ ≤ (∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i)) ^ 2 * (∑ i ∈ s, T i ^ 3) :=
      holder_three_halves s (fun i => Y * Q i) T hX hT
    _ ≤ (W * Real.sqrt D) ^ 2 * (γ * J ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ hmass hwalk 2) hshift hcube (sq_nonneg _)
    _ = B ^ 3 * (D * J ^ 2) := by rw [mul_pow, Real.sq_sqrt hD, hscale]; ring
    _ ≤ B ^ 3 * ((z ^ 2 * D + 2 * J / z) / 3) ^ 3 :=
      mul_le_mul_of_nonneg_left (window_amgm hD hJ hz) (pow_nonneg hB _)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

/-- Peng's window estimate with the explicit finite sum of walk weights. -/
theorem holder_window {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (Q T : ι → ℝ) (w : κ → ℝ) {Y γ D J B z : ℝ}
    (hY : 0 ≤ Y) (hQ : ∀ i ∈ s, 0 ≤ Q i) (hT : ∀ i ∈ s, 0 ≤ T i)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hz : 0 < z)
    (hwalk : (∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i)) ≤
      (∑ j ∈ t, w j * Real.sqrt (w j)) * Real.sqrt D)
    (hshift : (∑ i ∈ s, T i ^ 3) ≤ γ * J ^ 2)
    (hscale : B ^ 3 = γ * (∑ j ∈ t, w j * Real.sqrt (w j)) ^ 2) :
    Y * (∑ i ∈ s, Q i * T i) ≤ B * (z ^ 2 * D + 2 * J / z) / 3 :=
  holder_window_of_mass s Q T hY hQ hT hD hJ hB hz hwalk hshift hscale

end Peng

-- Coupling.lean
/-!
# Coupling the shifts in one window

The endpoint distribution of the walk is finitely supported on positive
integers. This lets us apply the cubic autocorrelation estimate just on
that support. The 3/2 mass on the other side of Hölder is controlled by
the Jensen estimate for the explicit mixture of paths.
-/

noncomputable section

namespace Peng

open Finset Function

theorem autocorr_nonneg {Z : ℤ → ℝ} (hZ₀ : ∀ i, 0 ≤ Z i) (n : ℤ) :
    0 ≤ autocorr Z n :=
  finsum_nonneg fun i => mul_nonneg (hZ₀ i) (hZ₀ (i + n))

/-- The pairwise window condition puts all increments in [lo, 2 lo). -/
private theorem window_interval {I : Finset ℕ}
    (hI : ∀ i ∈ I, ∀ j ∈ I, i < j + j) :
    ∃ lo : ℕ, ∀ i ∈ I, lo ≤ i ∧ i < 2 * lo := by
  by_cases h : I.Nonempty
  · refine ⟨I.min' h, fun i hi => ⟨I.min'_le i hi, ?_⟩⟩
    rw [two_mul]
    exact hI i hi _ (I.min'_mem h)
  · exact ⟨1, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- Coupling estimate for one window, conditional on the step mass bound
and the positive-shift cubic inequality. Both empty windows and zero mass
are included. The pairwise condition with i = j forces positive steps. -/
theorem coupling (I : Finset ℕ) (y : ℕ → ℝ) (Z : ℤ → ℝ) (J : Finset ℕ) (w : ℕ → ℝ)
    {γ D P B z : ℝ} (hZ : HasFiniteSupport Z) (hZ₀ : ∀ i, 0 ≤ Z i)
    (hy : ∀ i ∈ I, 0 ≤ y i) (hI : ∀ i ∈ I, ∀ j ∈ I, i < j + j)
    (hJ : ∀ j ∈ J, 0 < j) (hw₀ : ∀ j ∈ J, 0 ≤ w j) (hw : ∑ j ∈ J, w j = 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hB : 0 ≤ B) (hz : 0 < z)
    (hmass : (∑ i ∈ I, y i * Real.sqrt (y i)) ≤ Real.sqrt D)
    (hshift : ∀ S : Finset ℤ, (∀ n ∈ S, 0 < n) →
      (∑ n ∈ S, (autocorr Z n) ^ 3) ≤ γ * P ^ 2)
    (hscale : B ^ 3 = γ * (∑ j ∈ J, w j * Real.sqrt (w j)) ^ 2) :
    walkMoment J w * ∑ i ∈ I, y i * autocorr Z i ≤
      (walkMoment J w - 1) * (∑ i ∈ I, y i) * autocorr Z 0 +
      B * (z ^ 2 * D + 2 * P / z) / 3 := by
  let Y := ∑ i ∈ I, y i
  let p := fun i : I => y i / Y
  let a := fun i : I => (i.val : ℤ)
  let Q := walkMixture p a J w
  have hY : 0 ≤ Y := sum_nonneg hy
  have hp (i : I) : 0 ≤ p i := div_nonneg (hy i i.property) hY
  have ha (i : I) : 0 < a i := by
    have := hI i i.property i i.property
    unfold a
    omega
  have hQ : HasFiniteSupport Q := walkMixture_finite p a J w
  let S := hQ.toFinset
  have hS (n : ℤ) (hn : n ∈ S) : 0 < n := by
    have hne : Q n ≠ 0 := hQ.mem_toFinset.mp hn
    exact lt_of_not_ge fun h => hne (walkMixture_eq_zero_of_nonpos p a ha hJ w h)
  have he : (∑ᶠ n, Q n * autocorr Z n) = ∑ n ∈ S, Q n * autocorr Z n := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro n hn
    exact hQ.mem_toFinset.mpr (support_mul_subset_left Q (autocorr Z) hn)
  obtain ⟨lo, hlo⟩ := window_interval hI
  have hwalk : (∑ n ∈ S, (Y * Q n) * Real.sqrt (Y * Q n)) ≤
      (∑ j ∈ J, w j * Real.sqrt (w j)) * Real.sqrt D :=
    (walkMixture_jensen S hlo hy hJ hw₀).trans (mul_le_mul_of_nonneg_left hmass
      (sum_nonneg fun j hj => mul_nonneg (hw₀ j hj) (Real.sqrt_nonneg _)))
  refine (autocorr_window_le hZ I y hy hw₀ hw).trans (add_le_add le_rfl ?_)
  change Y * (∑ᶠ n, Q n * autocorr Z n) ≤ _
  rw [he]
  exact holder_window S J Q (autocorr Z) w hY
    (fun n _ => walkMixture_nonneg hp a hw₀ n) (fun n _ => autocorr_nonneg hZ₀ n)
    hD hP hB hz hwalk (hshift S hS) hscale

end Peng
end

-- Application.lean
/-! The two remaining inputs to the universal estimate are explicit. -/
noncomputable section
namespace Peng.Cert
open Finset Real Function OMA.S_arxiv_2606_27606

/-- Positive-shift inequality for arbitrary nonnegative finite sequences. -/
def PositiveYoung : Prop :=
  ∀ Z : ℤ → ℝ, HasFiniteSupport Z → (∀ i, 0 ≤ Z i) →
    ∀ S : Finset ℤ, (∀ n ∈ S, 0 < n) →
      (∑ n ∈ S, (autocorr Z n)^3) ≤ gamma * (∑ᶠ i, Z i * Real.sqrt (Z i))^4

lemma liftZ_mass {N : ℕ} {Z : ℕ → ℝ} (cut : ∀ i, N < i → Z i = 0) :
    (∑ᶠ i, liftZ N Z i * Real.sqrt (liftZ N Z i)) =
      ∑ i ∈ Icc 1 N, Z i * Real.sqrt (Z i) := by
  let f := fun i : ℤ => liftZ N Z i * Real.sqrt (liftZ N Z i)
  have he : support f ⊆ ↑(asInts N) := by
    intro i hi
    exact liftZ_support N Z (show i ∈ support (liftZ N Z) from
      fun hz => hi (by simp [f,hz]))
  change (∑ᶠ i, f i) = _
  rw [finsum_eq_sum_of_support_subset f he, asInts, sum_image (by
    intro i _ j _ h; exact Int.ofNat_injective h)]
  refine sum_congr rfl fun b hb => ?_
  unfold f
  rw [liftZ_cast cut (mem_Icc.mp hb).1]

namespace Row

def dprod (w : Row) (x : ℕ → ℝ) (N : ℕ) (q : ℝ) :=
  (∑ a ∈ indices N q, w.dX x a) * (∑ b ∈ indices N q, w.dV x b)
def jprod (w : Row) (x : ℕ → ℝ) (N : ℕ) (q : ℝ) :=
  (∑ a ∈ Icc 1 N, w.jX x q a) * (∑ b ∈ Icc 1 N, w.jV x q b)

variable {N : ℕ} {x : ℕ → ℝ} {w : Row}

lemma vanish (w : Row) (cut : ∀ i, N < i → x i = 0) (q : ℝ) :
    ∀ i, N < i → w.Z x q i = 0 := by
  intro i hi
  simp [Z,y,cut i hi]

lemma znn (w : Row) (hx : ∀ i, 0 ≤ x i) (q : ℝ) (i : ℕ) : 0 ≤ w.Z x q i :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i)) (Real.exp_pos _).le

lemma dprod_nn (w : Row) (hx : ∀ i, 0 ≤ x i) (N : ℕ) (q : ℝ) : 0 ≤ w.dprod x N q :=
  mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i) (Real.exp_pos _).le)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

lemma jprod_nn (w : Row) (hx : ∀ i, 0 ≤ x i) (N : ℕ) (q : ℝ) : 0 ≤ w.jprod x N q := by
  have hp (i : ℕ) : 0 ≤ w.psi i q :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  exact mul_nonneg
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hx i) (hp i)) (Real.exp_pos _).le)
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hp i)) (Real.exp_pos _).le)

lemma shifted (young : PositiveYoung) (w : Row) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (q : ℝ) (S : Finset ℤ) (hs : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, (autocorr (liftZ N (w.Z x q)) n)^3) ≤ gamma * (w.jprod x N q)^2 := by
  have he := young _ (liftZ_finite N _) (liftZ_nn N (w.znn hx q)) S hs
  rw [liftZ_mass (w.vanish cut q)] at he
  have hm : (∑ i ∈ Icc 1 N, w.Z x q i * Real.sqrt (w.Z x q i)) ≤
      Real.sqrt (w.jprod x N q) :=
    weighted_cauchy _ x (fun i => w.phi i q) (fun i => w.t*Real.log i)
      (fun i _ => hx i) (fun i _ => (Real.exp_pos _).le)
  have hh := pow_le_pow_left₀ (sum_nonneg fun i _ =>
    mul_nonneg (w.znn hx q i) (Real.sqrt_nonneg (w.Z x q i))) hm 4
  rw [show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt _),Real.sq_sqrt (w.jprod_nn hx _ _)] at hh
  exact he.trans (mul_le_mul_of_nonneg_left hh (by unfold gamma; positivity))

lemma left_sum (w : Row) (cut : ∀ i, N < i → x i = 0) (q : ℝ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.left x a b q) =
      w.p * (w.M * ∑ a ∈ indices N q,
        y x a * autocorr (liftZ N (w.Z x q)) a) := by
  rw [← sum_hits]
  simp only [corr_shift (w.vanish cut q),left, mul_sum]

lemma right_sum (w : Row) (cut : ∀ i, N < i → x i = 0) (q : ℝ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.right x a b q) =
      w.p * ((w.M-1) * (∑ a ∈ indices N q, y x a) * autocorr (liftZ N (w.Z x q)) 0 +
        w.B * (w.z^2 * w.dprod x N q + 2*w.jprod x N q/w.z) / 3) := by
  have he : autocorr (liftZ N (w.Z x q)) 0 = ∑ b ∈ Icc 1 N, (w.Z x q b)^2 := by
    simpa only [Nat.cast_zero,zero_add,pow_two] using corr_shift (w.vanish cut q) 0
  rw [he,dprod,jprod,← sum_hits,← sum_hits,← sum_hits]
  simp only [right, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul]
  ring

lemma pointwise (young : PositiveYoung) (hw : w.Regular) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) : w.Pointwise N x := by
  intro q
  rw [w.left_sum cut q, w.right_sum cut q]
  apply mul_le_mul_of_nonneg_left _ hw.1.le
  have he : w.M = walkMoment (Icc 1 74) w.lam :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact coupling (indices N q) (y x) (liftZ N (w.Z x q)) (Icc 1 74) w.lam
    (liftZ_finite N _) (liftZ_nn N (w.znn hx q))
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i))
    (fun _ hi _ hj => indices_double hi hj)
    (fun _ hj => (mem_Icc.mp hj).1)
    (fun i _ => lam_nonneg hw i) (lam_sum hw)
    (w.dprod_nn hx N q) (w.jprod_nn hx N q) w.B_nn hw.2.2.2.2.2.2.2.1
    (weighted_cauchy_one _ x (fun i => w.u*Real.log i) (fun i _ => hx i))
    (shifted young w hx cut q) w.B_cube

end Row

/-- Exact conditional reduction with the finite-sequence assumptions of Peng 3.4. -/
theorem peng_2002927 (box : CompactMargins) (young : PositiveYoung)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x := by
  have he {w : Row} (hw : w.Regular) : w.Estimate N x :=
    Row.integrate hw (Row.pointwise young hw hx cut)
  exact bound_of_rows box N x hx cut (he regular1) (he regular2) (he regular3) (he regular4)

end Peng.Cert
end

-- Transport.lean
/-!
Translate a contiguous support to a finite vector. The correlation
used by the transport calculation counts exactly the same pairs.
-/
noncomputable section
namespace Peng.Cert
open Finset Function

def vec (Z : ℤ → ℝ) (l : ℤ) (i : ℕ) := Z (l+i)
def interval (l : ℤ) (M : ℕ) := (range M).image (fun i : ℕ => l+(i:ℤ))

lemma interval_mem {i l : ℤ} {M : ℕ} : i ∈ interval l M ↔ l ≤ i ∧ i < l+M := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    omega
  · intro h
    exact mem_image.mpr ⟨(i-l).toNat,mem_range.mpr (by omega),by omega⟩

lemma vec_mass {Z : ℤ → ℝ} {l : ℤ} {M : ℕ}
    (hs : support Z ⊆ ↑(interval l M)) :
    Ramps.normMass M (vec Z l) = ∑ᶠ i, Z i * Real.sqrt (Z i) := by
  have he : support (fun i => Z i * Real.sqrt (Z i)) ⊆ ↑(interval l M) := by
    intro i hi
    apply hs
    exact fun hz => hi (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ he, interval, sum_image (by
    intro i _ j _ h; dsimp at h; omega)]
  rfl

lemma vec_corr {Z : ℤ → ℝ} {l : ℤ} {M : ℕ}
    (hs : support Z ⊆ ↑(interval l M)) (n : ℕ) :
    Ramps.corr M (vec Z l) n = autocorr Z n := by
  have he : support (fun i => Z i * Z (i+n)) ⊆ ↑(interval l M) := by
    intro i hi
    apply hs
    exact fun hz => hi (by simp [hz])
  rw [autocorr,finsum_eq_sum_of_support_subset _ he, interval, sum_image (by
    intro i _ j _ h; dsimp at h; omega),Ramps.corr,Ramps.cells,sum_product]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_ite_eq,vec]
  split
  · rw [Nat.cast_add,add_assoc]
  · have hh : Z (l + i + n) = 0 := by
      by_contra hn
      have hh := interval_mem.mp (hs hn)
      rename_i h
      rw [mem_range] at h
      omega
    rw [hh,mul_zero]

lemma positive_prefix (f : ℤ → ℝ) (k : ℕ) :
    (∑ i ∈ Icc 1 (k:ℤ), f i) = ∑ n ∈ range k, f ((n+1:ℕ):ℤ) := by
  have he : Icc 1 (k:ℤ) = (range k).image (fun n : ℕ => ((n+1:ℕ):ℤ)) := by
    ext i
    rw [mem_Icc,mem_image]
    constructor
    · intro h
      exact ⟨(i-1).toNat,mem_range.mpr (by omega),by omega⟩
    · rintro ⟨j,hj,rfl⟩
      have := mem_range.mp hj
      omega
  rw [he,sum_image (by intro i _ j _ h; dsimp at h; omega)]

lemma vec_prefix_le {Z : ℤ → ℝ} {l : ℤ} {M : ℕ}
    (hs : support Z ⊆ ↑(interval l M)) (hn : ∀ i, 0 ≤ Z i) (k : ℕ) :
    (∑ i ∈ Icc 1 (k:ℤ), (autocorr Z i)^3) ≤ ∑ n ∈ range M,
      Ramps.corr M (vec Z l) (n+1)^3 := by
  rw [positive_prefix (fun i => (autocorr Z i)^3)]
  simp only [← vec_corr hs]
  rcases le_total k M with hle|hge
  · apply sum_le_sum_of_subset_of_nonneg (range_mono hle)
    intro i _ _
    rw [vec_corr hs]
    exact pow_nonneg (autocorr_nonneg hn _) 3
  · apply le_of_eq
    symm
    refine sum_subset (range_mono hge) fun i hi hm => ?_
    have hlt : M ≤ i := le_of_not_gt (fun h => hm (mem_range.mpr h))
    have hz : Ramps.corr M (vec Z l) (i+1) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hb := mem_range.mp (mem_product.mp hp).2
      exact if_neg (by omega)
    rw [hz]
    norm_num

end Peng.Cert
end

-- RampsCheck.lean
/-!
# An integer reference certificate for the finite transport bound

There are 3073 reference weights G and 6146 convolution bounds D.
Each block contains at most 256 unsigned integers, least significant
entry first, with 40 bits per G and 57 bits per D. The choice of the
numbers is immaterial to the proof. Only the integer inequalities checked
by Lean below are used.
-/

namespace Peng.Ramps.Concrete
open Finset

private def G0 : Nat := 0x342d7600003329720000322a4b0000312feb0000303a3c00002f492900002e5c9d00002d748200002c90c400002bb14f00002ad610000029fef20000292be40000285cd200002791a9000026ca5800002606cc00002546f50000248ac1000023d2200000231cff0000226b50000021bd0300002112060000206a4c00001fc5c400001f246000001e861200001deaca00001d527a00001cbd1500001c2a8d00001b9ad400001b0ddd00001a839c000019fc030000197706000018f49800001874ae000017f73b0000177c34000017038e0000168d3d0000161936000015a76e00001537da000014ca710000145f27000013f5f30000138ecb00001329a4000012c676000012653600001205dc000011a85f0000114cb5000010f2d60000109ab9000010445600000fefa400000f9c9c00000f4b3400000efb6600000ead2a00000e607800000e154900000dcb9500000d835500000d3c8200000cf71500000cb30800000c705300000c2ef100000beeda00000bb00800000b727600000b361d00000afaf700000ac0fe00000a882d00000a507d00000a19ea000009e46e000009b0030000097ca40000094a4c00000918f7000008e89e000008b93e0000088ad00000085d5200000830be000008050f000007da41000007b05000000787370000075ef3000007377f00000710d7000006eaf6000006c5db000006a17f0000067de00000065afb00000638ca000006174b000005f67b000005d656000005b6d800000597fe00000579c60000055c2b0000053f2b00000522c300000506ef000004ebae000004d0fb000004b6d50000049d3700000484210000046b8e000004537d0000043beb00000424d40000040e38000003f813000003e263000003cd26000003b859000003a3fa00000390070000037c7e000003695d00000356a10000034449000003325300000320bc0000030f83000002fea5000002ee22000002ddf7000002ce22000002bea2000002af75000002a099000002920c00000283ce00000275dc00000268350000025ad80000024dc200000240f3000002346900000228220000021c1e000002105a00000204d7000001f991000001ee88000001e3bb000001d929000001ced0000001c4af000001bac5000001b111000001a7920000019e46000001952d0000018c46000001838f0000017b0800000172b00000016a8500000162860000015ab4000001530c0000014b8e000001443a0000013d0d00000136080000012f2a000001287100000121de0000011b6e00000115230000010ef900000108f2000001030d000000fd47000000f7a2000000f21c000000ecb5000000e76b000000e23f000000dd30000000d83d000000d365000000cea8000000ca06000000c57d000000c10e000000bcb8000000b879000000b453000000b043000000ac4b000000a868000000a49c000000a0e50000009d4200000099b4000000963a00000092d40000008f800000008c40000000891100000085f500000082ea0000007ff10000007d080000007a30000000776700000074af00000072060000006f6c0000006ce10000006a6400000067f50000006595000000634100000060fb0000005ec20000005c960000005a760000005862000000565a000000545e000000526d00000050870000004eac0000004cdc0000004b16000000495a00000047a90000004601000000446200000042cd00000041410000003fbe0000003e430000003cd10000003b680000003a0700000038ad000000375c0000003612

private def G1 : Nat := 0x12dd615000129200f3001247bb620011fe8cc70011b6715600116f655100112965050010e46cca0010a0790600105d862700101b90a9000fda9513000f9a8ff5000f5b7dec000f1d5ba0000ee025c2000ea3d90f000e68724e000e2dee51000df449f3000dbb821a000d8393b7000d4c7bc2000d163741000ce0c33f000cac1cd5000c784123000c452d52000c12de95000be1522a000bb08554000b807564000b511faf000b228197000af49883000ac761e4000a9adb35000a6f01f7000a43d3b5000a194e020009ef6e770009c632b700099d986d0009759d4b00094e3f0b0009277b6f00090150400008dbbb4d0008b6ba710008924b8800086e6c7b00084b1b3500082855ad00080619dd0007e465c80007c337770007a28cf90007826465000762bbd80007439175000724e366000706afdb0006e8f50b0006cbb1320006aee29100069287730006769e2500065b24fc0006401a510006257c8500060b49fd0005f181240005d8206a0005bf26470005a6913400058e5fb3000576904900055f218200054811ef000531602300051b0aba00050510520004ef6f910004da271d0004c535a70004b099de00049c527b0004885e39000474bbd80004616a1d00044e67d000043bb3be0004294cb9000417319700040561320003f3da680003e29c1a0003d1a52f0003c0f4920003b0892f0003a061f90003907de7000380dbf00003717b130003625a5000035378ac000344d52f0003366ee500032844dc00031a562800030ca1de0002ff27180002f1e4f10002e4da8b0002d807080002cb698f0002bf01480002b2cd610002a6cd0900029aff7300028f63d4000283f965000278bf6100026db507000262d9970002582c5600024dac8a000243597d000239327a00022f36d000022565d100021bbed00002124124000208ec250001ffbf2f0001f6b9a00001eddad70001e522380001dc8f270001d4210b0001cbd74e0001c3b15b0001bbaea10001b3ce8f0001ac10980001a4743000019cf8cc0001959de700018e62fa00018747820001804afd0001796ced000172acd200016c0a31000165849200015f1b7a000158ce760001529d0f00014c86d30001468b52000140aa1c00013ae2c400013534dd00012f9fff00012a23bf000124bfb800011f738400011a3ebf000115210600011019fa00010b293a0001064e6a000101892c0000fcd9250000f83dfd0000f3b75b0000ef44e80000eae64e0000e69b3b0000e2635a0000de3e5b0000da2bed0000d62bc10000d23d890000ce60fa0000ca95c70000c6dba60000c3324f0000bf997a0000bc10df0000b8983a0000b52f460000b1d5bf0000ae8b640000ab4ff20000a823290000a504cb0000a1f49900009ef25600009bfdc600009916ac0000963cd00000936ff7000090afe900008dfc6e00008b5550000088ba590000862b53000083a80b000081304d00007ec3e800007c62a800007a0c5e000077c0da0000757feb00007349640000711d1700006efad700006ce27700006ad3cc000068ceab000066d2ea000064e05f000062f6e3000061164c00005f3e7200005d6f3100005ba860000059e9db000058337c0000568520000054dea20000533fe0000051a8b6000050190300004e90a600004d0f7d00004b956900004a2249000048b5fe0000475069000045f16d00004498eb00004346c7000041fae3000040b52300003f756c00003e3ba200003d07aa00003bd96a00003ab0c80000398daa0000386ff700003757970000364472000035366e

private def G2 : Nat := 0x27ef003490277709c0902700547710268add7f302616a2052025a39f39a02531d2529024c1388a502451cf205023e39358802376827bc0230a99d7a0229fd6be80223636876021cdb68e0021665432c021000cdac0209addefc02036c4e0201fd3bf1ef01f71ca23c01f10e36af01eb10875201e5236c7d01df46becf01d97a572e01d3be0eca01ce11bf1b01c87541df01c2e8711d01bd6b272301b7fd3e8501b29e921f01ad4efd1301a80e5ac601a2dc86e8019db95d6a0198a4ba8401939e7ab4018ea67aba0189bc979c0184e0aea40180129d5f017b52419e01769f79750171fa233a016d621d860168d747360164597f65015fe8a574015b84990101572d39ef0152e2685f014ea404b3014a71ef8d01464c09d0014232349c013e245152013a22419101362be7370132412460012e61db65012a8deede0126c5419f012307b6b9011f55317b011bad956e011810c65701147ea83a0110f71f53010d7a1019010a075f4001069ef1b3010340ac9a00ffec755500fca2317e00f961c6e800f62b1b9e00f2fe15e400efda9c3600ecc0954700e9afe80200e6a87b8b00e3aa373800e0b5029a00ddc8c57500dae567c600d80ad1bc00d538ebbc00d26f9e6200cfaed27d00ccf6710e00ca46634e00c79e92a600c4fee8b400c2674f4900bfd7b06600bd4ff64200bad00b4400b857da0300b5e74d4a00b37e501400b11ccd8b00aec2b10c00ac6fe62200aa24588800a7dff42a00a5a2a51f00a36c57b200a13cf858009f1473b6009cf2b6a0009ad7ae140098c347400096b56f7d0094ae14530092ad23740090b28abf008ebe383c008cd01a23008ae81ed300890634d700872a4ae50085544fdb00838432c40081b9e2d2007ff54f60007e3667f3007c7d1c38007ac95c0400791b17560077723e510075cec143007430909e0072979cfd007103d720006f752fee006deb9874006c6701e5006ae75d9700696c9d080067f6b1d80066858dce00651922d50063b162f900624e406c0060efad84005f959cb7005e4000a2005ceecc01005ba1f1b3005a5964bb005915183b0057d4ff770056990dd600556136de00542d6e360052fda7a50051d1d7140050a9f089004f85e82b004e65b241004d494330004c308f7b004b1b8bc6004a0a2cd10048fc677a0047f230c00046eb7dba0045e843a20044e877ca0043ec0fa40042f300be0041fd40c200410ac57400401b84b7003f2f7488003e468b00003d60be51003c7e04ca003b9e54d4003ac1a4f20039e7ebc20039111ffb00383d386d00376c2c0300369df1c10035d280c2003509d03d003443d77e0033808ded0032bfeb07003201e66200314677ac00308d96aa002fd73b38002f235d4a002e71f4e9002dc2fa37002d16656b002c6c2ed1002bc44ecd002b1ebdd9002a7b74820029da6b6c00293b9b5000289efcfc002804895400276c394e0026d605f5002641e86a0025afd9e000251fd39f002491cf02002405c57800237bb0810022f389b300226d4ab60021e8ed430021666b270020e5be42002066e084001fe9cbf0001f6e7a9c001ef4e6ae001e7d0a5c001e06dff2001d9261c7001d1f8a49001cae53f1001c3eb94d001bd0b4f9001b6441a3001af95a06001a8ff8f0001a28193e0019c1b5db00195cc9c40018f9500200189743b10018369ff90017d760110017797f4000171cf8db0016c1c845001667e8f000160f565a0015b80c1200156205b100150d3ee20014b9b3590014675edb0014163d380013c64a4f0013778208001329e05d

private def G3 : Nat := 0x1eeee6e6441eb0c5155c1e7301743d1e359bc10d1df893b95c1dbbe91a251d7f9b9fd51d43ab06481d081708ce1cccdf622c1c9203cca01c578401e11c1d5fbb211be396b1121baa289be61b711533511b385c2e8b1afffd44541ac7f82af51a904c98411a58fa41991a2200dbed19eb601bbe19b517b520197f275bbe19498ec2da19144d9d4e18df639d9118aad075b9187693d77a1842ad7429180f1cfcc117dbe221e017a8fc93d017766c027f1744301d8c171248944116e0b5159716af75503a167e88f28a164defaa9b161da9263815edb512e615be131de6158ec2f435155fc4428e153116b56e1502b9f91414d4adb98414a6f1a2871479855fb0144c689c59141f9b03a913f31c409613c6ebfde3139b09e624136f75a3c113442ee0f613193547d312ee88824212c4283a08129a1418c012704bc7e81246cef0d7121d9d3cc911f4b654d811cc19e20411a3c78d30117bbeff281153ffe09d112c89da2e11055c946110de77b7ac10b7daec72109185db07106b782bb01045b186a510203194110ffaf7fc190fd60466d50fb1567c570f8cede4af0f68ca47e30f44eb4dfa0f21509efa0efdf9e2e50edae6c1c20eb816e39a0e9589f0790e733f90710e51376b9b0e2f712a180e0dec74110deca8f1bb0dcba64b580daae429330d8a6233ab0d6a2013290d4a1d702b0d2a59f3400d0ad545090ceb8f0e3d0ccc86f7a80cadbcaa2c0c8f2fcec40c70e00e850c52cd129b0c34f684510c175c0d0b0bf9fd564e0bdcda09bb0bbff1d1130ba34456380b86d1432e0b6a98421c0b4e98fd4b0b32d31f2b0b174652500afbf241760ae0d697800ac5f2ff780aab4724950a90d2b2360a769553e60a5c8eb55c0a42be827d0a2924675b0a0fc0103809f691298409dd975fe209c4d2602409ac41d7500993e5729f097bbcdf7c0963c7cb89094c05e49c093476d8c2091d1a563d0905f00b8808eef7a75808d830d89808c19b4e6e08ab36b83c089502c59c087eff266608692b8aaf085387a2c6083e131f3c0828cdb0dc0813b708b307feced80d07ea14d07507d588a3b807c12a03e407acf8a3470798f4347407851c6a40077170f7c3075df1905a074a9de7a5073775b189072478a2330711a66e1306fefec9df06ec816a9806da2e058206c804502a06b604006506a42ccc5306927e6a580680f89126066f9af7b6065e65554c064d576177063c70d40f062bb16539061b18cd65060aa6c54e05fa5b05fc05ea3548c305da35474505ca5abb6e05baa55f7b05ab14edf3059ba921ae058c61b5d1057d3e65ce056e3eed66055f6308ac0550aa73fd054214ec090533a22dce052551f6990517240408050918140a04fb2de4da04ed65350904dfbdc37404d2374f4b04c4d1980d04b78c5d8c04aa675fe9049d625f9804907d1d5e0483b75a4f047710d7d3046a8957a4045e209bca0451d666a30445aa7add04399c9b76042dac8bc10421da0f61041624ea4c040a8ce0c903ff11b77103f3b3333003e871194403dd4b2f3b03d2413af903c75302b103bc804ce703b1c8e07503a72c8484039cab008f0392441c650387f7a025037dc554400373ad01790369ae70e6035fc96bed0355fdbc46034c4b2bfa0342b185650339309333032fc82062032677f841031d3fe66f03141fb6dd030b1735ce0302262fd202f94c71ce02f089c8f402e7de02c902df48ed1f02d6ca561c02ce620c3302c60fde2802bdd39b0e02b5ad124802ad9c138702a5a06ece029db9f46b0295e874fe028e2bc175028683ab0a

private def G4 : Nat := 0x8c4a9ab4698bbd057bc28b2f7339128aa1e5056f8a145bf8c38986d929cd88f95dae1b886bea9a0987de8100bc875121f42186c3ce84e7863687c27f85a94ebb17851c247b9a848f0a0fa88402008198837508da7382e82421f3825b535e7b81ce97951d8141f1c99080b562fe2f8028ec33f97f9c8e6a8d7f104aa0267e8421d19b7df814fa5b7d6c25146a7ce05318607c549ffd697bc90cb93c7b3d9a401f7ab24984e37a271b78e1799c110bf779112b2c8978866ac77c77fbd0c83677715e189c76e713a10d765cf2486475d2faf3f475492e878774bf8de55c743619ee2473acd381047323bb7b8e729ad2b9c572121a1616718992695a71013c8ad4707919502f6ff1298d7d6f696e15346ee1e7b82f6e5a9745ab6dd37d8b466d4c9b54ff6cc5f16d346c3f809c9f6bb949aa586b334d5bd16aad8c74d96a2807b79669a2bfe487691db5ba826898e9f6b568145d54a26790108e21670c045b5d66883972d66604b0895c65816a521264fe677e6e647ba8be3463f92ebf786376fa2ea062f50bb65f627363ffb761f203b1f86170eb72be60f01be5f6606f95add65fef596ae45f6f67bbf05eefc13e175e70668cc25df15841a75d7296f4c55cf4233c685c75fdad295bf826d9eb5b7a9f53dc5afd67aa775a80806b825a03ea230e5987a55b7a590bb29d6f5890126fe45814c5581b5799cbd9a4571f26765c56a4d5ae6d562ada004e55b133e8c75537e3e2ec54beea6821544647f01a53cdfcf0db535609deb952de6f2c5952672d4ab351f044a9125179b5b514510380daa8508da6841750182719fa4fa30303454f2e3aa53f4eb9ce63894e45bea01d4dd20bbb4c4d5eb613c64cebbe06914c7923ef154c06e827134b950b06ad4b238ce4634ab26e15174a41aeec0d49d14fbaea496150d1b848f1b27ee74882750f4c481398ce2547a51e0518473704fc3546c94df9f8465bf9434b45ef071b82458277c46745164b7e2e44aa828782443f1d1d8143d41b7bbd43697ddc3f42ff44778942956f8495422bff38db41c2f3c84d415a4d655e40f20c40ff408a308aa34022ba70413fbbaa1e543f54ffbfdf3eeebb7e6c3e88dd820f3e2365f1683dbe54f1a63d59aaa6843cf56732523c918ab5ef3c2e1550d23bcb0721053b6860432e3b0620d28a3aa448e8f53a42d89ee739e1d00b7839812f44633920f65e0538c1256b623861bc7e253802bba6a437a422f3df3745f2738436e82a31f1368aca3a36362dd2961635d1434e0a35751c694335195dedac34be07dfeb34631a43673408951a4433ae78656a3354c4248432fb78560632a294f72c324a1a03fa31f2077745319a5d4ab031431b76af30ec41f2893095d0b45d303fc7b11f2fea26dca12f94ee298e2f401d89722eebb4ecb92e97b442b22e441b79922df0ea7e762d9e213d642d4bbfa14e2cf9c594172ca832fe8f2c5707c87c2c0643d8992bb5e714972b65f161222b1662a1e22ac73ab97f2a7879899f2a2a1ef2ed29dc2ad519298e9d0eda2941757df428f4b3ff3328a8586e75285c62a6a72810d281cc27c5a7d8f9277ae2845e2730825b4426e6873410269cf0e4482653bf4091260af21cb525c2894ba4257a849f752532e3e96a24eba6f9f424a4cda0b0245e57ac6f241844eb3423d2952a39238d4835f123485dda092303d5e16b22bfb01641227bec41f622388a2d3b21f589a00421b2ea61912170ac386a212eceea6620ed523caa20ac35f3af206b79d340202b1d9e7f1feb2117e61fab84014b1f6c461be11f2d672838

private def G5 : Nat := 0xe8d430078de8d2d0ef97e8d087cc3fe8cd54a46be8c93781c0e8c43070a7e8be3f8048e8b764c28fe8afa04c24e8a6f23474e89d5a95a8e892d98cabe8876f3924e87b1bbd7be86ddf3ed3e85fb9e50ce850abdac2e840b54d4de82fd66cbfe81e0f6be1e80b608037e7f7c9e1fae7e34bcc1ae7cde67c3ce7b79a32b8e7a067329ae7884dc19ce76f4e282be75568b161e73a9dab04e71eed6586e702583405e6e4de6c42e6c68066a9e6a73e7e4ae6871910d6e666107ea0e644252a9be621577a56e5fda7d5fee5d916a856e5b3a45eb9e58d51691ae5661e39fae53e0b466fe51519061ce4eb47f32fe4c0988a61e4950b4af1e468a0b6a4e43b5951c2e40d35a311e3de3633d4e3ae5b8fcae37da64529e34c16e49de319ae0142e2e66c30a5e2b2520abfe27d6029f3e247972b0ae210f7ad31e1d98251f5e1a137bd41e16818955ae12e2582dbe0f35f30b5e0b7c64c27e07b5b84bfe03e1f8c55e000131705dfc136db30df818b9177df4111f4b4deffcac1fedebdb6b89cde7ad69a08de372b29ebddf2b52e16ddad756e80dd676cb542dd209bce94dcd90388c8dc90a4b447dc4780238cdbfd96ab21dbb2e9219adb67785f92db1b453fa6dace509e71da809b5a8ada3226547cd9e2f26ec5d993008dcfd9425197eed8f0e6755bd89ec01031d84bdf5463d7f8452fc1d7a3f291ead74ee86c4ed6f927b227d6a2b15875d64b8655f8d5f3a7a32fd59b163a4ed541d31740d4e7df379cd48d3b9aa4d431e94141d3d5e92df9d3793c64f1d31be3ebe5d2bde0ca22d25f340883d1ffdeb16cd19fe1d0c4d13f3e73f2d0ddf5a9d6d07c0882c6d019781087cfb645664acf527198a6ceedfdbd92ce88eaec64ce233a3dc5cdbceccbb4cd5603b17accee800baacc8662f817cc1dad95d4cbb461052dcb4a7e679fcae006dfd6ca74fb91a8ca095da20dc99d2e371ec9306e780cc8c31f8d1bc855429fa1c7e6d8d9fac777e3678ac7086374b1c6985a2eccc627c8c42bc5b6b0640dc545123e9cc4d2ef84e6c4604968d9c3ed211d3dc37977d5b0c3054ec69ec290a7253dc21b82278ac1a5e10440c12fc4f2d4c0b92f2b71c04220e6f1bfca9b5ed9bf529fcd52beda2f6d25be614b79b6bde7f52efdbd6e2dc982bcf3f68657bc7950a315bbfe3d5dd1bb82bdf51dbb06d3a7ffba8a7fb5efba0dc35ecdb9909fe2deb9131682c8b895287f8cb816d71a7fb798239548b7190f31d6b6999b3260b619c8d95bb59999697bb5190e25a4b4982850f1b416e92ea4b395520226b313640f02b2912098dfb20e88e37bb18b9e32a3b10861ca33b084d4ee0eb000f8e218af7cceea34aef8584a3dae739645feadee8a2134ad69351f81ace3988470ac5db59366abd78d8fa4ab5121bc41aaca735c23aa4383b1fba9bc540041a934e5892ea8ad398eb7a82551528aa79d2e1608a714d11a3da68c3b9fe3a6036ee755a57a6c308fa4f134bb29a467c9c64fa3de2c90c2a3545e58cda2ca605c46a24033d886a1b5da0a65a12b542e36a0a0a37fc2a015c93a449f8ac698669eff9cd4389e744d27309de8d8ca259d5d40f5479cd186e0219c45abc18f9bb9b0cfbb9b2d97401c9aa160476d9a150d19ad99889eea1798fc16eb23986f764e7c97e2be45009755effeba96c90caae0963c1577cb95af0b92f99521f029049494c465a09407897397937a407cc792eceaaa1a925f89238791d21d10099144a795a390b729d9529029a4ff148f9c1a29dd8f0e8a7b968e80f715198df36116308d65c99d8e8cd831c8cc

private def G6 : Nat := 0x8d65c99d8e8df36116308e80f715198f0e8a7b968f9c1a29dd9029a4ff1490b729d9529144a795a391d21d1009925f89238792eceaaa1a937a407cc794078973979494c465a09521f0290495af0b92f9963c1577cb96c90caae09755effeba97e2be4500986f764e7c98fc16eb2399889eea179a150d19ad9aa160476d9b2d97401c9bb9b0cfbb9c45abc18f9cd186e0219d5d40f5479de8d8ca259e744d27309eff9cd4389f8ac69866a015c93a44a0a0a37fc2a12b542e36a1b5da0a65a24033d886a2ca605c46a3545e58cda3de2c90c2a467c9c64fa4f134bb29a57a6c308fa6036ee755a68c3b9fe3a714d11a3da79d2e1608a82551528aa8ad398eb7a934e5892ea9bc540041aa4383b1fbaaca735c23ab5121bc41abd78d8fa4ac5db59366ace3988470ad69351f81adee8a2134ae739645feaef8584a3daf7cceea34b000f8e218b084d4ee0eb10861ca33b18b9e32a3b20e88e37bb2912098dfb313640f02b395520226b416e92ea4b4982850f1b5190e25a4b59999697bb619c8d95bb6999b3260b7190f31d6b798239548b816d71a7fb895287f8cb9131682c8b9909fe2deba0dc35ecdba8a7fb5efbb06d3a7ffbb82bdf51dbbfe3d5dd1bc7950a315bcf3f68657bd6e2dc982bde7f52efdbe614b79b6beda2f6d25bf529fcd52bfca9b5ed9c04220e6f1c0b92f2b71c12fc4f2d4c1a5e10440c21b82278ac290a7253dc3054ec69ec37977d5b0c3ed211d3dc4604968d9c4d2ef84e6c545123e9cc5b6b0640dc627c8c42bc6985a2eccc7086374b1c777e3678ac7e6d8d9fac855429fa1c8c31f8d1bc9306e780cc99d2e371eca095da20dca74fb91a8cae006dfd6cb4a7e679fcbb461052dcc1dad95d4cc8662f817ccee800baacd5603b17acdbceccbb4ce233a3dc5ce88eaec64ceedfdbd92cf527198a6cfb645664ad019781087d07c0882c6d0ddf5a9d6d13f3e73f2d19fe1d0c4d1ffdeb16cd25f340883d2bde0ca22d31be3ebe5d3793c64f1d3d5e92df9d431e94141d48d3b9aa4d4e7df379cd541d31740d59b163a4ed5f3a7a32fd64b8655f8d6a2b15875d6f927b227d74ee86c4ed7a3f291ead7f8452fc1d84bdf5463d89ec01031d8f0e6755bd9425197eed993008dcfd9e2f26ec5da3226547cda809b5a8adace509e71db1b453fa6db67785f92dbb2e9219adbfd96ab21dc4780238cdc90a4b447dcd90388c8dd209bce94dd676cb542ddad756e80ddf2b52e16de372b29ebde7ad69a08debdb6b89cdeffcac1fedf4111f4b4df818b9177dfc136db30e000131705e03e1f8c55e07b5b84bfe0b7c64c27e0f35f30b5e12e2582dbe16818955ae1a137bd41e1d98251f5e210f7ad31e247972b0ae27d6029f3e2b2520abfe2e66c30a5e319ae0142e34c16e49de37da64529e3ae5b8fcae3de3633d4e40d35a311e43b5951c2e468a0b6a4e4950b4af1e4c0988a61e4eb47f32fe51519061ce53e0b466fe5661e39fae58d51691ae5b3a45eb9e5d916a856e5fda7d5fee621577a56e644252a9be666107ea0e6871910d6e6a73e7e4ae6c68066a9e6e4de6c42e702583405e71eed6586e73a9dab04e75568b161e76f4e282be7884dc19ce7a067329ae7b79a32b8e7cde67c3ce7e34bcc1ae7f7c9e1fae80b608037e81e0f6be1e82fd66cbfe840b54d4de850abdac2e85fb9e50ce86ddf3ed3e87b1bbd7be8876f3924e892d98cabe89d5a95a8e8a6f23474e8afa04c24e8b764c28fe8be3f8048e8c43070a7e8c93781c0e8cd54a46be8d087cc3fe8d2d0ef97e8d430078de8d4a51000

private def G7 : Nat := 0x1f6c461be11fab84014b1feb2117e6202b1d9e7f206b79d34020ac35f3af20ed523caa212eceea662170ac386a21b2ea619121f589a00422388a2d3b227bec41f622bfb016412303d5e16b23485dda09238d4835f123d2952a39241844eb34245e57ac6f24a4cda0b024eba6f9f42532e3e96a257a849f7525c2894ba4260af21cb52653bf4091269cf0e44826e68734102730825b44277ae2845e27c5a7d8f92810d281cc285c62a6a728a8586e7528f4b3ff332941757df4298e9d0eda29dc2ad5192a2a1ef2ed2a7879899f2ac73ab97f2b1662a1e22b65f161222bb5e714972c0643d8992c5707c87c2ca832fe8f2cf9c594172d4bbfa14e2d9e213d642df0ea7e762e441b79922e97b442b22eebb4ecb92f401d89722f94ee298e2fea26dca1303fc7b11f3095d0b45d30ec41f28931431b76af319a5d4ab031f2077745324a1a03fa32a294f72c32fb7856063354c4248433ae78656a3408951a4434631a436734be07dfeb35195dedac35751c694335d1434e0a362dd29616368aca3a3636e82a31f13745f2738437a422f3df3802bba6a43861bc7e2538c1256b623920f65e0539812f446339e1d00b783a42d89ee73aa448e8f53b0620d28a3b6860432e3bcb0721053c2e1550d23c918ab5ef3cf56732523d59aaa6843dbe54f1a63e2365f1683e88dd820f3eeebb7e6c3f54ffbfdf3fbbaa1e544022ba7041408a308aa340f20c40ff415a4d655e41c2f3c84d422bff38db42956f849542ff44778943697ddc3f43d41b7bbd443f1d1d8144aa82878245164b7e2e458277c46745ef071b82465bf9434b46c94df9f8473704fc3547a51e0518481398ce254882750f4c48f1b27ee7496150d1b849d14fbaea4a41aeec0d4ab26e15174b238ce4634b950b06ad4c06e827134c7923ef154cebbe06914d5eb613c64dd20bbb4c4e45bea01d4eb9ce63894f2e3aa53f4fa303034550182719fa508da68417510380daa85179b5b51451f044a91252672d4ab352de6f2c59535609deb953cdfcf0db544647f01a54beea68215537e3e2ec55b133e8c7562ada004e56a4d5ae6d571f26765c5799cbd9a45814c5581b5890126fe4590bb29d6f5987a55b7a5a03ea230e5a80806b825afd67aa775b7a9f53dc5bf826d9eb5c75fdad295cf4233c685d7296f4c55df15841a75e70668cc25eefc13e175f6f67bbf05fef596ae4606f95add660f01be5f66170eb72be61f203b1f8627363ffb762f50bb65f6376fa2ea063f92ebf78647ba8be3464fe677e6e65816a52126604b0895c66883972d6670c045b5d6790108e2168145d54a26898e9f6b5691db5ba8269a2bfe4876a2807b7966aad8c74d96b334d5bd16bb949aa586c3f809c9f6cc5f16d346d4c9b54ff6dd37d8b466e5a9745ab6ee1e7b82f6f696e15346ff1298d7d707919502f71013c8ad4718992695a72121a1616729ad2b9c57323bb7b8e73acd38104743619ee2474bf8de55c75492e878775d2faf3f4765cf2486476e713a10d77715e189c77fbd0c83678866ac77c79112b2c89799c110bf77a271b78e17ab24984e37b3d9a401f7bc90cb93c7c549ffd697ce05318607d6c25146a7df814fa5b7e8421d19b7f104aa0267f9c8e6a8d8028ec33f980b562fe2f8141f1c99081ce97951d825b535e7b82e82421f3837508da738402008198848f0a0fa8851c247b9a85a94ebb17863687c27f86c3ce84e7875121f42187de8100bc886bea9a0988f95dae1b8986d929cd8a145bf8c38aa1e5056f8b2f7339128bbd057bc28c4a9ab4698cd831c8cc

private def G8 : Nat := 0x28e2bc1750295e874fe029db9f46b02a5a06ece02ad9c138702b5ad124802bdd39b0e02c60fde2802ce620c3302d6ca561c02df48ed1f02e7de02c902f089c8f402f94c71ce0302262fd2030b1735ce03141fb6dd031d3fe66f032677f841032fc8206203393093330342b18565034c4b2bfa0355fdbc46035fc96bed0369ae70e60373ad0179037dc554400387f7a0250392441c65039cab008f03a72c848403b1c8e07503bc804ce703c75302b103d2413af903dd4b2f3b03e871194403f3b3333003ff11b771040a8ce0c9041624ea4c0421da0f61042dac8bc104399c9b760445aa7add0451d666a3045e209bca046a8957a4047710d7d30483b75a4f04907d1d5e049d625f9804aa675fe904b78c5d8c04c4d1980d04d2374f4b04dfbdc37404ed65350904fb2de4da050918140a0517240408052551f6990533a22dce054214ec090550aa73fd055f6308ac056e3eed66057d3e65ce058c61b5d1059ba921ae05ab14edf305baa55f7b05ca5abb6e05da35474505ea3548c305fa5b05fc060aa6c54e061b18cd65062bb16539063c70d40f064d576177065e65554c066f9af7b60680f8912606927e6a5806a42ccc5306b604006506c804502a06da2e058206ec816a9806fefec9df0711a66e13072478a233073775b189074a9de7a5075df1905a077170f7c307851c6a400798f4347407acf8a34707c12a03e407d588a3b807ea14d07507feced80d0813b708b30828cdb0dc083e131f3c085387a2c608692b8aaf087eff2666089502c59c08ab36b83c08c19b4e6e08d830d89808eef7a7580905f00b88091d1a563d093476d8c2094c05e49c0963c7cb89097bbcdf7c0993e5729f09ac41d75009c4d2602409dd975fe209f69129840a0fc010380a2924675b0a42be827d0a5c8eb55c0a769553e60a90d2b2360aab4724950ac5f2ff780ae0d697800afbf241760b174652500b32d31f2b0b4e98fd4b0b6a98421c0b86d1432e0ba34456380bbff1d1130bdcda09bb0bf9fd564e0c175c0d0b0c34f684510c52cd129b0c70e00e850c8f2fcec40cadbcaa2c0ccc86f7a80ceb8f0e3d0d0ad545090d2a59f3400d4a1d702b0d6a2013290d8a6233ab0daae429330dcba64b580deca8f1bb0e0dec74110e2f712a180e51376b9b0e733f90710e9589f0790eb816e39a0edae6c1c20efdf9e2e50f21509efa0f44eb4dfa0f68ca47e30f8cede4af0fb1567c570fd60466d50ffaf7fc1910203194111045b186a5106b782bb0109185db0710b7daec7210de77b7ac11055c9461112c89da2e1153ffe09d117bbeff2811a3c78d3011cc19e20411f4b654d8121d9d3cc91246cef0d712704bc7e8129a1418c012c4283a0812ee88824213193547d313442ee0f6136f75a3c1139b09e62413c6ebfde313f31c4096141f9b03a9144c689c591479855fb014a6f1a28714d4adb9841502b9f914153116b56e155fc4428e158ec2f43515be131de615edb512e6161da92638164defaa9b167e88f28a16af75503a16e0b5159717124894411744301d8c17766c027f17a8fc93d017dbe221e0180f1cfcc11842ad7429187693d77a18aad075b918df639d9119144d9d4e19498ec2da197f275bbe19b517b52019eb601bbe1a2200dbed1a58fa41991a904c98411ac7f82af51afffd44541b385c2e8b1b711533511baa289be61be396b1121c1d5fbb211c578401e11c9203cca01cccdf622c1d081708ce1d43ab06481d7f9b9fd51dbbe91a251df893b95c1e359bc10d1e7301743d1eb0c5155c1eeee6e6441f2d672838

private def G9 : Nat := 0x137782080013c64a4f0014163d380014675edb0014b9b35900150d3ee200156205b10015b80c1200160f565a001667e8f00016c1c84500171cf8db0017797f400017d760110018369ff900189743b10018f9500200195cc9c40019c1b5db001a28193e001a8ff8f0001af95a06001b6441a3001bd0b4f9001c3eb94d001cae53f1001d1f8a49001d9261c7001e06dff2001e7d0a5c001ef4e6ae001f6e7a9c001fe9cbf0002066e0840020e5be420021666b270021e8ed4300226d4ab60022f389b300237bb081002405c578002491cf0200251fd39f0025afd9e0002641e86a0026d605f500276c394e002804895400289efcfc00293b9b500029da6b6c002a7b7482002b1ebdd9002bc44ecd002c6c2ed1002d16656b002dc2fa37002e71f4e9002f235d4a002fd73b3800308d96aa00314677ac003201e6620032bfeb070033808ded003443d77e003509d03d0035d280c200369df1c100376c2c0300383d386d0039111ffb0039e7ebc2003ac1a4f2003b9e54d4003c7e04ca003d60be51003e468b00003f2f748800401b84b700410ac5740041fd40c20042f300be0043ec0fa40044e877ca0045e843a20046eb7dba0047f230c00048fc677a004a0a2cd1004b1b8bc6004c308f7b004d494330004e65b241004f85e82b0050a9f0890051d1d7140052fda7a500542d6e3600556136de0056990dd60057d4ff77005915183b005a5964bb005ba1f1b3005ceecc01005e4000a2005f959cb70060efad8400624e406c0063b162f900651922d50066858dce0067f6b1d800696c9d08006ae75d97006c6701e5006deb9874006f752fee007103d7200072979cfd007430909e0075cec1430077723e5100791b1756007ac95c04007c7d1c38007e3667f3007ff54f600081b9e2d200838432c40085544fdb00872a4ae500890634d7008ae81ed3008cd01a23008ebe383c0090b28abf0092ad23740094ae14530096b56f7d0098c34740009ad7ae14009cf2b6a0009f1473b600a13cf85800a36c57b200a5a2a51f00a7dff42a00aa24588800ac6fe62200aec2b10c00b11ccd8b00b37e501400b5e74d4a00b857da0300bad00b4400bd4ff64200bfd7b06600c2674f4900c4fee8b400c79e92a600ca46634e00ccf6710e00cfaed27d00d26f9e6200d538ebbc00d80ad1bc00dae567c600ddc8c57500e0b5029a00e3aa373800e6a87b8b00e9afe80200ecc0954700efda9c3600f2fe15e400f62b1b9e00f961c6e800fca2317e00ffec7555010340ac9a01069ef1b3010a075f40010d7a10190110f71f5301147ea83a011810c657011bad956e011f55317b012307b6b90126c5419f012a8deede012e61db65013241246001362be737013a224191013e245152014232349c01464c09d0014a71ef8d014ea404b30152e2685f01572d39ef015b849901015fe8a5740164597f650168d74736016d621d860171fa233a01769f7975017b52419e0180129d5f0184e0aea40189bc979c018ea67aba01939e7ab40198a4ba84019db95d6a01a2dc86e801a80e5ac601ad4efd1301b29e921f01b7fd3e8501bd6b272301c2e8711d01c87541df01ce11bf1b01d3be0eca01d97a572e01df46becf01e5236c7d01eb10875201f10e36af01f71ca23c01fd3bf1ef02036c4e020209addefc021000cdac021665432c021cdb68e002236368760229fd6be80230a99d7a02376827bc023e39358802451cf205024c1388a502531d2529025a39f39a02616a20520268add7f302700547710277709c09027ef00349028683ab0a

private def G10 : Nat := 0x36447200003757970000386ff70000398daa00003ab0c800003bd96a00003d07aa00003e3ba200003f756c000040b523000041fae300004346c700004498eb000045f16d0000475069000048b5fe00004a224900004b956900004d0f7d00004e90a60000501903000051a8b60000533fe0000054dea20000568520000058337c000059e9db00005ba86000005d6f3100005f3e72000061164c000062f6e3000064e05f000066d2ea000068ceab00006ad3cc00006ce27700006efad70000711d1700007349640000757feb000077c0da00007a0c5e00007c62a800007ec3e8000081304d000083a80b0000862b53000088ba5900008b555000008dfc6e000090afe90000936ff70000963cd000009916ac00009bfdc600009ef2560000a1f4990000a504cb0000a823290000ab4ff20000ae8b640000b1d5bf0000b52f460000b8983a0000bc10df0000bf997a0000c3324f0000c6dba60000ca95c70000ce60fa0000d23d890000d62bc10000da2bed0000de3e5b0000e2635a0000e69b3b0000eae64e0000ef44e80000f3b75b0000f83dfd0000fcd925000101892c0001064e6a00010b293a00011019fa000115210600011a3ebf00011f7384000124bfb800012a23bf00012f9fff00013534dd00013ae2c4000140aa1c0001468b5200014c86d30001529d0f000158ce7600015f1b7a000165849200016c0a31000172acd20001796ced0001804afd000187478200018e62fa0001959de700019cf8cc0001a474300001ac10980001b3ce8f0001bbaea10001c3b15b0001cbd74e0001d4210b0001dc8f270001e522380001eddad70001f6b9a00001ffbf2f000208ec25000212412400021bbed000022565d100022f36d0000239327a000243597d00024dac8a0002582c56000262d99700026db507000278bf61000283f96500028f63d400029aff730002a6cd090002b2cd610002bf01480002cb698f0002d807080002e4da8b0002f1e4f10002ff271800030ca1de00031a562800032844dc0003366ee5000344d52f00035378ac0003625a500003717b13000380dbf00003907de70003a061f90003b0892f0003c0f4920003d1a52f0003e29c1a0003f3da68000405613200041731970004294cb900043bb3be00044e67d00004616a1d000474bbd80004885e3900049c527b0004b099de0004c535a70004da271d0004ef6f91000505105200051b0aba000531602300054811ef00055f2182000576904900058e5fb30005a691340005bf26470005d8206a0005f1812400060b49fd0006257c850006401a5100065b24fc0006769e2500069287730006aee2910006cbb1320006e8f50b000706afdb000724e3660007439175000762bbd800078264650007a28cf90007c337770007e465c800080619dd00082855ad00084b1b3500086e6c7b0008924b880008b6ba710008dbbb4d00090150400009277b6f00094e3f0b0009759d4b00099d986d0009c632b70009ef6e77000a194e02000a43d3b5000a6f01f7000a9adb35000ac761e4000af49883000b228197000b511faf000b807564000bb08554000be1522a000c12de95000c452d52000c784123000cac1cd5000ce0c33f000d163741000d4c7bc2000d8393b7000dbb821a000df449f3000e2dee51000e68724e000ea3d90f000ee025c2000f1d5ba0000f5b7dec000f9a8ff5000fda951300101b90a900105d86270010a079060010e46cca001129650500116f65510011b671560011fe8cc7001247bb6200129200f30012dd6150001329e05d

private def G11 : Nat := 0x375c00000038ad0000003a070000003b680000003cd10000003e430000003fbe000000414100000042cd0000004462000000460100000047a9000000495a0000004b160000004cdc0000004eac0000005087000000526d000000545e000000565a00000058620000005a760000005c960000005ec200000060fb0000006341000000659500000067f50000006a640000006ce10000006f6c000000720600000074af00000077670000007a300000007d080000007ff100000082ea00000085f500000089110000008c400000008f8000000092d4000000963a00000099b40000009d42000000a0e5000000a49c000000a868000000ac4b000000b043000000b453000000b879000000bcb8000000c10e000000c57d000000ca06000000cea8000000d365000000d83d000000dd30000000e23f000000e76b000000ecb5000000f21c000000f7a2000000fd47000001030d00000108f20000010ef900000115230000011b6e00000121de00000128710000012f2a00000136080000013d0d000001443a0000014b8e000001530c0000015ab400000162860000016a8500000172b00000017b08000001838f0000018c46000001952d0000019e46000001a792000001b111000001bac5000001c4af000001ced0000001d929000001e3bb000001ee88000001f99100000204d7000002105a0000021c1e0000022822000002346900000240f30000024dc20000025ad8000002683500000275dc00000283ce000002920c000002a099000002af75000002bea2000002ce22000002ddf7000002ee22000002fea50000030f8300000320bc0000033253000003444900000356a1000003695d0000037c7e0000039007000003a3fa000003b859000003cd26000003e263000003f8130000040e3800000424d40000043beb000004537d0000046b8e00000484210000049d37000004b6d5000004d0fb000004ebae00000506ef00000522c30000053f2b0000055c2b00000579c600000597fe000005b6d8000005d656000005f67b000006174b00000638ca0000065afb0000067de0000006a17f000006c5db000006eaf600000710d7000007377f0000075ef30000078737000007b050000007da41000008050f00000830be0000085d520000088ad0000008b93e000008e89e00000918f70000094a4c0000097ca4000009b003000009e46e00000a19ea00000a507d00000a882d00000ac0fe00000afaf700000b361d00000b727600000bb00800000beeda00000c2ef100000c705300000cb30800000cf71500000d3c8200000d835500000dcb9500000e154900000e607800000ead2a00000efb6600000f4b3400000f9c9c00000fefa400001044560000109ab9000010f2d60000114cb5000011a85f00001205dc0000126536000012c67600001329a40000138ecb000013f5f30000145f27000014ca7100001537da000015a76e00001619360000168d3d000017038e0000177c34000017f73b00001874ae000018f4980000197706000019fc0300001a839c00001b0ddd00001b9ad400001c2a8d00001cbd1500001d527a00001deaca00001e861200001f246000001fc5c40000206a4c0000211206000021bd030000226b500000231cff000023d2200000248ac100002546f500002606cc000026ca5800002791a90000285cd20000292be4000029fef200002ad61000002bb14f00002c90c400002d748200002e5c9d00002f49290000303a3c0000312feb0000322a4b00003329720000342d76000035366e

private def G12 : Nat := 0x3612

private def GBlock (i : Nat) : Nat :=
  (if i < 6 then (if i < 3 then (if i < 1 then G0 else (if i < 2 then G1 else G2)) else (if i < 4 then G3 else (if i < 5 then G4 else G5))) else (if i < 9 then (if i < 7 then G6 else (if i < 8 then G7 else G8)) else (if i < 11 then (if i < 10 then G9 else G10) else (if i < 12 then G11 else G12))))

def G (i : Nat) : Nat :=
  (GBlock (i / 256) >>> (40 * (i % 256))) % (2^40)

private def D0 : Nat := 0x378551580000001b567fb80000000d75f41400000006a0b71b00000003436ae0000000019b552780000000ca864bc000000063b6dae000000031182a00000000182bdf280000000be6881000000005dbe8ba00000002e27251000000016b8da240000000b2fba780000000581d78900000002b612238000000155b09340000000a8360ee000000052ceda7000000028c3c5f8000000141142a000000009e0e89c00000004dce2a10000000264cd49000000012da6c680000000947c664000000049171d9000000023fa307800000011b57b6800000008b77684000000044a5a52000000021c9d8c800000010a172a4000000082f7c3200000004075e7f00000001fb9e7c00000000f9d628c00000007af614400000003c8441900000001dc891800000000ea868480000000736b5da000000038cd3f100000001bf422900000000dc1ad1400000006c510080000000354d9cb00000001a3afeb80000000ce865a4000000065a0b8c000000032024330000000189b9fc80000000c1bd19000000005f5498000000002ee845e0000000171494880000000b5b3ab40000000596701400000002bfce01000000015a47f700000000aa5f4c0000000053d2a4e0000000293d7350000000144a15f800000009fb5cac00000004e927c6000000026a7853000000013041f30000000095ad830000000049a1c6e00000002438bd9000000011d1734000000008c3d568000000044fc052000000021eee4e000000010b0fa400000000835ca500000000409cf6400000001fc7e2500000000fa1ab8000000007b0346000000003c8094c00000001dc1ba100000000ea28ca800000007329838000000038a313000000001bda8c500000000db2b12000000006bc812000000003500d8c00000001a1093200000000cd13920000000064d80d0000000031967fa0000000186221a00000000bfd513000000005e52f0800000002e60d16000000016cda2400000000b3631780000000583293800000002b5cc4e0000000155196000000000a7b1d0000000005271244000000028877b6000000013ec92b000000009cb616000000004d0922c000000025de3f00000000129d4230000000092655e0000000047f55d40000000235e802000000011626160000000088b5b3800000004330eb000000002105d360000000103abee000000007f9daf000000003eb729400000001ed1efc00000000f253a70000000077146e000000003a83b7000000001cc0acc00000000e20c3a000000006f118c80000000369271800000001ad000800000000d2c59500000000678d1f8000000032df71c000000018fdfe600000000c4708b00000000607fab000000002f6707400000001748d5200000000b6fec60000000059e21f000000002c25b70000000015aecda00000000aa62bf0000000053add00000000029183780000000142e492000000009e8fb1000000004ddc7380000000263b6f0000000012c5c040000000093798c0000000048681700000000238c6ec00000001173c12000000008914ed00000000434b1e00000000210873400000001036eee000000007f5713000000003e803c000000001eacdf800000000f0e000000000007635d8000000003a026f800000001c773c400000000df7bd4000000006da7a50000000035ccff800000001a6535400000000cf300a0000000065a36b0000000031db7380000000187496400000000bfeb3e000000005e2099000000002e29938000000016a34ac00000000b19d0a00000000571717000000002ab3618000000014ef5a800000000a435e200000000507f3a00000000277514800000001356e840000000097a70e000000004a51bf00000000246b178000000011d82f0000000008be296000000004487c1000000002192038000000010718080000000080db30000000003f1ab1000000001ee69a800000000f2142c00000000768436000000003a044e000000001c65c5800000000de5ee8000000006cd18c00000000353e97000000001a0c8b000000000cbe0b40000000063b78a0000000030c3c70000000017d80e800000000ba82c4000000005b2adc000000002c8e3d0000000015c583800000000aa2ee000000000532070000000002898720000000013d2280000000009acef0000000004b8d3a0000000024dcde0000000011fb338000000008c4c88000000004465ee000000002155cc00000000103dc48000000007e9050000000003d9ea8000000001dfd2c000000000e96c00000000007180c800000000372a46000000001acc31000000000d029c0000000006500480000000030f92a0000000017ba97000000000b7cf200000000058e914000000002af7000000000014bd4e0000000009ffb08000000004d0574000000002505b20000000011c3540000000008811900000000040fae8000000001eeffc000000000eacc90000000006edc00000000003407d0000000001839f4000000000b27b000000000050cfc800000000239290000000000ec88a00000000051241

private def D1 : Nat := 0x8327657480000040b6c57e4000001fee53044000000fc152e430000007c615ad28000003d5ec2fe4000001e47c1eb2000000ef0b9e4500000075f1cbd08000003a3176ad8000001cb648e62000000e2a8bd1e0000006fd48e76800000372cd1db0000001b38e3b8e000000d6e481880000006a05aa4b000000344ede4c80000019ce9a3f0000000cbb741de000000648156190000003195bd25c0000018767fe14000000c119afda0000005f43f5d68000002effa5de400000172fb3114000000b704d47b0000005a4a189c8000002c8ae53f80000015f95ccac000000ad720c1a000000559076b68000002a35dc7040000014d2b01a6000000a45b02a90000005113efc900000027ff000a00000013bae9a940000009bb9b0200000004cd1890b80000025e4d73800000012b14f4e80000009388550c00000048c66b9300000023e5fae080000011b52fa420000008bc1774500000044efe2b7000000220114d780000010c5e1a26000000845fdecb000000414b5a7f8000002034df190000000fe2c43dc0000007d5e92c60000003dd65e2b0000001e80230ec000000f0b3e0a000000076b8d6a50000003a8e96c18000001ce1b8da4000000e3ebce1c000000706a275c0000003771c9ba0000001b5886aac000000d7cb59100000006a6e38c8000000347dd7ac80000019e38016c000000cc4a384000000064c0f32900000031b0bb148000001881a580c000000c16087900000005f5e70b80000002f0887200000001732037f4000000b706c36c0000005a42fb610000002c83668e80000015f3b24e0000000ad35c44e000000556b0a8d0000002a1f9a9a00000014c5d5444000000a3e6ba8200000050d3410a00000027db79ed00000013a79a5180000009b132a160000004c786b0a00000025b56fa600000012983980400000092b4e6f800000048577c3500000023abfa648000001196f47e00000008ac6114c000000446d8ddb00000021bdab5f80000010a316280000000834111d400000040b7dd2d0000001fe9258c0000000fbbf21f40000007c2096980000003d33c9960000001e2d1cc58000000ee0e45e8000000755f8fa400000039ded31f0000001c8855060000000e1150d7c0000006ef92bfe00000036b698ee0000001af9a1a50000000d4ca313800000068e8d6a400000033b8d7c8000000197fe49e8000000c924dd6c000000632a33c800000030e368b6000000181a0de48000000be1cacb40000005db91e1a0000002e343fad00000016c71ab48000000b3a9a2d40000005891a43c0000002ba96a49000000158614f98000000a9c427b800000053b0064a00000029410e99000000145612b10000000a06502bc0000004f10b38400000026f969f50000001336355b00000009785562c0000004ab0481600000024d0cfe40000001225a96c00000008f1e9af4000000468b8af800000022c5a9130000001123a5c90000000872a9c7c000000429f6bdc00000020d6724b000000102f6b4900000007fa374c00000003ee9014a0000001f01bb850000000f4844398000000788388900000003b6586bc0000001d4626f90000000e6d83ee800000071c5840400000038125ae00000001ba268420000000d9e865000000006b64570c00000034ecfde40000001a1543870000000cdaaf738000000655b322400000031f30fe2000000189d8cb20000000c216b3700000005fa583540000002f224f4c000000173a26ab0000000b722ce000000005a3ef3280000002c78978000000015ea02a30000000acc6ec10000000552361e400000029f3df6200000014ac1f5f0000000a2fb1e28000000504ee4c800000027923800000000137f8894000000099b7db080000004bbdc3980000002551cb5400000012635644000000090f5fa98000000476c76080000002330db120000001156ac26000000088aeb1400000004357a18c000000212dbf720000001058b916000000080db8b680000003f7c17000000001f46e62e0000000f68b6850000000797669400000003bd6d0940000001d7ad15c0000000e85e7fb000000072797a780000003864efd40000001bc816840000000daf9a9500000006bdf3a900000003523bba40000001a2d5da40000000ce5248d000000065a26d0800000032109e8000000018a960460000000c25e4c900000005fbe19e00000002f2924b0000000173ae8a40000000b71426c00000005a2d8a200000002c6afaa000000015e0d0da0000000ac6ac71000000054ec44d000000029d3eb48000000149a021a0000000a25994400000004ff60bb80000002761debc000000136573ee000000098d866600000004b46d8a80000002512d89800000012422b8200000008fdf813000000046dada8000000022e4f6c8000000112f3af4000000087678ec000000042ae72b000000020d6701c000000102bc0b200000007f699a700000003ebe32a00000001ee593200000000f36e6e0000000077df0bf00000003b06d9600000001d10c4d80000000e4fe2bc000000070c1a2b

private def D2 : Nat := 0xc915b32ea00000635cd99414000031192173dc00001842c306ed00000bfce57a52800005ec698c7a000002ed4a4e75a00001723cd750200000b6f0a7b7a800005a649b023800002caa013d7000001611a0643900000ae781f4cf000005634a434c400002a981b65ca0000150bafc44e00000a660698470000052348fb1200000289de3e32a00001411753ff3000009ea55ee1b800004e624f420c000026ba56586a000013227003db00000974303893800004abbea4b84000024ec7919b20000123e2487db000009035858d200000473f7cf350000023335cc1c2000011641c5a0a0000089793b4a70000043eb3751740000218e1bcb1c00001093e5ebd200000830aa1d530000040bd5ca83400001ffbda2d0000000fcd1460e3000007ce65b73d800003db442a38c00001e7bc4fbfc00000f0f3f5ff20000077092e28a800003ace509fa400001d0d120e1a00000e5a02e53700000717002492000003809fef64400001baeffa26200000dacff169f000006c17e122d800003565d652e000001a60d40bae00000d07d8199b0000066fdf3ad18000032e06f0cec00001921dd5eac00000c6a35ea8300000621f81472000003078708898000017f17122ee00000bd3c4357c000005d79ee824000002e2c909d50000016ceec06f000000b443230dd00000590abbf7d000002bfb93021c000015b9b196f000000abb3278f30000054cf852a30000029e448bf84000014b12bf69c00000a387aed290000050c5ff70a0000027e58fa6d0000013b4cb9d50000009bbc48e80000004cebf8eda0000025fe51ce84000012c40714f800000944cb5f4f00000493f578f700000242d8513c4000011de5abb60000008d34e44360000045be1819e8000022722aa09c000011034885ec000008670ee6470000042664d3a48000020cb4e76d80000103257c79c000007ffd19650000003f361ea39800001f3806ff7400000f6b14f9460000079d5d313c000003c2bc833e800001db7749e4c00000ead1183fc0000073f7b058900000394599221000001c48c149ec00000df7e38d76000006e5f6b9be000003681f3337800001aeb20277c00000d4b25c682000006909e33e50000033df49f9900000199dcd2a8000000ca6773b600000063f4181ee00000315c221710000018600cb84800000c097b25f2000005f1b2c304000002ef7108c48000017312b4f1800000b73d8c1b6000005a7c611c2000002caeba0a78000016107d309c00000ae53b217400000561516f44000002a81d24e18000014fd5e0fd000000a5d51069e0000051e2caf0100000286f1b7f38000013f730c22c000009dbccba40000004de31637a000002675659878000012fd5ef3b40000096063e770000004a13acba80000024938dd4080000120f58de40000008eacf77520000046725c11f0000022c87e1e200000112c9503840000087acb6e6a0000042fd0a6ef0000021132c8d68000010548fe9d40000081016cb62000003fb1b592e000001f729ae0b000000f86cbdbb8000007aa736720000003c8e71d29000001de5d601a000000ec2d0a9e800000749a5d61400000399169236000001c6bf58ca000000e082b6fd4000006ed754aca0000036b8da326000001b041b5d7800000d566e5a8c00000695ab79ae000003403178460000019ad73208800000cad3071f800000642147de400000316e869ef00000186731e88800000c0c0d6424000005f27ebf3e000002ef99f3aa00000173095c86800000b72a552e0000005a6bad946000002ca2ea7cb000001608e5717800000ae09ca3300000055e9b833e000002a690239b0000014ef6fd57000000a559bcee000000519f5791a00000284a903ed0000013e38bcc48000009d14f37e0000004d89f65760000026464da380000012e497bdb00000095366fd740000049a71cc6600000245b022190000011f1f94e38000008db96d3340000045f46f7200000022878374500000110b1d0f900000086995d99c00000426fae0860000020cab4bec00000102f763460000007fd1e7858000003f16b2278000001f2385f70000000f5e7e471800000795ee3a04000003be76e3e2000001d90f3590000000e97b4e39000000733c5a9740000038dfec796000001c1204de4000000dda9f73f0000006d66830700000035fe4dbd2000001aa5cdbb9000000d26c8f0300000067d9bf7c0000003340c8a7000000194b6be3e000000c7bc1a0280000062929c8a80000030a5a89cc0000018020790d000000bd91ee048000005d8dcef74000002e2b4ce3e0000016c8d2cf6000000b3e7ae8f80000058c831f88000002bd027c3200000159f09128000000aab7497f000000543ec5854000002992bdadc000001483eec90000000a1faf3c38000004feeacb90000002771a476e000001376d0f9200000099ad26430000004bd52c48800000256b828de00000127704df500000091c89ad880000047efa906800000237f0e43a000001183e791e0000008a484979000000443ba67900000021ab0d15e00000109cdda7d

private def D3 : Nat := 0xd98759004580006ba153afdf40003540ef1d1e00001a59514a1110000d097032583000067348ca21b400033102fc71b00001943bce794a0000c8008451dd800062f44493a4400030f57a29856000183912baa5a0000bfc083d8f480005eded2f98800002eeffbe08980001738ea8033f0000b7d3c7096d00005af29e26e600002cfee9e7c1e0001642df9d2810000b0373034318000572e1ad17a00002b21805cf18000155690fffa70000a8e7bdbaf98000538fcb99c7c000295702448c00001473a1032fc0000a1e28925f1800050164096ce0000279eb94ffd80001399b550b4d00009b24c6404e80004cc016e529400025f7f5a5a9e00012c876c6136000094abc23ba38000498bf83994800024620daa95000011ff91597b200008e74e2d9c6800046789a76aa000022dc5dcdab8000113eb3ff98d0000887da59d2280004384bf45d5c000216648549f000010859092365000082c39eff41800040af33b35ec0001fff352a4cc0000fd3dbb79e800007d4479ad6b00003df6cfcd7740001ea691aea480000f294ccabf4000077fdf5cb2f00003b5a764638c0001d5bd0880300000e859dc4056000072ede83aae800038d914188040001c1e6975fa40000de88b22ecd00006e1239ea8000003671a02f8fc0001aedd9257960000d51d3d840200006968e72908000034231b1166400019c9a1064dc0000cc1393103c000064effefd1e000031ec8e8bb8c00018b14721f340000c367ec206d000060a5a283de80002fcd0d637e000017a455f3a980000bb16a5415e00005c8804537d80002dc3b306f5000016a25c41c680000b31c3d0cb60000589567e2fe00002bcfa3421b800015aaecf83d60000ab7552ff8b000054cc20f6a9800029f009f57d400014bd9f0450e0000a41ea65a440000512a931122800028241acf50400013da0d3168e00009d1515098200004daf30e8f80000266b1106cac00012ffd607040000096559a97d500004a587be293800024c42f19a34000122e9ba7bb400008fdd4f27fe00004725038e650000232ebe8bacc000116603b152c000089a966777d00004413652b30800021aa0fa87d800010a5b71dcd2000083b72ee92a000041224b2c598000203579471400000fed62257c800007e041097b200003e506cc41400001ed0588f6900000f3cb4220860000788d8c6fa500003b9c8d715d00001d7a10c1e3c0000e935f7262a000073513b50f1000039057c91a180001c320b009e40000df1195fa2e00006e4ccd37850000368a14f5ef80001af7b61a70c0000d559a02c380000697e086af6000034293c7ba5000019ca8657b3c0000cc09c2b396000064e2c8b4e2000031e1e3a875000018a9f548adc0000c31dd465e600006078fe9ded00002fb30549b50000179581959f40000ba91d47aac00005c3eaeb11500002d9ba616d20000168caed06140000b261e91b5200005831f0c54800002b9ad456d90000158f054789c0000aa8a5dff5c00005450ef4ceb000029afa788fa8000149c11db0bc0000a307a3143c00005099e6ab41000027d9400ff6000013b365d247400009bd64b30ae00004d0b248f7a00002616c6e04f800012d496b37c4000094f30ad30a000049a3075536000024676d3141800011ff3e1c99800008e5ab6ea600000465ffd6a67000022ca6c305180001132f99d5940000880a43a9f20000434084ba530000213f04b7748000106f6a92a48000081fec366cc000040432a1d9b00001fc47f05b080000fb4360331400007c35657f1c00003d6688cf1c00001e5a2a7a2480000f01047d51c000076ab754b0800003aa949e58500001cff5d516600000e5581f5ed80000715e5916ba0000380a23d17a00001bb374652400000db15da898400006c4b91255000003587d9e02600001a75d2edf780000d1449f8c0c00006770b6bc6e000033213bc21000001945e2475780000c7dfc53ec4000062cb7b3826000030d525161a0000182311b59980000bee2d14f7000005e59a7271000002ea27cf8850000170cd62df000000b64976853800005a19196e2000002c883595d900001602aa205b80000ae0f9313e000005607c6742800002a854bc18f000015040d437300000a6312efdd000005223b754b400002898c6906a00001410846205000009eaa7a848800004e6b091a06000026c1b6f64f00001327992a71000009777cca70000004adbebfdf0000024ff37679100001248d9ffbb800009095a1ad7c00004774a2b16e000023506b7d8e00001173d9cc3f000008a0099c26c0000443381aaae000021b47f9e78000010a82fd5fb8000083b57797e000004116ee79580000202aa8a84300000fe577946b800007db11f195800003e1d5f20e800001eb2239e9100000f2b5087d60000077f094293800003b455978e800001d4a355b8300000e795e1218000007270f969c40000388d7292d400001bf22a435c00000dcf4750c8800006d2f8f1138000035f44e257a00001aa955fae100000d2cb6f8c1000006829b1c870000033789dfd9e0000196f132050

private def D4 : Nat := 0xa82c28d99ff8005351852e055800294752df6b500014735cabd40f000a21bd12bb930005050040f39c80027c9e0df379a0013b6479330da0009c402cd363d0004d68a6cae0f400265966160bc80012ffa0d3ccdb000969791f83dd8004a9a9a00c7400024f57998894000124f3459b5760009120630397a00047e510678a7c00239db581bcf80011a4cf91b2a10008bd90e50d6b800454742a500d0002251b6df6d84001100415f7b2100086c00ddf81900042c06f2773040021111d9ed26e0010615a141d4900081d3e706ed8800404fd9ffa790001fdb8c79b39a000fc7eb649b900007d132a2b8a48003df4ccbbbb48001eb0a8e3ef18000f33c860bc27000787c7275c3b0003bae9642c4f4001d901af9640a000ea4c56a0af6000740e658a757800397c8ab1409c001c798d6c4116000e1ab82b0d230006fc7b344e9b800375e03363fec001b6cad73b4f4000d95778ea5850006ba715725d480035525df15c80001a692abaff96000d14dbb7a92f00067ab4f8f0380003358fdd1695400196eb750e292000c98bdf8a36600063d32e8483c00031714a73e04400187d07976f24000c20f8cbc841000601d8869eae8002f9ab00508cc001793d2343078000bad67cb153a0005c893c450aa8002dd49f20d5000016b2d000b0be000b3de7a89eec000591531cd4130002c1e8cb471f40015d9bbfb577e000ad256270b5100055c0592fa300002a77f1e0886800150853389fd8000a6a921237bb0005289aad481400028e04bdc2b3800143e54d4a51e000a067b3809d40004f70272646e80027571bd8702800137b81e504600009a5f2616ae40004c72d659a6c00025dbe6e4b0a80012bf9d6b118a000948d94b6cb70004990c83714a000246e35d36f5c00120a6c465e880008ef12a0974f00046c913e5841000230d951fdfb400115bb527932200089881f25ece000441ad7b666c00021b994d40cac0010b3408393fe0008450bb2c0c8000418538f2e550002071c86f9bf0001010d886f7920007f4952e084f0003f0763aa4c30001f35c6cf2aa0000f744909c7740007a70484b8180003ca08a81a810001e052a1440bc000edd5f838cbc00075c40a599ea0003a4fe6848b20001cdf8f8dd8ac000e4beaffa60c0007143147f2c30003814b6f6f6c8001bc497a17818000dbfbc11e5f00006cebee5daf000035ee41286358001ab3e5b4d73c000d38a4cb782a00068bd2b6b97900033dbd047e1700019ad2018142c000cb678b00c8e00064b56a9e22b00031dcb5394e780018afeff06f4c000c390cab463c00060d3561559d0002ff0466b98200017bc01238e50000bc037066db80005d15a2ca2850002e15dfb008c80016d10243433c000b4bcf5e64b4000597b103e7b60002c4ce21297d80015eea479d4b8000adbae99da340005602682f6240002a94b3b339380015149b76c524000a6faedfbdbe00052aa7e4924800028ecbfa026600014429d5c160c000a07ab8df06a0004f722fdd441000275475b11c4000137862ac05440009a3813032720004c58639a62100025cb4a6388c80012b5a63741480009430d774c28000495c0945faf0002450b6b7a3900011fa250b928c0008e62f3070f4000467c1977f1800022e4380e6c580011459e62f71400088cc63cdb4800043b79557ded000218550088aa8001097d3932e18000836b389a046000410d865c1d3000203384660a58000ff087fdb16c0007e3d907b9f40003e7cfe0a8570001eee5ee6ef48000f4f81001a0800079419a446c20003c0515bad4b0001db56d2c9d00000eb485e4edd80007475940fd5e00039a4ee5ab1a0001c88409c0c68000e1f5fd4d4180006fd7cacd396000375bb03348a0001b666e40cc00000d8fd9c82e6c0006b6699cd74400035288ab075c0001a4f8eb0c5e0000d05c079141c00067206a5380c000330ab42973000019433df0c6d0000c80e255ada40006303b328102000310169ab03d00018411b59c308000c010f72ee380005f0ef8300fe0002f0beec31400001748c97ed330000b86197fa9340005b40ca060ac0002d298d4dc220001659ee13e6c0000b0fd3b801740005797c5965420002b599543cda000157431d52670000a9e12d93064000541293bdee4000299b5c8a5f80001497406f03c0000a30ad15a2f000050afe8ec1ac00027ee3ec426f00013c2c866f0b00009c77a096a400004d6e84c685600026519d23c0e00012f67b04bca000096252aefe600004a4d31cffa800024c4de3f63500012320c3c91a0000901115450c8000474ac51199e00023476de5c4e000117532998f600008a391902d1000044661dc675000021d8bcf438d00010bfa728ff08000849b037e5e0000419e25098dc0002078412df88000101125661d100007f34b554c4c0003ef1cd8622c0001f2575149330000f696b2675700007a0421cefc80003c60132a3f20001ddfd7c17c40000ec83886ce0800075074e4a50800039e7fadb7d40001ca6ecc0b240000e2d4fd89c98000703c51a521c0003788922deec0001b7a3bec76c

private def D5 : Nat := 0x5cfe4a9d472d002e21e785f63dc016e2aab0d513e00b5a5b71c7daf005a1c5f3a8553802cb399cc8b6700162cd59f7d34800b0018b80604800574f7f39e57d002b4fc0641d2300157c3212d655e00aa86a74cdf6900549720bfa94f0029f616c016e48014d09df5074de00a533fb5519cf0051f2bcf584270028a659d4fc85c01429f7eff34f000a0087e63957e004f61cffda0c58027604811f03d8013881f69fe756009b032d2070d5004ce3d8e5c03e802623a15a454fc012eaf482d8be400962309f7c75f004a78599a72f90024f026ff1fde40125258104f9be0091671d004be700481ed6da6c7d0023c59bb922394011be2b9b26554008cce73e2194e0045d6d829f2d38022a3c3a2280e00112e515bf560e00885821bdbb7c00439fe7c66a2000218a642f0fc90010a2ac3810e140084033f1371ce0041799299fd1c8020794429927cc0101b1fbe766fe007fcee9aaac2e003f63682f6314801f702baa2a9ac00f979024c259a007bba4479c410003d5cfaa5c3f6801e6ee41209c8c00f17e2442c72a0077c4778df25f003b65dea4bafc001d7538051e14800e9bfb968ca060073ecaff3836e00397dab507879801c82f36426c7c00e23c233673ce0070321f9e49df0037a3fa3e033e001b97e346d914c00daf1ccd016c6006c93fd5251620035d867679a02801ab3d5f614d7000d3df2ad7d84a006911848cd22500341a912135478019d69ae62998800cd02bb3ff9a80065a9f56d65bd00326a180d2a0400190002b12c0a000c65b051da52200625c949f7e330030c69f10ed8100182fdf115c1c400bfe6987c400e005f28ab441fe5002f2fcb49faad80176602db9be0c00b9a40e3143a8005c0d86dbdec7002da54402d93c0016a241f9f754400b39207b09d6000590a79311f9e002c26b2a846c08015e471663d35000adaf2ee197c800561ed8429d97002ab3c2be821580152c6724a901400a7fa35f44cfc005349fe2e34b700294c21d6b937001479fa3e9e37800a271d737a33800508b491bf17d0027ef7f8499be8013cd02bd74eb8009d14d4efd456004de21b29660a00269d8d54042d80132559a557c840097e1f92d80bc004b4dda554510002555febee222801282d8f0338a40092d815a54e320048cdf06b42be00241889231f958011e55b88b7ff0008df603881302004661caf03be40022e4e3b8c72d80114cbd456a96c00893aa35b8da0004408db0ea3590021bac78841c40010b8dae3ca8a80084a4dcd3a9180041c2958335cf002099ef60b91a0010299203869dc0080339eac4e52003f8e7289f411001f8217ce9dc5000f9ec121c47d8007be5de83c23e003d6bedcb63b1001e72ff125056000f18479479b780077ba98b590c0003b5a864a161e001d6c6516edab800e960585d64b40073b0d0360468003959be507606001c6e0b693e6e000e17dbefc0ca8006fc78e6e2a800037691b5edaf3001b77b52ec9a1800d9dac9764030006bfde318636c0035882619e2f1001a89271d0a36800d275a08ce25c006852e41d7eca0033b66a3912170019a22770c784800cb4c792a16040064c5ad7263080031f37675b7b40018c27de59095000c45d941d5d6400615560f63fee00303edc7a18e60017e9f3ad5a11800bda73dd8ceec005e0126514b86002e9830d0e05100171853683ec0800b727ce2f5ddc005ac82ad408ce002cff0ad4d2a600164d691c625b000b0dda81435800057a9a157179c002b7304a0c7a5001589022df696000aac7395b25bc0054a4c21b8cd80029f3baffe7410014caed576230000a4e2fa7a1f140051b8caabd266002880cd5e2a72001412faa189ca8009f2f6e4bbcfc004ee4fdbd0de8002719ddb91f64001360fb5c3a6100099ab21d2dc74004c28a3110d760025be9090f07e0012b4c216b5208009454abff3d280049830758b96000246e8cd9add200120e22985c630008f2aad732b640046f37c170a0e0023297becd87e00116cf1d981938008a2bd04a30a4004479578480f80021ef097b2f780010d105fc53b60008556c7e0c8d8004213f47323be0020bee37ebd4300103a3645ee5700080aa509d1a34003fc2b232f82c001f98ba2d25fb000fa85b1788910007c252fb8ad64003d84f477002e001e7c3fea353d000f1b4de7c3ec00077c6330b23b8003b5a233ab48a001d69293aab3a000e92e93c1ac8800738c30d5e934003941aaa7fd24001c5f2cb7487b000e0f08a26e038006f760790dff000373afafda5a6001b5e030017a7000d8f88aab1940006b829db8025000354588764d5a001a6566aff4ba000d1446e0b7c480067b0e199f9d4003360cb2fd0da00197514505103000c9d21c61abe80063ffc927a7a000318c3f132c6600188cca4d3347000c29f8cc4414800606e51c49c74002fc763bcd5940017ac48e9736a000bbaac4e91f90005cfb80187d1c002e11bc658ae60016d3523330dd000b4f1d8c99c280059a65fe15114002c6acfcb9826001601a9f8834a000ae72ea48779000566e03c6b844002ad2281c8df400153715bc64a4

private def D6 : Nat := 0x24c7c3866899e812451f2c772b28091344fa00ccd40482087893ffb4023d3cd801cf31011cbd85618db5008d6fb36bd50ec04641033dbbc20022e56e8ac1130811555998e9c6d0089c13c9ea495e0446c840069816021fc8b4fc8472810e195558a4914086287e9ca56e8042a2d3b2ea59b0211908d7c54c8010707e1c22d650082a50e46035e0040e3bcf4bfb940203acc8a2a3cb0100206ac42eab407f3681f5db33603f2f0b22bef8001f61bc2d0059380f9621f4bbf10007bdc71810a11403d848a56750f001e8dbde497f4d80f2cc313783fa0078967634ddac803be407657aea501dbeb83330b9380ec5dd554e4c30075642ad5a67ae03a4d4fe0bad1701cf491f89a88100e616435d03418072452b9d2cc9a038c03213a762b01c2f3271cf34680dff4b5f17b93006f39163909b020373c7d03649c001b6e81388552680d9f86a98ed10c06c3f89c8e4d62035c2006de36a101ab26642bc59180d420a1bb4e4e00695826dc97f8a034508cc8f0369019fac9e24252980ce6c9e9e0e010066828f723921c032e7f34134ebc0194794c43355e00c8dba76002acc063be66f40c7940318805b92ee3001898aff07304800c36d04f52ae000610b52365e9bc0303096c819328017ee04c92046400be2003223fd5805e68f775485a202ee179b8cbcc5017477d0a037bb80b8f3f0781c3e005bd6fe525cc6e02d9a82888fe03016a502c7f760600b3e81e4ef8f40059550fd24270802c5b85e5e9efa0160680704cd3680aefbe0c18155c056e2d65a38a5a02b24592f5a0200156be0c829be780aa2e8ea7c0fb00547ffdad899be029f4d27212660014d50eebe350300a57f8191ec7340522c32eaea52e028ccc868a56a301441f64e53bfe00a0ee15c306b7804fe72489c9038027ac1279aa771013b282b82bce9809c79aa2b64eec04db082578aece0269288b65af1501326a04740399009821a0631222004b87fd74ba4c80258003d9274b00129e3b6dd35058093e55ca4147680496d4852254a4024745d4444a770121940f1dae0d808fc445c4957540476016adee9da0236f6f0033749011979dec42aa6008bbdc530eeee8045601d9090b0c0227113ba3f5ac011193fc82b87d0087d146e59df440436d1349d3fe00217926c2f8e230109e1442278018083fe39691d67c04186af6db965802087840ca92a901026096772ebf0080440dc5a987403facaad15932601f9c0829c012100fb10d952ade1007ca23782edeec03ddebf87b783a01eb6904b3d24200f3f0f7780fa68079182c9f9f68403c1ca8de8eca001dd6fa3f13a8f00ecffe08ece8f0075a5658b02ebc03a66235b1109c01cfd246e8a2b700e63c8915b8de8072495d1e63258038baecb6a087601c28eddc95cb000dfa5ea55c32b006f03909675cd80371ac3db8088801b5a362431aa500d93b0254bc78806bd37f8cb21bc0358568e17eca001a90dd76b2ce500d2fad3c7e66b8068b8abf099968033fa9d0a964ae019ccc49a18b9f00cce4660674090065b29a00f47280327a22bf8c07c0190dcce75b16400c6f6c4fbf16c0062c0d04502bd403103bd8c863ec01853d848b4b0f00c131011a96c2005fe2d785a371802f97321d9ed040179ec937ec1b800bb922f4d88e5805d183ac672a4802e34463b714d0016ee82bc9a33700b61968eb09c2805a60873edfdf402cdac0c7a53f401642e86a6ed8e00b0c5cba69ac48057bb4c533dbf802b8a69b97538e0159bde5f7418b00ab967983135f8055281b8dcbea002a430a1a332b8014f94942500c300a68a98c4adcb8052a68897bc580029046c01ca8ee0145b0e4085b0200a1a153e30bf7805036293234fe0027ce5a9340d30013c1130cb4f0d009cd9d97b36a9004dd6952f4ec70026a0a1f9349b20132b3ddcda2a50098335c4198a7804b87666b12d3c0257b0f625c3880129975688d5730093ad12f3f7e000494838c476eb40245d70fe03db40120ba0e74127e008f46384b6e35004718aa165a0080234795f88be8801181a80e823c1008afe0aee63d10044f85a3081aa0022394e77e7e5c010fb731036b2b0086d3cd628c9b8042e6ead09963c021326b981e63a01078ea98de4790082c6c5feea7b0040e3ff9b346a402032bf67ca4e200ff9f7cdd3305007ed63eddd5fe803eef3e14d2f9001f3a1ce49e08200f7e844b8beab007b0185cf0eee003d084d9aebafc01e4857f7e8b1000f067a23de2ca007747ec49d646803b2ed75cf9da801d5d45731df4400e91c3dc4323c0073a8c75f131280396286559154401c78bb0c60bae00e204c6c1d31b0070236fab83780037a3074378b0801b9a8f5b1117e00db1ff3aff500006cb74149fb5d0035f008a2ca5b001ac299d45dc2600d46c81ef64590069639bc5b1e90034493aa61d4bc019f0b2c7d96f800cde935ad3d5a006627e20c9f208032ae4f2fb5f0c01924b35c1459800c794d9c7c0ea0063037a61eacc80311ef9cabfe2c0185e758b3a3f200c16e3fb34df1005ff5ce506dd5002f9aefa490f780179dd41fb523a00bb743f5f8129

private def D7 : Nat := 0xa67b4f9d3470c052ce27550ea6c4292f904e5e5680147c24d326d5520a304fe173ebd405114e380bbb6ec2853e02970fa3c140ec54a40b3b609f9dc3541d2e384f63257cf5af68277bf0245480fc13a3446d069ddc09c4572cc7ad9304db8d70607276026a7b51d37a5b813399caa9c1378098fbdffa0fd0d04c15e1d9378c0825d723f302696a12d1c8729e7c54095c0de5b4c4e284a7a2fb69e2ed8250a31863e56e4126bc23598a896092944176efa4c048e5aa62eb38902440d2b9f9b8b01207846573c9cf08f75dcdf8afc3047583ba9267e80237afc74a5bfe811a50975e5e47e08c658436efcd1845d1cd5c64393822b8a3a0ef9bbc11444bdcddb9fa089630b318a2160445249596f9d7c21f9bd2e94826410e54612ec2b1f0866e4599a69bf042d999886b597c213e3e1330ac721087f293ab1473083870752a44e384167a7de67f9d420861b4b0944b6102c4bde21a4d4080ad245c1264003ffc5e5ef03b581fd149d9d14f2e0fd24c7526301507de070d4b9b2903e97a71d8b4fec1f1fbecb698a680f79eedfbd7f4407b20c0fd9238903d396c3f351e041e716f349b4f3e0f232da977a0b10786de93ca4a0883be197fbcc83a81dc65033ce73960ece0362ca3a14075c7be1fd7d9a83a90149f77a73c1d1e56f1ba35500e7a6aa1685f770732e145faadc683944cc8bfe61501c7978a211334c0e285e0097f1ff070a0c0e1dab45837ffaa3a1acc0c1bd7aa84287ae00dd7d8218489bc06e1f98bbf4e92036c0983ac006081b38e1e399b0d20d88d3ab8fee2706baa7135d664b0358781385737341a9d1418e05d4c0d3b4b4ca02121069411fcc16f50034544ff7f2e7f81a043689f262f60cef39b96b008a066e37a32618b903326ef5a78bb38196e3eaad3a9c80ca499adbf82d6064915655b95da831ff4a5dc19d8c18db21fe2506ac0c5b65eccc93390624a8a5eac0ae030dd4c1db07c44184ad615ae69a00c1399416592430600eecb370f1582fc0dfd53f987817bd5092e45c3c0bcd2e7e44801305dde53f9f5d8c02ea9f0df848aac1732872768db600b88207e49d55b05bb89719d91f402d986ab8ab0cfc16aa6f958796c80b446a24ba10ce0599d8d3e5194b82c8c38fee6a21c1624ffb0ada1f80b02065d78feb00578d0dd80432d02b8547735b30b015a22d5ddca25a0ac0f01d42c07405586f09ec7e1c02a8381fafcab181521ee9419869a0a812261e29a8d0538b0d93577af82986d49f65dc7414a4395cd6d3ca0a429832678ebe051993d00f23cc0288f2b8fa674a0142903d45a954c0a054c9f56c96804fb1577eeae2c0279c7321086d4013b0442a1ffc9009c93ac2dbe87104dd335f225992826ae97cfcce2dc1339f0a134be4a098e5dc0f722a804bfeb18e85010825c5863fe07d9c12c5ff90923aec0954b0c7a9567904a33a3d8467dc824e12b3d8785901254676372807e091c2f0f1e072d04871e6a54e04f0240173be01bf5c11e51e99a1344008e4d3d9d34fd3046b9541e61aa2823264ce0262e5811781bc7c872bc08ae9a74bfd33e04509c6c0552278224fa3ecf6d9d0110d5597b9b51a08797e3776b08804363195d257ae8217d66582cb37810a4c2c8b2cae608457a844983b5041c5271d053f6020af81c0bbbda0103e5a2f9ef79208128ac8687a1d0402fcb7f594f401fe5e3f14f90340fda12b754432e07e0aa7c00826803ea2e25ba69e501f207ae0c05b880f77e360cd0e1207afd52257a00303d1e47e27121001e5f34b28088f40f17c3435df75007800649e769eb03ba1d89e0c23b01da1ffb70318cc0eb9a98ce825f40751398c75bcec03a2d71735c4d701ce8ca6c1ade440e5d8d8208052807236a8f2ba955038c0efa28b8ef01c33837d52b9840e03667e40839c06f69502aaa4580375c30c7af3ed81b8219c43ef0a00dab2bf422e66a06cab4a320053b035ff12db60a5601ad47c48c7c8780d54d56d734024069fc53856d6a5034a974334839481a2a9a416d7e880d005a8b499c580675c295c804460335b33829bd0281984631385c4b40cadb3062ff070064ca89aa8ed37032142fda90054018e1c65372e0b80c5cd6ae3ce26006247331f8635e030d448aabd19501842b3c4d490600c0dbd6b2b760405fd1e528a204402f9b5dc1778e4817a71b5ab2d4300bc05f3c6fb1ea05d6a5ff10b7ad02e694f4c1cc278170eed37a2c21c0b74b439484c3e05b1064626106f02d3dfdd753cdc0167a19ade581b00b2ab490cd70b8058c3b42526bd102c194a4f42e4b815e8913f8193800ae25889fcb0520568411a1203f402afb15ffb983e0155a449e5685380a9b9883c22b92054513ffd94992029e342944fa76014cf24ac2b34040a566cf4ff081e0522b03217c988028d1b2187a50e81447227ab6bec00a12ce6c8d4266050111fb39c27a027c646f7959fa813c22f4ba4493809d0b59140ec0804e035b1a872e8026c0e3fce4bc2813403c9091b1f409901b21e6e7a004c017b7c9280a025c16c5387db5012c13beb095ba40950f7f541327a04a0b47bfb15be

private def D8 : Nat := 0x21afe9dbf6613d10c70359b64507885b0e9b9825b4442950a18bfe20f2128e68ce17f339083af77a2de1e48397b8cb5b3baa418928ad9142dc20a3515a38f8f31041129e17c6a1881843fee7881d64080232ec12d52201f2a0e3d0dcb0fff2caf71fab647f767e1fc09a8a3f79f90fcdf7df1f9c705d38693c8fbdfd831f89ed87d6e720501aa443e76a998d97b631f1b23e5df57418f7d84e5cf4990c7b6c19ee6fdd1c3d7633e76897fa1e9b4431afb42d0f3dc299a0e2db4796f73d826871e3c7896ef241a8d1e1cd0b55189408efeb6565535af477787d6babd99e3b7dd17a9ae58c1d9fc8d0f847198ec05fc97f086607587340176f2c63a85e22c053f5a1d242bd0c48f5d0e82be96b3fd678739b94a2780ce43990c77e0929721ca9f8ed267f1c8e45d257bdc755071b59c09a293d4389e7fc47fa3661c312f4b406b978e099a9ccb949b06fd546a578e79a37af092d3abd631bb9cdfd4a033c0dce16eca3ab5dc6dfa90999993b436c261c0cc5e1c1b43d402f3c4da8d9346c4d52ec706c2575c04dc39e35d887634da0601acf4049cabf438d592999ea06cf06a55f1ac18bd9c34f177d526ad0b1a5c11ad9c8bad0d1fbed798e3ba4688bffa9482da8340d30b3d6f65119ea46f8db756e0ce705e0f7569a866c79abf850b30332baf7abdb9db1979dee502c1da0caefe10abf83806508bdb364e516324cf183e2af7f190ad81afb0b2a8c77a6b92097e84634f6307fb603c3170f408becada189d31337ea1ad0c40ff24b46bef4619b85006bb5be3097b42304f6741830e8b77de6900c0b0695ee3d2205fed1da179fec82fc12ecd6aaf8817c5fd208393f20bd5bc47ae87a085e4426b31c1d022eed60e47069ff175c6cd918e6020ba11f6d618a9945ca099c20a0f382e1c472729a49616f4363d2999400b6d2f3331412105b0270214d82fe2d4dde380495ae168d579a67b2278b39eabe373e4f05969a2ebd074e82c82229d9159a21627cf30af02c78b07512cae66e4857d62b05eab1d42bb910c3488c1515c39b3268630a0ad561962482e945648011eee0cd62af2a4fa5136121560b9c4ec90ab8aa41b0baba1c4854bf1db2b11e442a2edb7a45fb5414ff2900e6ac1b0a737c980b4b774533b790b186132296db061f9719b149ee6f2b647c40a43853ff179bec51bd0b419d85f628af1fb8398d56143ff19ad0ff7b8a14340223540705043cc40d4d10827f3256c920f8613e246ee238e0b89e587d7ada92e84ecfb3c5f05ebc2739bd580de12b1385e4d672571a09b77fb415224704d60b9624125462682e33df7491c132ac932b95be9898a1a8586299644bf6d47cb58f7425ce92cc96e9a312d0f1d78b91b5095d573504814104a91fc53558bc6251cc79df173be12785c8f7190a0093134a69a85278493227fcbbec36246d7d3883fe6d1221071b4792880905b1b988139e447d74e698cf46e23c0af0ffef0f811caef329ab93988dacd487118cf446816665e9f50023165885ff6f97117612840593cc08b086298bb8ad84530669ae1d32a226e74eac73a7d11226eb58bdb380886db2ece138ac43e4458fde5e0421c8ff7df2efab10d00164f55e72085dcb261ba1804429cf9ac0e52b82125f36f2ea0aa107ec828281697883554d97220f70415a7937cbf29020854bdee8ad8e102ec08d815c08080d770f1614c68401cba5e000ec41fe703df02d7770fdfe81c2e357f07e63089bece7983ee3b32d816ecc1f4b1673817cf50f923c5482ba8407bf8008c2017203daf599a7077361eb17e9338f38e0f45bab05082d2079964483edbc003c7fa37f8ef7e81e1a372878f1e80efa60a33c1c930773dc0148a1a0c3b54869f9409d21d853b11b5febb0eb02b9b11838e074ee5ea10c8c4c3a2df8a67be51a1cf2852230d93c0e6719001793ad072a80b610908f8390bef2ad399b61c6210229bd0150e1f263562717b0706ab163214b0037ee5faf0095b41bd3d6d1bdfc9f0dd8509924e38206e363b8f8d787436d53fa283e5021b47d3e51458860d9295850097ad06c0a94aa9c1ff035c0846339181e1abe020970a4850d4df24e555015069e7a75729683034b0233e90bf721a365be396175e0d0a64468ef2dd867cd5e190d4fe833a41172c66ab819b0dc10d3ccc00cc7e8bb727903065bba35780dd4c329c4430121c44192d7d279cec3f0c867cf769b847063b2615f7a1ee83198b099d5216018ac39b81e81040c461e41ce048f861b18265fee15c30994bc7c241a4182d0c4cd2fb510c06c9df31a56405fb8f08a6dff682f9e0ac701384e17afef6b1355750bc87d11a81c5b85dc895d8bf33a02ea6e29b4d6b801734dd93a5d6460b8b35190d399a05be05c4bb954e82db3c8400fd63816bbd1434a6b9e0b4eef334afba985a002dcf1ee9042cc4b0a9741abe1644c4f34497e80b13a89c9e384585827f441d0f9c82bd990c578b43c15cfb319e2ee220ad95e8fda0bd7856579977e81bf82af25d7cfa3f22155c962b0418470aa00e46aa0da98548f073cc397f82a0f0bb4b9d09414eb689899646c

private def D9 : Nat := 0x4e0285b5bbb4d8a6e70d5fb9c3b053666e4034ed9029acac12d6e1ad64d31119ddb88e1267e66197120d31332241c93d6bce9928bcf113df524c603661dbfff9a6160c25392fab12fe01139728a509787f5131a1ca94b8ffb17d885a2a5ae030a7b3c6ad2ca06e720352a695e87793e7e3374ac066b8ae837ba5464e41f8c4a1d2963751b80f48a944a523900099749f1801fb8620024def135a971a8d26294067ec54a692ad928c7ce60849234e0a8c58efa477ef409afaa1522f1eb11b8ea48911245dc93a3c54855d718bf0d1724114baed2ecccd1fbd8f5adecd068f78793b1f2ef2478921cba9f898a3ab09bd3258c1d1c8c470bfbe5fe8de0397d32b08c46bd3486359a53a3452c995b62b99195e2b738436088c49933ab392ea45f2158ca76892a2dfb76198b3f711633556501206a8ab492cdfb06354527cb0473828ba27aad24c6cb059130bdd385fa75e892144537efb5a445e5af4121bda221610e23f2849d0fe7dac94d85f8878fb3a9828aeb4395cb42d89c9021b1e589c5542a50cc76576a510d885ffec6fcdbc7c42ce21b8d66ff9a14e2dfb75bbcd909aa9421e7c5608471fa076ca201420763feb57bcda0eaed07b66137106917d2ec76d1c82e5e79275b9e54141979d9e38f22088256f295b4fd037c3682bdb94e815bbff3d78988407cc1ff1f669ea025d9e2a1222bd006ad584b238ca7fd38dcf2d610c3fb8e86d1950321fc40d0316a3a8cfd5d6f1cae88927e4d5b889b385d3ef61011ac9d8f9f62c161a11c48cfa5417b3a09dc27cc93344b094ab3e343df72ca58c9f01f97f6faff6cf74ee3332b05fa7b471ee85264953d73770815396f9ea1b7cdc4be318f44de50582f9a879c72818abc0953cb3c00f03e02f1e41feadf2ece10f15130155c19f47849583b257c5c3bf51db6b477b11de2d0715be4ef0ee58d6cde1b2b676cdb87564751d3b37948a0131f29d842f5970bb878eb64eb1abd573e755451ad4e87f93a7b28f3e5e3999d261d97b402b78e8757e682aaf4473dd2c89161b1d39bfdf3f86991c9cc89d4dbd7bf74e58aa1a31848107268516f4c234a3905bb983967551c6bb08d3f66face2a46539553c5e70f5c886f88f0c384cc209936bf91c0f59580d66ffcdfc2d919cb84686f8599b7b900013794f67f78f2229bb399a024f8a5cdce60cb4c6be0c6e17cca9e5ba2a36de5cc630aecc9b587347b7722f4da0e0efc473c086cac68c6bcb0733628f88a7a08cb9afde8213587f28d73aee646129ca6b43753892953f3574cd59a65f899aa3f9ef5c4e8f0d46cb8e3a7909869dcf8eb09d50534c1dea1b543919a4aaa6543b4614d1a37bf3a309626878fa8b4f60ab34102fb173939819f1fb266e6b8e0cedf449153e5ca671780885d2cb5335fc3b89d708d1999edc6db3dd88cc201f3dbf99e665b891134249e632b09dc802faf4194283cb17c3604c96617fe892f42645c321f707b8b3202c0d1afcb8698ebbea8547542cc6b13a5e9488c6630269630f2f1e31562fa91518f698959fc47a15018c401916eb43e8661ab3c5753b89a30aaed03367c70184028764061770c15727c661d7606056b038deb6813000fb76d9463f17eb5a0546120a0beb207848025da5f04ca081e800c2f585d7cb653e4979735aa2a10ba0bc123a50278cf05db58e89b67fe22eb1156fae58a49743bc8ea5eb8b4b977c9597bf0be5c690246eb5d352e0b258d00898616f0efcda975c38b6e2bd5a8c168a5b1f298e13d4eb2d668ff4839d86169ed0737791588b4531e983a36fe59d808730e24392cc356a8e112ab964d5f7dc418e14b1c8f4e32d851e5893a2cfb9e5d52c217b8fd2a88495fc9ddbd2e24bcaf444798cc6bae5751fc447642a12b81007262007e95ac8c6e97d2894acc51da43f42cc56131838a456962ae1e6fd2a5469155d2c08d7fa5f0aa4b7d7f7b3eda54d6f9db2daa6e2a4430c09c3373150e7d6f4bb4728a7d76d3455597e539da4230ea28229a7df314335c194c08158c1bcaf4a568f25d9cf58e526719cfe4c319290cf3a80d96c99473386e43390cca30012283dfe1251335d6a80aa5a28736f6295a6811426a34b38abc1ca09cd1546a40be500271457b9ff627db53836d016b13dac27d8fc6e589e3f3436c9c3e04ed4577dd09a8d2744a112697f83138f9685e2198449be73eb9b1d7d24da911fb789adc26af58fcf3ca0893451fd79c8e1dc9994f45e62a3de4c80a2720a3c97261b7c1657882612fb5ed927b29589748583e4aee8c4b5b0a615c5cfd25890b1815126f12b253e410c18bc95016d0c51e14c4a384b162bb71d24f806a2349d3a9269ff45336527c92c0351626879e491865aac355da24686f3b9ac9df1222613ce42b5249084b24594c9e247fb5b07a7bbd023da45525e8ee291db79ff1ba36e88e4ee621dfa42846e12be444a143234d893c20673c119549b3a21da088c1ed1d120599245c9d8c79d287222c23b3662b8cf114fd0763c03b5089f47619aa650844b56208fe68b122385b66e3625d910b0e56d6c3d0087cfd36373e85e43a3c7d0b430e5

private def D10 : Nat := 0x81362cb096cc6540854872cc12c0e037b628c190a4b0166081f9ca18280871352ecb8b5402d8349b67298600bb77e1a4267b0005335213d14e7fd639cc869ab33fd4df45122a3b1fdf4a024d8b5b2fea0ece239ccb97f23a9e946afd03f7b614c9778475fb2702a178304efd39487cd2520a7e6f6d82f1f7a83f210e4ed33c2a5f852c6d90307a6fbce59e90d90847db98e804a22a93ec5eb40b3e9291f578147f20233cfa603506bbdd197d0216d427694c3e69fd1d1671541f2971376043a4ef8eeedcc8163c67c49107c9268d8be0d48e45336da1efafebcad97d26f77a98460a0f367b8e8581de227cbdafd39bcb121ddecc2c5b2280136f60348923de0107ad27ff5c2395f3d51a24d747ad5de9cfc9843f61f2f48912e175ecde7a1509f2758c11bcf2ba0768e268de6d71fb9a207c2f30c0b73b2431479562d99c9459e3c931fdb724d961e3d8f0e7728564f18c4696d0e1457895f51444821c3c32d8de993b5f5e0d565bbe37b0af009d8a4c6021377d46a9040a2963bd1ea28b2e709dddcca6faaa6db8ee84d601d5eeef77119841066ba23b7058d3eff2e29dabedd7975ffececfd531ad09114764d885dec09e1bb0e29fc6b89569d7ac321c67f7d2eb7364634ef6a875884521741745baab62bfbb01c01d494cdd2937da8e9e71e53f3014474c1d8c86dbb99ba48083c7e16261d178d9927ffc10e8589568a9727d73fa4d9116029f39e41f91efb6ff9ce587e56b10a4ee6c7de1eee8a567331adba3a8184397faddf7789de1cb33e51a33c762e5350cf4156ad5726803825d6548b91ab8443c1fb39c80b36d5320b2ae3a03663927328719d5926db0328b8b543deb5ef3b5c4de9c798bd15ee2096ee548c41670d1b8e31103d3b84f55cc431fd6dc1ae3eef774094e070caebdb1e9370052cef8741c1b7e8f328bc30fcdbe7a471227ade0ded65ee3004c946f37bf811a7296b782210e098a265bb42ddac7bfbd4dd3a3f2ddb434d6e697ac828b316371ae493b9fee79b8082b75b4b21edb9c8025572d3c6d9a68efc00cb1b6b342ce9a52b25b4ca590e3228fcd9fd36168789676cca941ccf0b4c364b40d04dc77cdb1898efc3b2216d85c75410c8c5a6bfa066d57795fb5e2e3a6e7c2511ae45f5a8cc2662d6ba51d57bee736b28c9f7a35822b57a305c86908c5aaffb55c6ffeb0d516dff3ce520f6a56e8c97c28e435112bf6ef5853da7b6f63c219aa8d37233a9d16b4a69846ce7649c4bb4a7db772b3e865a46be04637b7f0d1cc60f19f11d768b1604bd4bba7b43e43d925cc319a11e9b4f5a9930d0257bb019649967ddcce6789ff8b3d46a134c9d50d9dcf4eff841a7cce7d97b36c25796709bc9b71c9d6336a531630625219a7e22cf0a6ec2ccd4c8b19372f9663539429b2cd2330003cc273da1d972b3e03b5cf72cb2b2246e803f665604ca6d0005f32958118f08631993d6c7ade1659ac980b7f4b108cd648b00853567c9b22acfd959f7ab59080e6a5a7b17ec7d59d1fbbd43763b55e8c870231b1bff4e2e658ba98d29c1881ab348c629e50ef96cd962df705c6672f1b154f503759f8bd89d17eb4881554c47da2ea22278b62093f84adf24430e9d500ee9c5c586784449c99656c2d0e9b85f69146132d584c5f56bb07e9998ea31a5d831e3823a1ef22c123cc5efbad1b605c3bcafdfd0a3013478060212e57fc37fd8266dc2bf765da018eeaa5f857bb3e897c4afa7e3635574f297c6840b5357cf0bdc8b0196d8daf5eae9e89baa6af2f3c71e48c8a9d5790c9fbdfa4cf4bc1ad64307cb8e5dd7ad83adf072aed0f79d36c7e8575b0c1a87dd040ba6ce26e17f7bd5d00b1c5670f7bae65791ca7fe0317254cadb453c04b8bee6c3c164215c29b45e5ec6ec2df9fae80b81c6d6ef8df6afe3a52b710f543f237c55b52be494ec972ad8e817a1afe32d6b9d231838f92eb5631fc44235425a7bd86ba1fc8bad231142d7066496841b94d303f78b3b577eed888f559a50b94e84218acb7aea7416bead64e6c51b9fae14b2080f4158b1fb58ce607e4dd1a02c4c5e01195e0c5618c693aa85168b05af70bd697aa57f7dfca1629e8abe1239e995645d5e32c804c3a4deaeae406fd1dc0b572192031aa30dab7603c236d5fd95ada0375c52790ad01fc5f387aa4564b7f9c4ca8902b0b02a263f916957823d28ea9ef4ab563b9b70c1aa5575b0f03ba245aaa0246952e0c51542b9656fb21f4a9ab0eb46ab28454a02e409e926daa356d34baf9b4d50d62fd4750454a8008607b8d54453caffb5e16eada9cae115a0204a14d822a0fcab818a656b1bfb089a652f62d5eb638f8296084101ba57214a2fa50faeb7f8a4ada1d291decb5221bf2fa9dcf128f65a1b273633d46dec0716e8be0a3056601b6f9e0514dbd02bcd5aa288c672069a7df1438f9b675cf5b0a15e0dd8cb1289507a2e96ff9f0d2822aefc05aa729404254b74b528e9fb7a8ad090ae84fa71b9032f5b1a7b9357c6a627f13cf70ab9123a529e12459c81a7ba4ed48b766be73b274ffe6225eb8b939addb552964ae9c6df38d696c11

private def D11 : Nat := 0x9914b03081f0bf4c8a24cc1da6aa2644ebed149120f3225c50ac3150f9911e20c3763704c885724ead0e4a643d1cfdc693ad321b59dce8ade5990bdf587a2a67cc84ef3fa98bc36641ea9940a64e5320a86177f536b9902a875f4becb4c7fed531fe2e9a63f3667dc87d4531f34ac921347298f63df8d36ee24c7951afd31cd1263bb56729fd44731d5a96755e7fd98e6a0a8b4db034c711cbfff4ce5e63767cf7d1901131b1a3ce6b53e198d3d1809510b14c674f078c3516e6324de5fe2b2bb31873c4143d44198bdd1aeb346ffcc5be923ff7877e62c67fca2854013156756919ab3198a4a294724012cc4eebcc6c20fea625b67223e782b311f525537c15a988845c633545b4c4057d15f7ac0e61e39b1f69987b30e1d67aa7c21e9868bd0b2c2cfdcc302e1ccb4783e615f2343e2f41f309e05b3d59f1e98460a5d37338c4c1e6fb1ed4dcd260ce07dc0fc4093053e4402888c898202fe89ebe104c0b1dad344705e603051fda36f13300376c3916ade97f7300be2ff15cbf639442230a825f860b86acdec32facc2460efdb097cb0d577ac23bcbdfc3c52c04cb25ecf3f1c8f18372f4fcc33277dfd979bca8d8efe7fcbc7be9796dec665e0bf82ae53f952eec9a59581f3297696aa1b14844cbae2b3b5290fda5d3c42e2522f932e8332e97a4d139733f0b88d2dce4b930b48d1b14fa5c602c373bd13f2e139c761ed35196fb60279489a64b766070df21f5a5b77c1e07263852d9dddf2df031b96bfbc74a6d7194b582c7c711d0365a831255c3e47b2d21feb3a3f01996810955b395b04b38714c79c910259822cce7bd1852ca0066be3dfa2963f4ab057c944cb1730d9b55dede5875213fcf76112c17fd2dd6067595fa849976a4f6caf46d3475e0a92575c005b37038b2b89eb699cb29795b2bb54cd7002cad028846c7e6665636db8cb3afc72af5d9ec6600469567f35482b420caaa6508708e05a5505c4f90319db2a5bd1df833a61951a3138b0c5bdca8325164440c9653c8cf7bc0380929bbdcc77707cf94c979ceebb7074a5a6b1a570a95252800ea57213d129160482fa88e49475d211c2c764ca30399785caa1a512b96b9889bef286a5349f988db941f3f283d61a14a049326d8bddbe4fcb7cac47d66927b8d3ac85e8cc93c5c66553bb9349d77a773f446ce4e5fd620a1bf5327019091c26ac393696d47632ac149a8f24d49843864ce8b965ff232726449536c504b5930a39779e42034978fd82dff266a4b663d75f7c6192581ed2d70e43e92a830c978ccc2c9479f06f8ce5b649d879f1fa2be124b9a45b484d3a9243593a0fbcf84914d9dd4b98bea483f8720e355a123ebc6f8367e5b91dbb8ef8d21a548e0b11e02917fe469b7dec86cdfd2318618d51c7e591715638883bfa48ab27f56a4805a44ec77df275cff223f80f39601d49104378b61c9eec87441a39f48f3243328f20e0c00f21613252978f91909463859c9d7ac83c017c39f532e416dde7502c39d207d831f2f207c9021e0eb32982dc8026ae5f88e2ee3f9e81375e1e491f94811a1e5d498facb6a5e6234c47c7815a67835923dc49359836f431ea63a4eadb33f8f34ebc4903d0cc78b4865880d60e3be0315ff4c2e11db2bd11436f388eba877a6b33fd474dc3a57523a5639f1785f4a02971cba17fdf45afc8e3d911e5a2a00470ef6ca06d8ab237f885f948b6d31bbc59f70e10808dbe102a2d78bbc6cee594742a89635f57859ef82b71ab992239b373e8d3c0c39e411a1c68d93d6f35475633e86e3475c34119b1cfede1e08b8cb78d0ae9f42cc64b057458aebd631d186c03fbcd918a52301dc38908c309a7b53d528c6073e5fb42aaee2fb0e1b5c7c35117939b4babc2268ba73c89181243c5c2429bed780a62d869f4b7cc9df167d48f607546b8b1b7b51450d61c57c163b5ee1d2a2b52e03296c98f15623c68a411818a8d5f0f350b7e4534bd5f6ef05b22915c593e16ddb14428646998e6789fcf01bbfb31f44ec3c3828deaca26cf710c7d780b131e376cc16459896a36ec6946aa44a29703d3f1602248004aa994adf11f560f012649c88d53c128fb70d4457d20e89bd3e22227a2ea2110f110c8141bf7a805883e083a95ab77440bf1b1cb6bfbe1fc66eb166f0f90f966270a3b3d987a4a42b0b9affc3befa54160d9161d5c8b4dc3c3bb0e605da15fee19870918c3d7153fc370f0687604abe1aea1c7030c02d0d261792d89b72866b6efd5857144321d86e199cdc2186f4629da929d0be7a25965a16585cbafe78e48cf42d1b6efe2d929a15ec2ce8ae547f0aa5103750476f8529e4a9390343c2809083f889c0a1360f573e0da7b095e739b1632128486167efaf924c22e69cb56b77b610cdc4e870ceeb0813df1da9d2dd83e04eba78e24841db47715e740ee0e32c0b5a40f0706c56580b0889c833896c1788661c1872e2b651da8e0b900e9980c131057319acbeaadf828ef80cfe84d7413222b84324cbe08e5d49d429add041d0eaf91bc2981e37c286b374740dc29dfe2633b206343911cccc9302c357ba48fdea

private def D12 : Nat := 0x81b853bfc4c67640f1be14359ba3a083a1d5f2378530472ea4ea14d6e82644570864997c1477c067f426ba0ae633597d55bf05c8074cc06098830e5c56ca3b51c19c4b60bc4330e0d8acb016111390719605ad2078383b68ee2bce81dc1f0275d3c712421027be3b53a5bb0866e274386775845cd396ad6ef6c2430b3f7d7c92612bce7362c642509b07ab9f06d3d85012107f113814294f2549c81a1e154a206ea08edf0af61674572a3f85a36ddfc5b25342e5d7f3c72467a17cf44b2cb42cb0c37a314ed494e8643b0dc3339b84335b77eac2b8a21a4c2f25b136e50d750e3818601686e1e0d0ec0957c3848c61eb8a9fe1cc0bb42bfdc330eae45a6e1e1dd877df4a82c1b22c3d2521585cd7fe1f2cc4e14767b30fe33758b3787c8817e36396d7f7c41f041d4ad5bba21902837ef500b1113d17510887888afa41d137a7c446a9e0947db86a23eac1e024c939124002554ca56f89452e07a7e2c044b51b7634a3552263c6ed982c8b31367b8863ebc0589d8787051bd5944fe780ddfd98fa28850c8d331ccf148ae2c9f0b6ed8a697abedde0b64546af879a85bf22ac478d148230315a970194b64c78af82c76bdc3a5458dbda8a286b0e2cfa91ec0ea8d716c34fa5be64ef8b848537daf014c5d39e448c0921e2f27369757844d17d870dae3e1a88c0e7cbf68555dc6184d3da9ea946314a4603b8712118e8c3601fde6c8c960ae8b15d7ac65bc68574fa16633639fdbc3c11719f4371a3ae1a08d1b27ade6a8eac69e061cf208d0e35732447366e7d1afabc2cf7c15b8d9dcb28e85512c6df081516bc5de3778b3ee1c21011bfc42fca45b698e1ded940db156471ec88f2d1500239742ffbe8b5f91cf8bc2fa5014b8e9b874aea474ac75d43bd3599fea3b657a2286de711df018affa61708f1690cb101ac1c79a75e2481e8663d4c749d5b667f1ee249acc1b7a18f8f02b4cf06b247d65b52f311a623f2902343cba931fcf409baf0f249004d5cbf11c5dc810f075994c16e40fb063e5e40f920b6ef3a8161ce907802f873ea65c84a31c2ce4ebd642c264a52f1f232199479070600790e883473e91e648821bc5b0e4f76447f01e72c03a922763bef93ae7f91564fead4900b48b8ab1c441dfd24630c31aa38fcb234dbef64366fe91c1623c0522ffc8eddc77c690d2a47d78df06cfcb7241fc39071aad09229b3ba97317d4921ac9d07de7c2497348b6909a7524ec3cf8fd15f0928f3e0df19cb6c9541864bc666164b03da5ae1c87d25b31ebafbe30c92f1fb05bfe4cd49851cbbcf2101a4c892a6d8a096b26745cb2ff91939351e49a930870c9b4b6a3b19560a4e03212384d587272feb1050dfa993aef4ee7e88d9c9e2e332a9ddc9a4f71a7590bd19927e5be5623eb349409264db17bb7ca0f9f941eb0d0a50d4a693f311b72895cb5cc44df79460732f0b95434a3ae908e163b26522c0905f511c929400752b909e894b4d634ae152a4a64bce775db83a5377b98eee0f9f29e467bde01c0495064a2c888192ca8d189c5862dee54b7a3bf0674c32a82e27c818ced9554ca10e11c0b4ab3f9aa415a10655ebb3d8cc008d2b1b6dc659d7e395a05108d8fccccad95daa66b80165713d6d339652f2bae002d9b81c595e8da68ebc1524afd424cbb527b6582ffa5bac0ceb2c3a909fe7bb08962e61b36abbdbcb1fa5582be4a2659400cd7c7bf452cc116673de8c29670e298f392204b4084aad9cad825a43fd6747e0332d41892ae1f23d96b058f8e23a06cb5fde3a536b8ca5b3bbbe5be06372dbbe0f03931c296ecc0e1be43eb4b7db013ca44d325c2738ec3da6a32e30161b9de89f97261691a3629f4b99f85c4696e725d0665d2f49a272e9e21712917c9975c5676a521fb4bb4b550d8a42265dd934b2b03e652f05fc15729fca978f7d2f2dbd8ccbcde546c77f3fe5e9f98664efbfb2f679f8e478c1b97bf878a5809964be586abbd611de5f59848c1dfb612fc305c3566f6197ec72884461504bfb9805f17f8ae6006ed8722d5bd301828fed1b78998163b5a688e0bcc1017f44f5f08260a7c880511191306703ee07e204983cdf63da9b9a4c23052e9b99c62613c0b67ab3e3d30af91a1f17a0f98605c39968f07cc345e8596167ee61c3acf54f843d30f1cd8fb4cc3d9880afa2bef581cc4422e319aa2da623ea4aa6f82b5312db3911f3c15989dd798d841fd4c52514a392009662acead233566331633fe5142a0098b7d247fef0efcc5ee8d759a37fe630e788287a88331926f2ff1595d98ce9e0f186a2dcc69e8c04a8858a6363479cd6a7c331bb3e7be8c80898e2397ffe99cbcc7350545a6d81a63ab52ceabcffb31ddab394fea2398f2a35fa639a24c7b1efc69b771263e695924268e531f9b33ee43ea298ffdaa63fc5d34c81543afa5f65a64150c2efea6d7320f54ca0532729909de7f531786cc85efac3d1533e6436b3b9d15bcb321e8e7ee349d69910ae49d5a1c94c88f1061bb1b82644b8a15862a1f32275f68a48907991449983b4d544c8a581840f85fa64538df2fc2d8b3229c6f97e16c5

private def D13 : Nat := 0x4e9ffcc44bd717276a45bb35f39d93c248b39034f749e7b855c891d294f726af8d4c4fe27d38dc8197ad8d3f6f515a1215d0a0212a5ba5a94750455df80b54e5283d174b7fcf86942bc1bb1962512a1c7cdb3ae7ad85118ce40d34fbe28a6de815e6ad51460acc036df3c0a36f6038b745f051ecb4364e6c67a910df97d4ee789495b43a523bd96a517d287d75bfc52c10820374ae4297b16af5b1c7c14cad637f61134ca6c11507e55c0c5395c22b40409429e57fdaf0b756d50010c0f71aa88a86b17ea3a822a546ada6975f369aa5017204f4936d53561d68d56508aa15cb2b7d90fa554048d2a5c18a2abad8781dd122d56ac7736e18354abc11e94754f7a56160544c7f22d2b25bfce26544815a03f8be70f548ad6d01bae293c856ec07846dabfb2b90c9018d5186d5d5c80dfa3b816af19640261d26f57c2473d32ac8babfbefe50b14f4560b5ee17ad2f54b0c6349d5428b45898bc0232bc18ac67303f26e8d0164101e82b163f6b273628dcfd70a596f5d4e82d7d5acd285ca74210c5676aefddb111eab420dca6981fbc5a462285ae0cc92d3dec35d0fe45d6ac63f88846a84b5ce918c1c7c975b1d02f435fc65ada95f24a764b956e21ea87e46f8ab77c6fb57f1d295bf3f5d017038dae14da2f2f63761717dcd8782c842b92a656da29e025ccaf2394ffc062e8058e2b387bdd74d9c4dc2fef7abad860d43ee8205da1ef3a6d8fd0aeebd6c1d6f83957835ac860f971cbc864fdefd267a5e78e3c919153aaf574f44dd535797b916032db1b5ebe34205a9abe785f4fc6c6aae9e52fc2bdd9f44be257eecbb4031dd54bfe1bfec1336e160268f00c0425cb02e1de57efe851824798bdf75a36c18f1c11d0f79160fd3331d4634bb0996ac262fab5d85a1d370bed228c33c2224e4cb2b61d3aa01dd38b8b1049fc256f922188fb45d4444f16c4e8bf5a440aaa62a9ea06eb3f17b16fb82e333978d8c53ca1df2d9b2c694e0c40d59a4637fe9c5ccb17531daaf46438118d8fab3a3f77a86ec8407352d3d8bf64559fb2b3ef56b24580429ab3e4d93016fe962119ac9eb63d6f0b2cd652b0231e10c6332b0265368002f99656448dd007eccb959f01dae7b9660007984e7b43b31a9ca14d9669199a9916326e5f2cd3f116785376166d4a62c60c4a43384de4db8e4eb19cfb2f66d84af2cee7a77fc20d3e67a8d426993aa1b3eee6733c4ffc5a04af76032c932d08f4da7ad4c98687c87b24b98633458b025ea5dd3da398c1e33e23aed235f0231bdbf8694fb6ee567d0cb4c23673b24e25da6e46753a2d694d3db7b1e10cd546a2257eddeb0a7b52b7464be14721aa2dbfe79ca41ed57fdaae37ff586af460b90d2118b59464fbd1ac115ad74a3aaf7dce6d722fad46613316bc5c74dcf84a235fd0336abbcafdb0b8ea821918b4d8c4c77e1d910b6c9681a09b8ef9b6654a0e6785a61b3fa6c2d0f12ceda652c8719147e6d66859d34a564b6cd3477e00658db739004aae5a78dc0415bada590f6e35c92773fdcf3734bd6414598b1ba747e5bb6869adda16ed63dfdea6f04421c13144cb79bdfc08d394b5bdacbdc6009928df3d238913d6f06fd1e6517861f9b8029677c3a0e0dc0e195d7b63d26e0d71f77bba04a709eab98863fadb868dc718881e9dc412ddca91882ce26f4e3cc5e8af716a87bd6bde76b8ceac936d81945c7406cc724e650e4059b6a99059572357088783f67393401c12eb2a45ca6a19e82ad5aae599f28d19e3b172ff5bbeef13bc3998d6dd1d40c21cd8fbc3ddd14ace72c3f2b58852773c83f23df6dff39fd26c88b014f9d0b12ad152e4fae8bc6cc93ffe0874901078fc2c4c3a60ec6436ddccdd3ce3ca7e60288ea4a66e949bed47556c57f7603803ac42290ba0ba2dd6e6c8c69ded50ebd6190e33fbe9761c53f8d712ad3b26c42ef604f0dd9faa635a12228ed5f6ebcbafff676e0b1a7dfe5c53b88cc208335d11dd09ac03abdddeeee6537d5536dc77a3d45165ce13bbea354820514b1e013b1498c0426f06ab2ddf1bd857865b1bd3276bebc4afa8a22410e1e3188d2da1c28af1ec7873b942b279263fb6e49b2c3cab16cce4a2cf1e61816e7648628f36b8fdcd103e179e5740ed1c4d1bd0a84f93ac608de91225c2ebd9bcf4e7e4c21fb0f97aa3449ae8f5abbd693ffae11caf9ec0691247bc020f66162d914009b7b5fa73796243bbdc742c0ef113e5eef5308c141e6cf7d7f5e56cbe937c1a91c8a66db43e24883e49346c5f1dddb9902c78cf94b89bb021d277cd3fa3a2ce2a83e810b6a13b4a61f4c06a0d77ba32fabc0a3f90119e7d8bd68167d2523edcc7402511549f79cb3d21b2108fc29636c8183d37e421c9da67854bf37b6c178fbd41fa7290f9a4a414fd938150bc18277ef6c2992ef08ebf91d4f4a357e81fd41d9c4739972fefa50126c5ad97fa9be8a2454763feb1ce6434d59a000a66a427a29d005dbbf0d2133d805b06936ce530c04389a9765c5aa02cc103f39430501bdb1460c8525810a90e5982581c09b16584b6632a0586af7491fbd5031a1c88e66649

private def D14 : Nat := 0x22161cadad87a0111c2db371b12ec896ac411fcd16244fa3b0cd53284229fa0ec78076a11611d9b315c6788b93b18f3a50e4460f68e8902cc9232a9367443b4111a6c49e10339e08dc257c889428647277310efd21423b6f3fe3746dd11ed22a92f477148ff6b60f4f77a048425922ca64f12444c279c856a49234379dcd64ef89230cb5586abb449601a8b1343cf24d3fe8a66ca4f927c03511a4e9d49470962c576e3a4a80b68628f0a62564a7c821831792c4858c0a8937896b614c2b8b9fa4ba42c1f25774625f6bdb24f652b130dbe0b2bc4130990144e414792e4cca7a2f3151ef268a3faf391c3b9357ac7e79e50449b5223f6f135b84df39f5cd8ebe9271f2d0bc4330893a2508934bfc189da8aefba1351a4f1f9a1b64e1f027b584fb1f8dcb13eda9c1b680b58a004e28af73fec504e68aa35205f284d46967157839439b7b14ad3408a266bad50154b4518009141eff0928e670dc867219948679d406cb64ca4ce339fc9863252b4792ece7ac7298102b183795e94d3ef98a19ae0ca73b48461d450453ebb69a2aacbf2a1cfade9768e5152218604e19b98a9adf3b65b54dc5525bebfbd9f6d2aba5811aff4be1570f37e952a348ac26307148ad2c56628ed21fa1662b5918dd2fa51295c0803931003f4aea3f888ec854257a223cc6635d72bf93bb7a5c4979610bdc7e954424b127459f73cbaa58e47a7196c28f2c9abefb8831c29661ab54708955cb3b010e61c48725a298f4c1d1b7f2d3da0e6ef22b116b347fa41cec30b63e531c27a9d65b715ead460b452de1df9b52eb87170592c68044c30b8d2048dd6ba6a5cbbe4acbdf85f2e87791d4bd71697588ab7d72c524bb6b1d136cffc45e091d2813c6782f2e6b5454217417ac2ebe5b29f24be0994103d00185f5903c24012ed2fd6b40a8c241418007dbb6ca31f8c0ad6071bd6d0260ab93e330ebb0308050ec80c2ee185576819b3e380c35678aea771346200c8b75a1f43312b3f88f42a0318ab17d48a8c7b4c604d2c61e5e3c63589d2f4a446331d77d50a8ea8599016068d7e5c34c8b8643ee0f71664b30bff4497a1328507962f86c099584ee4017d7a0cb7122268493cc66100f9edfccf33333db8db67bb119afe1dc4eb8468ce2f0110ba596a676fa248a9f2e533e3f64cdcd71c1a0817d8b9c9cc0d0f1f5169ec15668d1bdf9d184b1349554ca8768c29a60ef50daa1c8cd3b9f1d613aa0a6a365c71d3c84c3547f3deb89d1e1aba66acd32fc4cd686ea71252a7e6b9d77323094e535fbd0426b0fe51b147c453d0465cd958d18d7960e66d07077e239e0436b0e68f6ee45e9b6f2e631857664dc2f9953cb74546e73065a635f063767334049f14b9bca7b3fbc79114df0b336f7200026fe16c8ce5c234381eb2b01acdff9c266104c9b5fc8e1eb910df11e187152329caa9e2f38d7611a7ecdf59c82ddcc1cb3aa8e4d0a2de98469472c550d18c240839913a9b7af7ee9cdfef9fc34c8e4e7ba59122c363a743abf341557a23a4c3b2f68056f1d3d9479f2f1ccceaa8a35a9d0ff275b2758d5eab9f3b085eb2e1770f1d9bca450098f94ed9b70eac8ea3a772c6b66f0d95b3bc5a0e2b7c9de1dfa8edb5a3bd88f092b0764af8b878a8980aae0cfa3c83fd5be5d9c21e59e00781f0178f38e503157812a7a26f282c17cd43d436f9b897c631eb9bb840a9cb7cf68e3dd0a4c92a7ba771999582fd3e03f2fedf5fed9f1a1efb9652c64f99266896129567d2a0bd9d04ee13ec582c34238919f7b0808d64ec7cfc9ab7113670ba7eaeb78e5744493f881a062d47519fdc74368ca8190ffa71b9e5ac21880356ac2591c65404bb3c5424457a03e60ff8fb34f502b77fe7af131081be1b415edca741104ade52b69fa0a0cbcecf1c79105cbcf24eb73ca8348be9763b68e41d5da0f6cc26e2103b1ff5abde6d08e3f40ed9440284d54a10f3e2b0429c5bf6eb779b216710dc6b37fcd0bffd8df9b78f88663b2bb52886c4363cb138aa854a1cae5a16c4e4810f1f67530515d687f3ed64a6c2fc442c21c47e5093a22f2d7a090ded1124288a6fdf6b48985ee9c2fd3af44f55a498d960b2293e58239c145d1569259bf60c6a8b19aab280903545bf6ec33167ee22f90ac653b4495189326756725d48caf15b9c21b04468a5932b6c573235e9a431acd29d1bc072fa6561188e462385fdf2ff4756137a64b183a3c490e5d4fc4c51ef0f2763e5de48fdec7ad6f66834822975da5d999a42aeb8c5f868b922248bb927478a9178f588dc752448efde8135f542a491a705462c77d255b2518f9cc109314a033f62a5349bde26b52e351a4f8c00fdc310012894a47200132e94b1ba8dc07a454a8c9c83f18943a560335c5741bdd2bd0ef27cfc66e9650373901a9534b5c0614f678d5a5c7fd8bec42d152f0fea2634395297f0089cb945284c2c184a725f5626301b30edfffcd325179e227bea4999120e49eb5e74cfccc32e241a6269888ceedc47093595825adc35ac9b337201a76c814dce1abf738760a70142daddda6c538dbe71ad2d8229cd6edaa94b257

private def D15 : Nat := 0xa91e0e79872ff055007235506d4c2ab92c5608308e15792ebe7d1f910acaf32efd037f056caf47ed05ebc2b9f6633c5dc4415ecc862bc5a1e0b04fe883a1f390589d44e4f1c22c2c8989e6892fd016625854ba0d5f0b4005b9e3dd2085a77799a57dd4c2d77a28694d73c16d9e42007eb1c0b7c0b89772a9d05c59a8c869ccd02e69bb274bac8c1753714da6b5c00bb912bb17e67405e43e88d40e2dc2f5fded626aaea17cf0563809c270bf71e114dbfed060364ef98d2b20305a1899a5f6a2184ca5e3e120d20c36304cbfdc2b86230f20e70247c315873703d020818cc584cea90b00c764c2bef43dd06433e7bb4dc238325afa4f39d87e194e2218090e220cb7746af01ba98663f45db93c8183361b821a7998019d208b963355c0cf9abc321a9fd0685322347796ec346cb7c72c2ebc1a58119f485fb90d3cf4eae52d0606a6f9272aa80a8357c0412e1490a1ae042319c8c0f0d8152955383fe06c94ac2804bd68368fa7ca28b10c1b6a9fd141f2810dc6c771f1af0e86ec284c9271c1037a7ada37bf93e1bf72fd7804ada0e0d562c642960070f931ab138bd838c4204537a02a1c85f79569ccdb0e55016c21211f07338c800bc9d6839e50a4461b2781d16fc533df28d0e9dcbd4219189875815cd88c1c703b0a76236bfd761daa434fca04e90ee7b802914341877d30519e0e4983c346e50f1e3d01e3fd1bfc77bf40f32c8907db78007a2dd5828416903d62fd2671e71c1ed7accd383b9b0f7f00118402e407c91e2a415d4203e962ce702f9ea1f71d996c0b7660fcc61137d9cf307eff40e171abf83fce07be05aeee200e5d2f000762101aee1e2c298d08176046c0ae040410a97bdd15b1c20ad3c9be5f948106aa9b2e441ee083f6414140b4bc424be6de5d4154214e7cd607295c10bb964c374300886800b27aaf3904391fefbe5df5621f222c7ef2f02110db65d9c27158891375ac5ed9c044dce9d58e74fa2298334d70e99511610c5317715b08bb094202c9e60462cb10bfedf2e2340b332f4fa8011b59a90e2319e88e577994d5c9cc47815e1ffde1f023eba734c67a37120b637310273c8910838da3c944048dafa7107fcda249913fe5df61b1262694d350a4f093c2e47b8c85004a398f3be2e77c2548fe29aac5e312baae6a090282096878ebc5c8da84b9d25992dd34625fb6a3e5ac7ba1314350b0c532c899564995cadf4c4d05c67bee923826b05cb12092a3136eff682a448e09c2f26b392b8d04e737ab01bc2562767d9e2f82f5e13cb0faf5b525d09f1237711c705c4fe64ad9241f0c2821e6206a68841428680446a80e0a1ff8cd687fbdc515e3f70731aac28de85a0cec2fb14870a7fe2f37d8a4f73795b23e2052db60c3f2e336299dbc858c309914e6f9301696ee8a7f948073560d8545db6f48bf6a82a5f8ed9588f22154836175743890ab05ce2764855c55e549f4a26c242b24008f77066b15aac32c4905d28ae1cd9934318505772218691182a2beb1582f558ea160ea2595ccdc90b13e798578163c5904453b22b3442cb4d175e83a741673d57c6e7c9e0b46abcd33d913c5a9bbc70092b5c2d813810a6c17f16da5e666282420b7a1b1e94cca005c388e4e53492c2e504ce105079c17423edac315328bae366c8c730105ddac1c8e0d3fe2f2213598e0e8117ab788f5d0f410be2fe9041c9f905f825d9ad55f102ff68ed0bcff6418160d2bdc7a440c18745bbef3480612f684609ece830cdc28035dadf1881fe4968d7de8c4e9899bf50d6862e1e8117d95b431a7b183fdb01e18ef4d72412fd08c856c0d7d859546499e307c55efe32845ed9b2728b195dfc2157f0700cbcef728160ed066575ef57b73b63363cd5fc2859819ce0bc1eead350cf5237c6dbab70681a6167adeca23445ffd4a416d41a3f7daf31c7748d2e08d6ce45d6869e2efaa4d5a16352af8d60c5ece1ab25333d40d9e0d67a024e55fa1c6bb10ec69b40c03612bae026e1cf1b268d89aa5d8e0da1ea0179e26d46d84c38198bc3836fd484cccc9da1b9c2dd94756bb8ddce6fea5019e06f5e125a757ac637eaa352bc73cd1c1335399729360e1897a5a035cbc713cff88ff46cc38dace04d149ea1c8ba4af7b8eaa0e54fc76933f8e473218efc1252e439cdca513c06721d057d2d67facf0e9215e86247ae8750bc4580a7eb43ac39a00bb79631d80bf92fe10cc0ecfe4687c238cc76fba2f535cb183bbc3eb5d5eccf1dfd6cacaa6b5e8f0e685aa8c4a0478f12dde48351a3cb7b9ec13438f1e7b853341c5b68f4da218d7da1687aec67ced12ff43db60cf737ee8e1efb09cb9e93218f8d91f2efaba0c7ced5331b2f6c63eb7390280d5221f7bfb063f13db0fce382e9c349e47ef3f21f9befbe3fbb3f0fe04d451ffe595ee3f56c900f95071e86e588100465d825aa440c21ff73c40eb2082253c2f8d431051a8ad1c7c7988312515b2285b841cbdc65ad9dd521075eef45bc3c9094734670bf99c852a14317fc41e42d874dcc12da2218e06b36c8a0f10d7f4edfb309e887478fa16861ca43e7e9b1b9f42f

private def D16 : Nat := 0x258277d612b74812e0b629c3eda809802f6f92501404c80d90f373d00268079212363e8136071fe725e1409c06b6350e5d004e85ac8a07604027845e9748927013e3237bcacfd40a0223f67384f40509673646a1330288e44f56d7d801468d90c3d28740a4560642f9310052b367a7f840f0299e495856680814f1a14a27d3b00a8a27ffb29324054dcc41e115c902ab4893cad0a70157d8affdcc1f00ad082342407e805712c44fe582902bd1227f032700160ca527a1725c0b187684a4d7a205955a4866b85c02cf4335bcb0360169efeeba9e6e00b620c8c4c20de05ba5a1ca4261f02e1dda6f4584381734a7a60e613c0bad4bfe216f5a05e02f9e37d8f502f4e36b565a86017cdaee0bbc7240bfa3ca51440880606deb595bb02030856789a920c0186a24555e8ca80c48e663f0c6bc062e6b571e7130031c38ca6e5c170190a17ed4802a00c99513551da6e0656d98317f83803308c6270b896819ad99c14de8140ceb852b90088c06802d45a4ce2c034553482dafd101a54ba19a41ca40d3f8a70adad4a06aa6ab6b9a012035a8f8918f90f01aff896db052b00d956946400a7606d595fa1173350370433887de1401bae1863d79f6c0ded2a055548b00701b33f2041ce0386706faa573081c6077d145c7780e46d51e5752aa072ec6c1040294039d194d835bc881d16b8b9ae26b80ea27318eb79d8075cd4c67412fa03b43ff6e0631981dd0ec4f0611d80f000c93ced3d6078be1a1aefba803cbe69650111e81e8f23f13890800f5faa44af400607bbf1b066870903e40f5c180b7101f51712dd34f280fc154f80104d007ed095baa219703fcbc7e29f20682017e5bfaca7a010251590d0f43a081f2d17cf7bc90415f0381777b4020e2938e829fb0108af50893076a08526164596573042faccb05966f021b18cae92bd7410f2fc6eed61100886aacbdcda8d0449f47d9edb3a02284e3602a913c115d34e97fa67c08bc0de3e4395e0464c99c04c5cb0235caa0f30d51411c9a7b3a69fa608f28f4cd09a2004802e77c037eb82438f352a7027812385e1e3c0e5a092a33b1b9403f049c2567b0f0b202519d1ec233ee412a9618f52acf20962ffc8491d7604b8b0c7fc0fb3825ff58c7428084131cbb81ee4550099cf8509a5f2504d5d2f9f99c5b826e99af912cc9413927585b7d0e209d822150ffe4804f38e64210da8027d8abbf757160140a993ead92d00a1481ea2d4aa60511e571f4ce94028cc9e80791e6014853064cf1d7c0a521cae6b69e50530da93ecbb8e829c586c9abbd7c150244c3c5351a0a90f74a0cc34d0550703f5f956302ac3784f63f0e01581e03a8580e80ad116aeee512d0570a8ee6b661602bc686ec02196816040cbaf1fd600b127fd856d0fc0591871fdcd44382ccec69f28ca5c1688d44974219c0b5537cac3cb6405b30d5715619f82ddc4b8cec8fa0171040fc93aab60b994393b46db005d53e1bf0915582eef29fcfaec60179a5cfc8900260bdea849722e1e05f81bfaa7f30f030077659b878ac18273282cb24860c256b0ad734d0061ba983b60f8883125452f56057018b6cbd99926720c6d90ff128356063fe94bb833b183248ab2adcaed41949335b7f05ac0cb71f5569d4e40664ddeb4f176703371bd1930c5c819de7372d601140d021b44f9317b068a89fefe5cff034a08fe60b7a801a7696994042420d4e8a0c702ea606b0f0270ae6e6835d5389aeb32581b11a7571fdc4e0d9c70f1ccd86906d813075800c10370fcc5dfa74901bafb0430913780debd542143d7006fff547435981838506070ed5a2c1c50bc012fe3fe0e3cbc510899a6072899917fcc2a039970a2fd56e341cf4d542d0beee0e8f2b78dd1aa807520293eef4e783ae3df0febecd41d9c06c59474280ee32819e739cb077c32ff79907503c36f49e5250441e465b52ef41620f38b79a4da79f07a72d87e6a3c083d90607ec91c481ef3ddbf7afe880f8fdf65b4c53407d2f4e3b169fd83ef0386a5cd9481fa498ea4c602a0fe8a4ece8a79707ff8bcbde076b04056922e093200205897bc4349a810430da584a25b082cf4fbccff3a841c383a952271c210fe5275628e6109f1f09985639085b33310d6b2f8433722ccd34df821ca8c25d8563e10fcde974a4132088a492b2df3af844b18598c510b0228897b9bb73f4115c51d077cdde08ba39ab8c872704632c21b77e68c234a12ebcbc8fc11bd7e3a52dff408eb077524cfd0047baee6fc57e18240f08cae7939e1220695cfcdc58091cb54c5d67120494a20bb77d26024d7846b31512c128518c31f2b72094f45f6d3c5db04ae06f2da6271425a390e53cf8a812eb91f98134b50982bc3b26f18104c7deffd07e868267339553826f01353da8e9bd2dc09b71ae0c0e4ec04e22b9663d6c98274688da0d3bb813bdf8122a407e09ec64af9eb5ed04fcee1aa0e971c281d8a9481676c1429f014b87d1e0a229c701776dd851827f0b9f5ea028f849a64daaa41497c8272f2b400a59c4eaa1d4d88533da7ce9a386029d6d13132c8d8150785da5ce84a

private def D17 : Nat := 0x5f35df4921ef002ffae72836ea80182dc7f669be200c2f3ac59d1f900623df3957fc5803181bd30f5664018f29b38f81d400c9259ae0a2cc00655c9e5f6be1803313f1064f904019bd26b5a7ab400cf85963ecb7c006892754c3a978034b1cde2d8f4801a8d903dec8b200d614cea2ee13006be0114594b600365ba0a4fdae801b63fe75fea0000dcd47ad888bf006f460e86f161003811b7d5c1bc001c4098d83a63600e3c5d86305d70072c50cab22a88039d463af8989401d2387b88647800eaea2b98efa200765daeb9f3b5003ba3f624eb23401e0cf447bc59400f242bfbf4588007a109b35d75f803d80c2e78777001efd089717d5600f9d0e724f041007dde7c29a5f2003f6b1f6eeaff401ff3ef9ba660a010195fb3e52710081c7ff3668d480416362ff753d8020f1d531bc8f20109935cc0f31d0085cdd5a132c7804369e6b1464dc021f6e6206d6560111ca73bf3f2e0089f0b461035400457f057731e8802303501d04782011a3cafc45f44008e31542cb4010047a31c25b71a80241741ce824fc0122eb87f01eda0092907188edd68049d68979fbf0002532ead11aae6012bd87b12e1c400970eccd625a7804c19ae20cc53c026567bb9b454a0135050fc9a4d9009bad2a5e9d8e004e6cecbd9b54802782261969e1a013e72d49a069800a06c526469fc0050d0a9f185fbc028b61c810b604014823600e547700a54d112f78b00053454c6256e5c029f29284a018601521850d1995c00aa50371b97d40055cb3cc189afc02b37bcbee8316015c534dcba9c700af7698a67b7f005862e5d34d62402c85d0d4ddb1c0166d6063d29fa00b4c10e7dbfbe805b0cb47584e1402ddd05793466e0171a231db8a6800ba30758ce549005dc917a6c472c02f3d926fd8370017cb990ecf68200bfc5af0b46e3006098808d4b610030a7b0916961e01881dec6431f600c581a08a057a80637b627df8b600321b99ceb62c80193d115fc603e00cb653401e8e500667233033a0480339989343173e019fd4e854b25700d17157e1332d00697d69e3f335c03521baed659ca01ac2b470bf65000d7a6ff196437806c9d812a5e3c4036b46c486354a01b8d61edc044400de07212ceb9b006fd2f52ae195803851dbb92b96001c5d765b5043b00e492ba3cc64b00731e448adc6f4039fa48dd1456e01d3311ad8884e00eb4acb1605d780767ff0476747803badf47e2751e01e0e546f4765000f230593f3ed08079f87bbc07d3403d6d20967a48401eef5fc3dbc1d00f9446f05dbdd807d886ca956f0803f3810538024201fd65568ac9930100881b8b530e8081304b3b975f80410f081952552020c357b6dcb2c0107fc72d23acf8084f0a2113c00c042f24d85f1c46021b689a4e9ff0010fa28dcb3be88088c9fe415c3e8044e227747eb58022b00ec84858601177b8a61dddd008cbcef6215530046dede0066e92023b00b56f74ed011f888b892aea8090ca078ed706c048e8ba88894ee024b6a42912a520127cab94828ed0094f1db6e9a82c04b0007b24e960025c3feba5d26401304340c62444009935023a01cc804d25116cb5e2a026d8412bc57670138f35456c9dd809d9415c15e74c04f5824f354ee2027f39244e481c0141dc2b860d6f00a20fb2729dff00519990d14ad4602916197575297014aff0323d8e680a6a8775f1a818053e9a4e424cc002a3ffed6c4cdf01545d1d4f81f600ab5f06414df3c05648b25eb404002b716b2d1c52d015df7c18302ab80b0340382669b4058b70bcbd3df402caa87e9213840167d03c9df1e800b528163fbb03005b3505111fc0602deb7f292e6370171e7e0f0387c00ba3be8501bddc05dc2f3719798a02f347bbaa42d1017c4006447fab00bf70264902320060612d903265003085a91b2f4de0186da09ea55c000c4c57f8398240063100b725dc60031df337a063ca0191b74ec0055980ca3ca6219aaf0065cfe68269d780334147b91c90e019cd93d3c1c0200cfd64f121294c068a11991e06d2034ac136e4bfc501a84143769c9c00d5933215e2c8c06b8400dbc6d420361fc4e4726b101b3f0d531da2180db7409c42a93406e78fa06c93800379c8b1c84d8101bfe96be2f72600e179938e79a340718064274ec560392295ce9664d01cc2c86ba068300e7a48fc4d44080749a9fc175a2e03ab2156ad33d701d8bbaaa9c98600edf5c19985c9c077c80ecaf5d4a03c4b3b1a6ed6401e598626f07f400f46def24bfa6c07b0914acea1e003dee38c08508a01f2c43e977e2000fb0de16802c9c07e5e16457df0003f9b40faed99b020040d5885d568101d6645151e58081c779e97f72804152872301af0020e0fc3845aca0108c846be2a64008545a765d4b36043143f4e52b74021c32aab14922810fe45a7e42394088d90800d302c044e09e4f524af022aab331d38da01172b74560898408c82067b77840046b7d9b5ea87602397b0ac31b6a011e9e6c00e7988090410f127ff680489a27d00666a0248a3e58ee56501263e1c3344cf4094168f7f62b7c04a87bfaa0993d

private def D18 : Nat := 0xacdc078d708800573975243bc8002c0353f1069400163567e5cc13000b34cbfc2a228005a78ec64ce14002da6a46661ba001708de32c573000b9f70030fa38005dd562748fc8002f5891d2e6d40017e3b1de6aca000c0dca38938e800614fc66220a4003119949a668e0018c61f899633000c7ff924f4f400064e90e30d5f40032ea28a0a2060019b06597e86d000cf61c333f3a80068a23705be240034cacd5fe974001aa2c43b26ad000d7053b7004a0006c7c45558ca00036bc06002f4e001b9d7d7ed2d3000deec0f21bfe00070784513701c0038be596e90f6001ca0d553fe92000e71861abd26800749749e0d644003ad252755674001dad119d5a45000ef8c661647700078da6f3e1f60003cf87fd46a7a001ec27a3b8017000f84a5f715ac8007d42d8bc4488003f31745a4bf6001fe159197c160010154a13a34680081d1b22f72b800417dc6fd7a86002109fa3991df0010aad8fc191b00086882fe29db00043de12f65ef000223cabc2407c0011457a0946148008b678ecc0c9c004652f7d9b0fc002379be0b85070011e555ae656c800907114c2e3180048dd19b35ba40024c183ac5cb000128a957fe7a500095a610b5a904004b7d2121e0fc002614518886bb001335643a5b8e8009b07dae1d308004e33bb723ec80027727ede86f40013e5edc9779f800a097d50c4e540051019abc54e40028dc6555e93300149c5f4f43e2800a6576abb11800053e775ffce82002a52610dc66c001558e72b64b7800ac48116fb4b00056e609418f4a002bd4d0ab8bce00161bb50286b0000b26b48e312d80059fe15a9a54c002d64156a04670016e4f9c5ebbb800b8c29b41f604005d3061a1c0a2002f009328a5c30017b4e7bb19dd800bf4f9d6ad08c00607db8f431cc0030aab07b1ff700188bb283abac800c613ef2c84a80063e6eceb6f68003262d6b931840019698f2542c0800cd113b863c2400676cd472242e003429720ebf65001a4eb4119c4b800d44938e851b4006b104c33c5e20035fef18c31b6001b3b592ec806000dbbda9764d0c006ed236bdb5e60037e3c7371540001c2fb7df8195000e3705b49f3700072b37ca0ec0c0039d8681b0234001d2c0b0bac96800eb6328b76d5c0076b50c942c3c003bdd4c5ac860001e308f28f36f000f397f89282b0007ad7db96c762003df2ef41e11f001f3d824388fb000fc10be74ee28007f1ce513e822004019cf56272900205324070d3b80104cf7b05c8d00083852b066b9e0042526e69d48c002171b5c795150010dd63c420e20008811b61d46b200449d51adc6d00022997a8ad52d80117271dc6396c008cc395e077c80046fb01c409810023cab7116ffe00120c44918fcac00919be0d6857c00496c0ad2a719002505b1e067148012aaff5f7111400969bb4aa8a20004bf0fc96c05e00264ab34aaf9080134ec6aa0216c009bc43652cc14004e8a6a77ea2b00279a057ae9d70013f7bfc24cdf400a1169237e2fa005138eb9bd19c0028f3f47d3c6f0014a610eb5c9b800a693fc5c696e0053fd1afa267e002a58ce495202801559e15f410ac00ac3db0853b2e0056d79770cbe4002bc8e2cc7a6a00161359542360400b214f2623f3c0059c903d84eb0002d4483f3eea88016d2a2016c9e000b81b0db7bd8e005cd20718a1d4002ecc05b737c1801797e5a4fd56c00be5156883fca005ff34c3e200700305fbe22b8388018634f8876c0800c4b9293efc6600632d828ed291003200056258140019350c069502000cb53eadacb7a0066815d9ffcd40033ad35cc5331001a0d48909aa3c00d2230919a44a0069ef956bec25003567abec29ae001aec33b3cd01400d927faa4a2c4006d78e6680b6300372fc68db229801bd1fd1f019f000e0643f3c93be00711e119b39e7003905e6c84d8f801cbed5a83c3cc00e7d95fe706dc0074dfdcb46503003aea700a3c29001db2ef525d7e000ef88ef1be4be0078bf12216395003cddc8241391801eae7d52e1fb400f77488f38820007cbc812612cd003ee057545535801fb1b417b18a400ff9dd355585c0080d8fdf3b37f0040f2885324f98020bcc94cfe8e40108067e26e39c00851561c0870a004314c85e1f920021cff3e3351000110b0437b76f80089728adfab070045478744501c0022eb6c14f969c01199ce7c4329c008df15cd932aa00478b3772447280240f6b6d363e80122ce3a0097ce009292c0827cdf0049e04dfe3fbc80253c2ccd397c8012c4613ef8ebe009757a416c5f2004c4742b48a9f802671ec72e01f40136065a40e1aa009c40fb4ff3ab004ec09023e07b0027b0e7fed062c014010fcc72afc00a14fbf7f9a7800514cb3a9f90b8028f95e7ac2138014a67f6aa339e00a684efa83a6f0053ec2d802dc9002a4b905fd4a7801550d4e99bed200abe19096b2af00569f80c83a46002ba7bf9cf2be80160031700c09000b166acfbe9a4005967339916ce002d0e2f9d42a9c016b4b6e38fb5e00b7155586a89f005c43cf0bec7b802e7f254ea39680176e87ebf025200bceea0fda91d

private def D19 : Nat := 0xe078a34a438000716a7ec4e4c000394dd9816480001cf3fd6dbea0000ea0e9c94a100007641c4367040003bbfaf82f880001e3009951f90000f408439df900007b4b5933ab80003e4aea292660001f78e6c31160000fe696aa989800080892b30e8800040f0825bf1000020cf1284c6e0001093606fcbc000085fd3947f8400043b179e871a00022330ee33a8000114723205a200008ba994cc7b0000468edbcb89c00023a56288ccf000120222a8a190000919061e48d00004989bc7ec6a000252698e7fd400012c4a55dfcc000097b3d825e500004ca33a4781c00026b7426342b000138ef412d4800009e1643378580004fdc7d884de0002857f4760d600014615a2b45e0000a4ba03781e00005336b914bf00002a0949def72000153c25b260c8000aba18ea933800056b32a879b40002bcbe2cb2a1000161fa77002e8000b2cf709f3600005a531a9b8440002da06503056000170c32ff5268000ba464bf69980005e17dd862800002f877c1807f00018021ee5dc70000c208dace1840006202d35607a0003181d9940810001901c4ab5b48000ca19ef8636800066156852e6000033903529c060001a0b80f22838000d27c75862f00006a511560eb800035b34ce6ba20001b1fb3905cd8000db3372066000006eb7606691400037ebe5669cb0001c3ebfa9a830000e44204e06340007349dcb56340003a3aca07eaf0001d690bc9dbb0000edab6964e80000780a2b75a960003ca0cd223610001e9f02003410000f772f7377a40007cf9fc150ae0003f1ec83dcfa0001fe10ffb62d8001019c233052c000821b0cb83a600041b59c4d023000212fa7265c300010c2a8044554000876f2aafbda000446631e6da4000228b3cc5ee280011721c07362c0008cf832efe300004731798387a00023f44a1725180012285b5bd1c800092b8128bf5e0004a186bba614000256b4c6e82900012e5a531c46400098b0c734c420004d1c098193900026f0c5580a880013aa3ad88e200009ee45fba882000503d5c6f83500028853ab82c180014765fd01330000a554fc92490000537d76fdedf0002a2936ed8a4800154a59d99c9c000ac04d05ec4800056dd74ced1a0002bdd48f3a97000162671094bec000b2f6207cf6c0005a5e7af325a0002da20486867800170aefd80464000ba2b459450a0005e01b8336dc0002f7802471ca00017f82335cc10000c1a6ac2ab3a00061c8655a31e000315fdfe0de980018ee5a9ca73c000c96ad53c45600065b3c580647000335a403028580019ede823f0b8000d17a56d72f200069c5265bc150003567cb69ae78001af7209431ac000d9d7dcbb5e00006dfde08f2f800037892f42f030001c0a5b7b7b64000e28628fe586000725f57fd30600039bf1f1bb158001d27f3424590000eb8814b33d400076eafc1c65e0003c0a54288178001e504540d408000f4e090970300007ba2484e3ba0003e6b8d9e5540001f83b1d52618000fe92a5c109e0008086c437bc900040e390df37e00020c29c7972a800108a17658190000859a041c9ff000437329a8195800220d6bdb336000113103e4bd9c0008adda93c991000461b2a3fbf6800236489f2c2080011de25412e9e00090536232f4400048dc6ba6deb80024c8641b8a50001291b296d96e00095fceb588c50004bb7cdc961500026396b2cd36000134be4c2d5c80009bdc0f282300004eae37b0e0500027b81393237400140cf67013a8000a1f2a6a528f00051c097b85670002944d56a40a00014d524246f76000a84299c4fec00054efe3c110d0002ae02c97d1800015a4ac4e16a2000aecddfdabbf000583d1968e3e8002c8a98e6a09800167bcf513dd8000b596800585f0005ba93e41aa00002e449e22855400175acf962a74000bc9e91a183c0005f35600a119800300ec434f574001841f1979082000c3e83cbb79200062e294e7c0880031e9974241e00019317bf146cc000cb75ba8714900066b1fba2d2a80033d5a7c781c0001a29b76f525e000d34955d7fcb0006aa4bbe2b9000035d38ab92ea4001b2aef1d4b0a000db656b9da7a0006ebc066c7fd80037e3d9a274dc001c3570561a46000e3cc6b6208b00072f915628138003a0732c53abc001d498ad415ec000ec80d7cb205000775d2c8589e8003c3e393ae1d8001e6790c1784e000f585471f78c0007be999777690003e899515c524001f8fd6c93720000fedc63cd9cd000809fb3ff4f200040e9f38376c40020c2b4283a920010888ecf69370008580de4ee60800436006efc0c800220082bef642001128db6fb6c20008a8e854a01a00045ec87286b5c0023499f2365420011cedac0de7c0008fca20cf14f80048903181cbd000249e68b36aec00127abccc44a0000953534018e80004b4bc8fc1eec0025ff41a799b600132cb30b05e40009ad14d95c1e8004e201669b1e800276c8f2661b40013e4f06f9bcd000a0a0081e739000510de895dc980028e6b957a81e0014a3a96fb5a8000a6a30a5c0ab0005416146ccffc002a6e2b78c948001569140e46fa

private def D20 : Nat := 0xd0536390e000006965b7c60800003552abf5c200001afa2712bd00000da5f1e227000006e7a3a8644000037e45486b800001c46b9496a00000e4e1f2d388000073caf090c000003a946ab70600001da2acbc7400000efe12852700000795a843eb000003d64473d2200001f0eaf907400000fb623e32b000007f2bbca35c000040555150860000208b773cac00001076aef2fc0000085417eafdc00004368ff3cf000002219c0d5570000114013384d800008b9ece61f8000046a0d6fb1c000023ba5158b700001212b435af800009246cffddc000049fe6ecf220000256df5fef8000012eef994e000000993cc9538800004d836dec9e00002735848d03000013d54f509100000a084231028000051318d20d400002911dbaa5a000014c625dfba00000a8206a1b980000550a97831e00002b03e33a14000015c1f2627c00000b0155102dc000059106b2bb200002d0c8cb710000016c92ed0a700000b866b16f8000005d44f9f10a00002f2cd39388000017dc5a29ee00000c1188daccc000061aa4a2c3400003165bd9c13000018fbf8a7d880000ca2f123abc00006642778420000033b85b5e3700001a2893f18180000d3ae976fbc00006b0fb3c04c00003625c892a800001b62bb513080000dd9ba329200000701447a2f4000038af2c8b5d00001cab03ebdb00000e7faea8b300000755293cb0a00003b55baa58400001e0208faa380000f2d153d12400007acd119e3800003e1ab2bf8e00001f686c066280000fe23f82d8400008086543b36000040ff61b366000020ded525490000109f825bba4000086810974a60000440521d4f900002265f33ab280001165361828c00008cbffad4ce0000472d5b7530000023fe7c393300001233b698a0c000093460eaa6c00004a79856985000025a92d66f88000130b637027c00009a16491ef400004deb25985700002766cba48e800013eca007fb00000a133cd568200005183d18a1e0000293823b617800014d7d3c47d40000a8a1de99d6000055452effae00002b1e0a8f13800015cd6a2b6c80000b063e18a9000005930f48da900002d195da0c2800016cdd30b6900000b87d5d622a00005d48ea3d5600002f2b032b3e800017d982a4da80000c0f1fd3bda0000618eea32f300003153ea915b800018f0f1d43a80000c9c59169c400006604e159cb000033950caf6780001a149e3dd280000d2fc10d5ec00006aacd0161c000035ef6c34e180001b450a7af7c0000dc999a6f0a00006f88cafd170000386416013c80001c82be48d0c0000e6a276a1e20000749afb931500003af42183c780001dce46b8ae80000f11b18df4a000079e5a1104300003da0b11ed200001f2836620a00000fc08212f6400007f6b112be40000406af28e280000209125962cc0001076e5dd2540000852db8ee69000043541f50fb00002209b29598400011352cceefa00008b301d8a960000465d7d17598000239281c732800011fba9e4ffc00009174dd3dda000049885e33468000252c3df149c00012cab352faa000097feb0382000004cd6220d95800026d798747c000013a2a2a130400009ed0698b4700005048359ea08000289549889140001483d4cb4880000a5ecf82287000053e013eafa80002a66107b54c000156eaa5ff160000ad5767c1eb0000579f46843700002c4ab3f17f0000166387a196c0000b512e20e3400005b87660dea00002e440229bec0001762d4a82bc0000bd22af9d4c00005f9a1ac6fc00003052d141ef4000186cfd840da0000c58a390f9a000063d91d177180003277ff7e8f0000198272620780000ce4d08326e000068463622cc800034b473948400001aa3a7b08040000d76ec92bcb00006ce3405f1f800037091cf54000001bd11645d9a0000e0f34bafd2000071b228310080003976f41d5740001d0b3b880ac0000eade844018000076b4ec8c7180003bfefae59780001e5299957e80000f5348d752400007bed9f9aee80003ea23cd6b580001fa7b76f3d00000fff9a952660000815e6766bd80004161cf7fa0c000210b21246ca00010b3242a4f8000087097e8bab8000443ed2ce914000227d67ff31a000116e2ee6d5c00008cf134ed540000473a716ce3400023ff22b2f64000123106d54a800009317f0732900004a55e11dd1c0002590ed8c26c00012fbfad2d4f000099802dca5280004d92632027400027336aa169a00013cf5ca7fec0000a02c812d9c000050f14492f8c00028e742065f800014ab81224600000a71f97338f80005473dedd7cc0002aad21fff4e0001590c02e78c0000ae5c35a2f40000581b981a18c0002c85bf3a502000167f74f3e0f0000b5e53c4dcc00005be9e384b680002e71d50067e0001777fdf044c0000bdbda5f31000005fe041ec7a4000307225754b4000187abd14c2b0000c5e8892748800064004228eec000328779cf294000198817e38d80000ce691944368000684b8192c1800034b2a2942220001aa0778e8f00000d742a75fbe80006cc3ac8022c00036f477d8ed80001bc44916f76

private def D21 : Nat := 0x88774cf2000000452424bc8000002307cf23c0000011bf8721d0000008fdf520d00000048e44d6c40000024ee09bea0000012b5c146f00000097aa58910000004cd6932180000026eda1f240000013b8d23b70000009fdd597200000050fd79e1c000002907dd9200000014c95ed6e000000a87d8b0a800000555ba4bf8000002b3e122500000015e813e19000000b19063f100000059f3d747c000002d91a59ec000001715a671f000000bb1b9dee8000005ec8f70240000030040f21a000001852d44e6000000c525391500000063de0d014000003296d7c7c0000019a064538000000cfb37ef800000069364781800000354b9b772000001aff26de9000000dacd060e0000006ed4fb9f800000382409bc8000001c6ff63cb000000e678b52e80000074bda71c8000003b21e6b20000001df3b71f1000000f2bdc7408000007af3f238c000003e470bee0000001f8b5913c000000ffa3cf0b000000817bb1a30000004195697d8000002137d70430000010d32bb338000008858e87c800000450f06e8a0000022fa37b900000011b72da668000008f8fca71c0000048b6044320000024d38e6330000012a6cdfae8000009724bded8000004c8c9b4700000026c4fb2bb0000013a29e6fc0000009f1c5e624000005095207da0000028cfabc8d0000014ab379dc000000a77b7eab80000054d204736000002af4dc19f0000015c139466000000b0472b8bc000005945d4f96000002d35d6ca30000016e54aa5c000000b984ae434000005df33e754000002f93f5f9f0000018181ac84800000c3398f4440000062dd0d3de000003210a3ef200000195a60e3f000000cd6b990440000068062f08c0000034ad5bcd7000001aacdcb51800000d820daebc000006d71b464c00000376baa565000001c1056dfa800000e35fac650000007322d246c000003a4d2eb0a000001d85a153d000000ef2eb00d000000791ce3a52000003d539b390000001f0d97b77000000fb94d7058000007f636b25c000004080b65b10000020a91fd3a8000010899646b40000085fa14dde0000043d65b7350000022592a0708000011643f0f10000008ce4b823e0000047567bba900000241eb1bc8000001249c6ea0400000942759750000004b031f3b80000025fabde7680000133ab2cc3c000009bc62c6f4000004ede65d200000027ee618458000014378dbf9c00000a3c595e020000052ea8834f0000029fabc1fa000001540e9270c00000ac2a2de88000005729d90ba000002c20fa6138000016575d053c00000b4f8c2384000005b9ec60db000002e62569e300000177b88462400000be365860800000604bd92f90000030c0197090000018ae110b8800000c7e8303dc000006533b9db000000333b9a5500000019efa4fcc800000d213c67ca000006a592e3410000035d6404ef800001b40f999bc00000dcbed737c000006fbf1c6bb0000038918293d800001ca2cc910800000e7ef60b120000075688c1fe000003b6ee93c9800001e15e419f400000f3aba6278000007b58a7ca3000003e700dfee800001f9b0f51cc00000fffa32ca0000008192be3ce0000041969cedb000002133269d24000010ce1dcc8e00000881a442f60000044e4554138000022df0c0cf4000011a69c886c000008ef2d5db000000485b0a27880000249fabc7b80000128996be9e00000962038a7c000004bfca39d0800002675fc76d000001377891d00000009da65cea8000004fcb1f4da000002862ffb85000001470f5da5200000a5895fb4e0000053c8917f0800002a67c295180000157664f1e600000adcd8cb780000057f726043800002c855dfbe8000016886461ba00000b67760378000005c59213aa000002ebcf74120000017a7886af800000bf8b891770000060f0e111300000310fc0a390000018d46bd50600000c90eeaf560000065c0de19d80000337ef9d68c00001a0fb0333600000d306a05d7000006acbaca5c00000360bf0916c00001b59fe2d3e00000dd77fd131000007013fdec88000038b801249000001cb405ca6e00000e8689070d00000759ca13f4800003b8497145400001e1e7ebfe400000f3de27dfe000007b6885471800003e732db9ec00001f9a28c1c600000ffded168000000817ab950680000418550ea9800002127cbd7a4000010c70de58e0000087d66ea2e8000044bc9da538000022c838b41400001199ae60e1000008e7ef9e6a00000481ac2c6900000247c490fb6000012763c8cd9000009577d4970800004ba181c49c00002644e007b60000135d2b2c35000009cc49e841800004f52af70dc00002822ea7fe60000144ef1f19500000a4691f62400000533034c23800002a175f889c0000154c0db2e500000ac694869880000573c0fa67800002c2340c87200001655009eb800000b4c936047000005b7853dbd400002e479aea040000176a5273ad00000bd8d318f4000005fe72bd29400003085860dda0000188c90b9ee00000c6b9b328280000648ad99750000032de2640a0000019bc4efecf

private def D22 : Nat := 0x3a2189b00000001d836cb00000000efbe17e000000079b737000000003dcb26400000001f5f19500000000fed334e0000000815e059000000041ace0380000002157395800000010ecf1d800000008979d7a000000045c9ed90000000236d6d4000000011fbf026000000092115c100000004a25b13000000025a36c54000000131b0ccc00000009b2b9f700000004ec3bd7800000027fb05dc000000144b32880000000a4d010d000000053a7d6900000002a762268000000158d58e20000000af0686d000000058d5f5400000002d16c51000000016e284d80000000b9d745200000005e5249600000002fdf0cf0000000184bc9920000000c54b023000000064213d0000000032d1368400000019ca491a0000000d16aed200000006a47774800000035ef9d480000001b5f352a0000000de40b42000000070c9dfa8000000393cbd3c0000001d0bcff60000000ebd68ae000000077ada1280000003cbb34a00000001ed16d0a0000000fa3731700000007ef82e00000000406dc5b400000020b1722c0000001096dfb9000000086af4318000000445758a000000022ad584c00000011986d8900000008ed8ec10000000487afd4c00000024c6ac8800000012a8e5aa0000000977b87300000004cdbed8400000026ff112800000013c91c000000000a09dc990000000517d8f1400000029583ebe00000014f9efb10000000aa46c3c8000000566376080000002bd40546000000163c4bc00000000b47de6500000005b9167000000002e744d56000000179127a60000000bf4b06a8000000610b59b8000000313b196400000018f987f10000000cab6644800000066d57b9c000000342a870e0000001a767ef20000000d6c8ae180000006cf432800000003744d0840000001c092d700000000e38b0808000000736c1f740000003a8c4df20000001db2c35e0000000f10711200000007a4221cc0000003e03770a0000001f7480a50000000ff46e980000000817b5a4800000041ace496000000214fb5ee00000010e5538f8000000891d2e48000000458b52260000002345c57c00000011e3d35e8000000912d4b6000000049a19fc80000002558240b00000012f0aac5800000099b1aad80000004df2d3ea000000278859c2000000140ca0578000000a2b0958800000052821d3200000029d80325000000153884f70000000ac30a7cc0000005752d4920000002c48d21e0000001675345a8000000b638d5a40000005c687f5a0000002edc8f0d00000017c395968000000c0d06f2400000061c6d16c000000319519e400000019249bad8000000cbff24f40000006771af9000000034746b520000001a9946270000000d7cd0d280000006d6d31dc000000377c95ff0000001c22a1af8000000e442a83000000073bda63e0000003aafc7d20000001dc1c8bd0000000f168e62c0000007a67932c0000003e104b4c0000001f77e43e8000000ff492c60000000816fba5a00000041a088ea00000021462c5000000010ded5afc00000088db1bb6000000456308a6000000232de8fc00000011d5fd32400000090aef86a000000495a737c0000002530730080000012dab7d3000000098f0d6140000004d89950b000000274f34a300000013edbcf68000000a1a6821400000051f35d41000000298baa88800000150fcd4d0000000aad6151a000000569ae2270000002be7649c0000001641b3474000000b485f6c20000005b8361b60000002e6406fe800000178443900000000bebce17000000060b043c800000031034b0180000018d85d8a4000000c981e65200000066251c2000000033c7002d8000001a3eebd64000000d4dc71900000006be5ac8800000036b10d558000001bb8e4dd0000000e0d44eb800000071f5e70e00000039c371b48000001d474b60c000000ed71ad4a0000007859f0500000003d00461d8000001eeb2f158000000fabd258c0000007f1621ee0000004069be3200000020a5ad3fc00000108bfbd96000000862f0d13000000440229af0000002277f15b80000011782ee8a0000008da97d2100000047cbf5c1000000246335c980000012710aa18000000958a7a740000004bc9ae700000002668c485c000001377360400000009dd74d4a0000004ffe00140000002889f7e4800000148b60552000000a69580d3000000546bb8e08000002ac83b5b40000015ae41834000000afcae6560000005915ca7f0000002d250c4e40000016e09a8f6000000b97d988a0000005dff4bbc8000002fa1faeb400000182335fb4000000c3b3ff0a000000632b7a4b8000003240ab0c8000001976e83bc000000ce74d1f8000000689dbc990000003502d5258000001adc90310000000d9c71dc70000006e59a3b600000037ea473b4000001c5517a3c000000e5b247310000007462ed5b0000003af8e5e84000001de173c8a000000f23e0f590000007abd85fc8000003e30ad694000001f82a5c86000000ff729822000000816d8afc8000004193b2ba4000002139bb4fa0000010d5868af

private def D23 : Nat := 0x472520000000002867e400000000164f60000000000c1cfa000000000680fa000000000376e00000000001d5992000000000f77fe00000000081f5d0000000004408c8000000002386a8000000001282d90000000009a0ae8000000004ffd8400000000297a9c00000000157b80000000000b1d228000000005be790000000002f752e00000000187c95000000000ca0090000000006814e000000000359862000000001b9523000000000e301900000000074b600000000003bfa58000000001ecf54000000000fd20a00000000081ee240000000042ab98000000002232f7000000001189910000000008fd99c0000000049b9bc0000000025c69d000000001359de0000000009e9140000000005130e400000000299038000000001545dc000000000ae2c1c00000000591c7a000000002d956e00000000175058800000000bec0740000000061878e0000000031dbc500000000197c16800000000d06458000000006a7d2e000000003668c6000000001bcbdd000000000e32e2c0000000074089c000000003b421b000000001e4285800000000f734d4000000007e356200000000406d980000000020e3010000000010c901c00000000890f820000000045f14b0000000023b05e0000000012358bc0000000094a37e000000004bd3870000000026add08000000013ba8a400000000a0fe7400000000521af10000000029deb5000000001559b0c00000000ae2e2e0000000058ce85000000002d4695800000001714c9c00000000bc4132000000005ff59f0000000030e92c8000000018edb9c00000000cb46d6000000006798050000000034ca6a800000001ae67fc00000000db4f4a000000006fbdea0000000038ee78800000001d0137c00000000ec6bb000000000787000000000003d59bf000000001f401e000000000feae260000000081b777000000004210e68000000021a58f0000000011229da000000008b9e09000000004718dd8000000024340b80000000126f31800000000962e02000000004c76de0000000026ee39c000000013d1f6200000000a172490000000052306f0000000029d6e800000000154c57e00000000ad766d00000000584b6e000000002cf10f8000000016dfd8c00000000ba46a9000000005ece0e80000000303fd580000000188e11600000000c7eff30000000065bee38000000033c68fc00000001a58b2a00000000d68004000000006d24e3000000003788c6400000001c4187400000000e605660000000075076e000000003b8a37000000001e4a74e00000000f68f7e000000007d6e52800000003fced78000000020757dc00000001082e9b000000008661d600000000445ad9c000000022c4c2c000000011af401000000008feaba800000004932af00000000253a846000000012ef1f8000000009a1245800000004e5b0b0000000027d925600000001443bdb00000000a4e2488000000053d8e8000000002aa32c0000000015ae62700000000b065270000000059b18bc00000002d9b4480000000173068b00000000bca5e1000000005fea898000000030c4434000000018cb3fd00000000c9b01a000000006689c900000000342126400000001a806c600000000d79024000000006d95890000000037b518a00000001c5189800000000e6530700000000751465400000003b8374200000001e404a600000000f6068c000000007d0d5c000000003f8fc4a0000000204e7b20000000106b94a000000008587d20000000043ddc9c0000000227e02900000001187aad000000008e8b9a0000000048717b2000000024d0e37000000012b5b06000000009820f9800000004d4f0a6000000027493e3000000013f6b9580000000a250afc0000000527ae6a000000029e95270000000154be9800000000ad23fb8000000057f9c0200000002cb380a000000016b675680000000b8a4a4400000005dd08bc00000002faa4c000000001837a3200000000c4dcfe400000006404866000000032d05c6000000019d0cb480000000d1d7f5c00000006a9b3960000000362880400000001b835a280000000dfa11480000000719a7e2000000039b5aed00000001d50d0900000000ee448c00000000790883200000003d7b0a200000001f3ac5180000000fdcf3e0000000080ebcfe0000000417be1900000002142e54800000010e4ec640000000894b4a4000000045bbb420000000236af6d000000011fd183c0000000922e3b200000004a3e332000000025b4d8d000000013266a4800000009b9c54200000004f0744e0000000282285400000001461e2fc0000000a59db4e0000000541b07700000002ab6126800000015b0911c0000000b03af120000000597dd3c00000002d71b448000000171392880000000bb7d17400000005f3440800000003057be50000000188c15000000000c76db5c0000000654325e0000000336aa4f00000001a1b57000000000d416e3600000006bafa0a000000036acff700000001bc2a8ac0000000e1834560000000727f15e

private def D24 : Nat := 0xa248200000000076445

private def DBlock (i : Nat) : Nat :=
  (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then D0 else (if i < 2 then D1 else D2)) else (if i < 4 then D3 else (if i < 5 then D4 else D5))) else (if i < 9 then (if i < 7 then D6 else (if i < 8 then D7 else D8)) else (if i < 10 then D9 else (if i < 11 then D10 else D11)))) else (if i < 18 then (if i < 15 then (if i < 13 then D12 else (if i < 14 then D13 else D14)) else (if i < 16 then D15 else (if i < 17 then D16 else D17))) else (if i < 21 then (if i < 19 then D18 else (if i < 20 then D19 else D20)) else (if i < 23 then (if i < 22 then D21 else D22) else (if i < 24 then D23 else D24)))))

def D (i : Nat) : Nat :=
  (DBlock (i / 256) >>> (57 * (i % 256))) % (2^57)

def base : ℕ := 2^192

/-- Prefix test evaluated on naturals without enumerating a Finset. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_ok {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 i hl

/-- The arithmetic evaluation of the packed natural, starting at i. -/
def stream (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n+1 => f i + B * stream B f (i+1) n

theorem stream_pack (B : ℕ) (f : ℕ → ℕ) (i n : ℕ) :
    stream B f i n = packNat n B (fun j => f (i+j)) := by
  induction n generalizing i with
  | zero => simp [stream, packNat]
  | succ n ih =>
    rw [stream, packNat_succ, ih, add_zero]
    simp only [add_assoc, add_comm 1]

theorem stream_zero (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    stream B f 0 n = packNat n B f := by
  simpa only [zero_add] using stream_pack B f 0 n

theorem stream_sum (f : ℕ → ℕ) (n : ℕ) :
    stream 1 f 0 n = ∑ i ∈ range n, f i := by
  rw [stream_zero]
  simp [packNat]

def referenceNumber : ℕ := stream base (fun i => G i ^ 2) 0 3073

def product : ℕ := referenceNumber ^ 2 * (base+1)

theorem product_eq : product = encoded 3073 base G := by
  rw [product, encoded, referenceNumber, stream_zero]

def goodG (i : ℕ) : Bool := decide (0 < G i ∧ G i ≤ 1000000000000)

def goodD (k : ℕ) : Bool := decide (((product >>> (192*k)) % base) ≤ D k ^ 3)

theorem samples : G 0 = 13842 ∧ G 1536 = 1000000000000 ∧
    G 3072 = 13842 ∧ D 0 = 332353 ∧ D 6145 = 332353 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem checkG : allBelow goodG 3073 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem sumG' : stream 1 G 0 3073 = 639999998868932 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem sumD' : stream 1 D 0 6146 = 95528834825778954356 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem checkD : allBelow goodD 6146 = true := by decide +kernel

theorem sumG : (∑ i ∈ range 3073, G i) = 639999998868932 :=
  (stream_sum G 3073).symm.trans sumG'

theorem sumD : (∑ k ∈ range (2*3073), D k) = 95528834825778954356 :=
  (stream_sum D 6146).symm.trans sumD'

theorem G_bounds {i : ℕ} (h : i < 3073) : 0 < G i ∧ G i ≤ 1000000000000 :=
  of_decide_eq_true (allBelow_ok checkG i h)

theorem noCarry : 3073 * 3073 * 1000000000000 ^ 4 < base := by decide +kernel

theorem cube_bound (k : ℕ) (hk : k ∈ range (2*3073)) :
    (encoded 3073 base G / base ^ k) % base ≤ D k ^ 3 := by
  have hc : ((product >>> (192*k)) % base) ≤ D k ^ 3 :=
    of_decide_eq_true (allBelow_ok checkD k (mem_range.mp hk))
  rw [Nat.shiftRight_eq_div_pow, product_eq, pow_mul] at hc
  exact hc

theorem coefficient :
    1000000 * (∑ k ∈ range (2*3073), D k) ^ 3 ≤
      324761 * 16 * (∑ i ∈ range 3073, G i) ^ 4 := by
  rw [sumD, sumG]
  decide +kernel

/-- All numerical premises of the rational positive-shift bound are
checked here. The geometric design and decreasing autocorrelations are
separate hypotheses. -/
theorem shifts {ι : Type*} {s : Finset ι} {M : ℕ} {Z : ℕ → ℝ}
    (design : Design s M 3073 Z (fun i => G i) 639999998868932)
    (hZ : ∀ i : ℕ, 0 ≤ Z i)
    (hdec : ∀ n < M, corr M Z (n+1) ≤ corr M Z n) :
    (∑ n ∈ range M, corr M Z (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * normMass M Z ^ 4 := by
  have hd : Design s M 3073 Z (fun i => G i) (↑(∑ i ∈ range 3073, G i)) := by
    rw [sumG]
    exact design
  exact shifts_of_packed G D hd hZ hdec (fun _ hi => (G_bounds hi).2) noCarry
    (by rw [sumG]; decide) cube_bound coefficient

end Peng.Ramps.Concrete

-- Young.lean
/-!
The geometric construction is isolated from the arithmetic verification.
Only strictly positive, contiguous, nonempty targets require a design.
-/
noncomputable section
namespace Peng.Cert
open Finset Function OMA.S_arxiv_2606_27606

def TransportDesigns : Prop :=
  ∀ (M : ℕ) (Z : ℕ → ℝ), 0 < M → (∀ i < M, 0 < Z i) →
    ∃ (ι : Type) (s : Finset ι),
      Nonempty (Ramps.Design s M 3073 Z (fun i => Ramps.Concrete.G i) 639999998868932)

lemma center_support {V : ℤ → ℝ} (hf : HasFiniteSupport V)
    (hn : ∀ i, 0 ≤ V i) (ha : Antitone (V ∘ centerSite)) :
    ∃ (l : ℤ) (M : ℕ), support V ⊆ ↑(interval l M) ∧ ∀ i < M, 0 < vec V l i := by
  classical
  have hex : ∃ n : ℕ, V (centerSite n) = 0 := by
    obtain ⟨i,hi⟩ := Set.Finite.exists_notMem hf
    exact ⟨centerRank i,by rw [centerSite_rank];simpa [mem_support] using hi⟩
  let M := Nat.find hex
  have hif (i : ℤ) : i ∈ support V ↔ centerRank i < M := by
    constructor
    · intro hi
      by_contra! h
      have hh := ha h
      simp only [comp_apply, centerSite_rank] at hh
      have hz : V (centerSite M) = 0 := Nat.find_spec hex
      exact hi (le_antisymm (hh.trans_eq hz) (hn i))
    · intro hi hz
      have he : V (centerSite (centerRank i)) = 0 := by rw [centerSite_rank];exact hz
      exact not_le_of_gt hi (Nat.find_min' hex he)
  let l := -(((M-1)/2 : ℕ) : ℤ)
  have he (i : ℤ) : i ∈ support V ↔ i ∈ interval l M := by
    rw [hif,interval_mem]
    unfold centerRank l
    split <;> omega
  refine ⟨l,M,fun i hi => (he i).mp hi, ?_⟩
  intro i hi
  exact lt_of_le_of_ne (hn _) ((mem_support.mp ((he (l+i)).mpr
    (interval_mem.mpr (by omega)))).symm)

lemma transport_young (designs : TransportDesigns) : PositiveYoung := by
  intro Z hZ hn S hs
  obtain ⟨V,hV,hv,horder,hdec,_,hm,h0,hcmp⟩ := exists_rearrangement hZ hn
  obtain ⟨l,M,hsub,hpos⟩ := center_support hV hv horder
  rw [hm, ← vec_mass hsub]
  refine (autocorr_positive_cube_le hn hv h0 hcmp S hs).trans
    ((vec_prefix_le hsub hv S.card).trans ?_)
  rcases Nat.eq_zero_or_pos M with rfl|hp
  · simp [Ramps.normMass]
  obtain ⟨ι,s,⟨d⟩⟩ := designs M (vec V l) hp hpos
  refine Ramps.Concrete.shifts d (fun i => hv _) ?_
  intro n _
  rw [vec_corr hsub,vec_corr hsub]
  exact hdec (Nat.le_succ n)

end Peng.Cert
end

-- AreaDesign.lean
/-! Build the finite transport design from strip areas. -/
noncomputable section
namespace Peng.Ramps

open Finset
abbrev Pair := ℕ × ℕ
abbrev Entry := (Pair × Pair) × ℕ
abbrev Area := ℕ → Pair → Pair → ℕ → ℝ

def entries (N M : ℕ) := (cells N ×ˢ cells M) ×ˢ range M

def density (M : ℕ) (Z : ℕ → ℝ) (i : ℕ) :=
  Z i * Real.sqrt (Z i) / normMass M Z

def slope (g p : ℕ → ℝ) (j i : ℕ) := g j / p i

structure Correct (N M : ℕ) (g p : ℕ → ℝ) (F : Area) : Prop where
  nn : ∀ k ∈ range (2*N), ∀ j ∈ cells N, ∀ i ∈ cells M, ∀ n ∈ range M,
    0 ≤ F k j i n
  src : ∀ k ∈ range (2*N), ∀ j ∈ cells N,
    (∑ i ∈ cells M, ∑ n ∈ range M, F k j i n) =
      if j.1+j.2 = k ∨ j.1+j.2+1 = k then (1:ℝ)/2 else 0
  tgt : ∀ i ∈ cells M, ∀ n ∈ range M,
    (∑ k ∈ range (2*N), ∑ j ∈ cells N,
      F k j i n * slope g p j.1 i.1 * slope g p j.2 i.2) =
      halfCell i.1 i.2 n + halfCell i.2 i.1 n
  packed : ∀ k ∈ range (2*N), ∀ n ∈ range M,
    (∑ j ∈ cells N, ∑ i ∈ cells M,
      (slope g p j.1 i.1 + slope g p j.2 i.2) * F k j i n) ≤ 2

def blank : Tile := ⟨0,0,0,0,0,0,0,0,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

lemma mass_pos {M : ℕ} (hm : 0 < M) {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) :
    0 < normMass M Z :=
  sum_pos (fun i hi => mul_pos (hz i (mem_range.mp hi))
    (Real.sqrt_pos.mpr (hz i (mem_range.mp hi)))) (nonempty_range_iff.mpr hm.ne')

lemma density_pos {M : ℕ} (hm : 0 < M) {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) :
    ∀ i < M, 0 < density M Z i :=
  fun i hi => div_pos (mul_pos (hz i hi) (Real.sqrt_pos.mpr (hz i hi))) (mass_pos hm hz)

lemma density_sum {M : ℕ} (hm : 0 < M) {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) :
    ∑ i ∈ range M, density M Z i = 1 := by
  unfold density
  rw [← sum_div]
  exact div_self (mass_pos hm hz).ne'

lemma corr_nn {M : ℕ} {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) (n : ℕ) :
    0 ≤ corr M Z n := by
  refine sum_nonneg fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  split
  · exact mul_nonneg (hz _ (mem_range.mp h₁)).le (hz _ (mem_range.mp h₂)).le
  · exact le_rfl

variable {N M : ℕ} {G Z : ℕ → ℝ} {Q : ℝ} {F : Area}

def buildTile (hm : 0 < M) (hz : ∀ i < M, 0 < Z i)
    (hg : ∀ j < N, 0 < G j / Q)
    (hc : Correct N M (fun j => G j / Q) (density M Z) F) (k : ℕ) (e : Entry) : Tile :=
  if h : k ∈ range (2*N) ∧ e ∈ entries N M then by
    have hk := h.1
    have hh := mem_product.mp h.2
    have hn := hh.2
    have hj := (mem_product.mp hh.1).1
    have hi := (mem_product.mp hh.1).2
    have hj1 := (mem_product.mp hj).1
    have hj2 := (mem_product.mp hj).2
    have hi1 := (mem_product.mp hi).1
    have hi2 := (mem_product.mp hi).2
    let j := e.1.1
    let i := e.1.2
    exact ⟨F k j i e.2, slope (fun r => G r / Q) (density M Z) j.1 i.1,
      slope (fun r => G r / Q) (density M Z) j.2 i.2, G j.1/Q, G j.2/Q, Z i.1, Z i.2,
      corr M Z (e.2+1), hc.nn k hk _ hj _ hi _ hn,
      (div_pos (hg _ (mem_range.mp hj1)) (density_pos hm hz _ (mem_range.mp hi1))).le,
      (div_pos (hg _ (mem_range.mp hj2)) (density_pos hm hz _ (mem_range.mp hi2))).le,
      (hz _ (mem_range.mp hi1)).le,(hz _ (mem_range.mp hi2)).le,corr_nn hz _⟩
  else blank

def makeDesign (hm : 0 < M) (hz : ∀ i < M, 0 < Z i)
    (hg : ∀ j < N, 0 < G j / Q)
    (hc : Correct N M (fun j => G j / Q) (density M Z) F) :
    Design (entries N M) M N Z G Q where
  w := buildTile hm hz hg hc
  src e := e.1.1
  tag e := (e.1.2,e.2)
  hsrc _ he := (mem_product.mp (mem_product.mp he).1).1
  htag _ he := mem_product.mpr ⟨(mem_product.mp (mem_product.mp he).1).2,
    (mem_product.mp he).2⟩
  source k hk e he := by rw [buildTile,dif_pos ⟨hk,he⟩];exact ⟨rfl,rfl⟩
  target k hk e he := by rw [buildTile,dif_pos ⟨hk,he⟩];exact ⟨rfl,rfl,rfl⟩
  carries k hk e he := by
    have hi := (mem_product.mp (mem_product.mp he).1).2
    have h1 := (density_pos hm hz _ (mem_range.mp (mem_product.mp hi).1)).ne'
    have h2 := (density_pos hm hz _ (mem_range.mp (mem_product.mp hi).2)).ne'
    apply carries_of_slopes (mass_pos hm hz)
    · rw [buildTile,dif_pos ⟨hk,he⟩]
      exact (div_mul_cancel₀ _ h1).symm
    · rw [buildTile,dif_pos ⟨hk,he⟩]
      exact (div_mul_cancel₀ _ h2).symm
  sourceAreas k hk p hp := by
    have he : (∑ e ∈ (entries N M).filter (fun e => e.1.1 = p),
        (buildTile hm hz hg hc k e).area) =
        ∑ e ∈ (entries N M).filter (fun e => e.1.1 = p), F k e.1.1 e.1.2 e.2 := by
      refine sum_congr rfl fun e he => ?_
      rw [buildTile,dif_pos ⟨hk,(mem_filter.mp he).1⟩]
    rw [he, sum_filter, entries, sum_product, sum_product]
    simpa only [← ite_sum_zero,sum_ite_eq',hp,if_true] using hc.src k hk p hp
  targetAreas p hp := by
    obtain ⟨hi,hn⟩ := mem_product.mp hp
    rw [← hc.tgt p.1 hi p.2 hn]
    refine sum_congr rfl fun k hk => ?_
    let f := fun e : Entry => F k e.1.1 e.1.2 e.2 *
      slope (fun r => G r / Q) (density M Z) e.1.1.1 e.1.2.1 *
      slope (fun r => G r / Q) (density M Z) e.1.1.2 e.1.2.2
    have he (e : Entry) (he : e ∈ entries N M) :
        mass (buildTile hm hz hg hc k e) = f e := by
      rw [buildTile,dif_pos ⟨hk,he⟩];rfl
    rw [sum_congr rfl (fun e he' => he e (mem_filter.mp he').1),
      sum_filter,entries,sum_product,sum_product]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem _ hi]
    · rw [sum_eq_single_of_mem _ hn]
      · simp
      · intro i _ h
        exact if_neg (fun e => h (congrArg Prod.snd e))
    · intro i _ h
      exact sum_eq_zero fun n _ => if_neg (fun e => h (congrArg Prod.fst e))
  packing k hk n hn := by
    let f := fun e : Entry => (slope (fun r => G r / Q) (density M Z) e.1.1.1 e.1.2.1 +
      slope (fun r => G r / Q) (density M Z) e.1.1.2 e.1.2.2) * F k e.1.1 e.1.2 e.2
    have he (e : Entry) (he : e ∈ entries N M) :
        ((buildTile hm hz hg hc k e).slope₁ + (buildTile hm hz hg hc k e).slope₂) *
        (buildTile hm hz hg hc k e).area = f e := by
      rw [buildTile,dif_pos ⟨hk,he⟩]
    rw [sum_congr rfl (fun e he' => he e (mem_filter.mp he').1),
      sum_filter,entries,sum_product,sum_product]
    have hmem := mem_range.mpr hn
    simp only [sum_ite_eq',hmem,if_true]
    exact hc.packed k hk n hmem

end Peng.Ramps
end

-- Quantile.lean
/-!
# Finite quantile pieces

A source cell j carries constant density g j. The target cell i carries
constant density p i. In cumulative mass coordinates the two cells are
intervals. Cutting the source at the target breakpoints and conversely
therefore gives two descriptions of the same mass.
-/

noncomputable section
namespace Peng.Ramps
open Finset

/-- Mass strictly before index n. -/
def cum (g : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, g j

def clamp01 (t : ℝ) := min 1 (max 0 t)

/-- Source coordinate of the i-th target breakpoint, clipped to cell j. -/
def X (g p : ℕ → ℝ) (j i : ℕ) : ℝ :=
  j + clamp01 ((cum p i - cum g j) / g j)

/-- Target coordinate of the j-th source breakpoint, clipped to cell i.
All endpoint and monotonicity results for X apply with g and p exchanged. -/
abbrev Y (g p : ℕ → ℝ) (i j : ℕ) := X p g i j

variable {g p : ℕ → ℝ} {N M j k i h : ℕ}

@[simp] theorem cum_zero (g : ℕ → ℝ) : cum g 0 = 0 := by simp [cum]

theorem cum_succ (g : ℕ → ℝ) (j : ℕ) : cum g (j+1) = cum g j + g j :=
  sum_range_succ _ _

theorem cum_mono (hg : ∀ r < N, 0 < g r) (hjk : j ≤ k) (hk : k ≤ N) :
    cum g j ≤ cum g k :=
  sum_le_sum_of_subset_of_nonneg (range_mono hjk)
    fun r hr _ => (hg r ((mem_range.mp hr).trans_le hk)).le

theorem clamp01_monotone : Monotone clamp01 :=
  fun _ _ hab => min_le_min le_rfl (max_le_max le_rfl hab)

private theorem clamp01_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  rw [clamp01, max_eq_left ht, min_eq_right zero_le_one]

private theorem clamp01_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 :=
  min_eq_left (ht.trans (le_max_right _ _))

theorem X_bounds (g p : ℕ → ℝ) (j i : ℕ) :
    (j : ℝ) ≤ X g p j i ∧ X g p j i ≤ (j : ℝ) + 1 := by
  unfold X clamp01
  exact ⟨le_add_of_nonneg_right (le_min zero_le_one (le_max_left _ _)),
    add_le_add_right (min_le_left _ _) _⟩

private theorem X_of_le (hj : 0 < g j) (hle : cum p i ≤ cum g j) :
    X g p j i = (j : ℝ) := by
  rw [X, clamp01_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hj.le), add_zero]

private theorem X_of_ge (hj : 0 < g j) (hge : cum g (j+1) ≤ cum p i) :
    X g p j i = (j : ℝ) + 1 := by
  rw [cum_succ] at hge
  rw [X, clamp01_one ((le_div_iff₀ hj).mpr (by linarith))]

/-- The first cut is the left endpoint of the cell. -/
theorem X_zero (p : ℕ → ℝ) (hg : ∀ r < N, 0 < g r) (hj : j < N) :
    X g p j 0 = (j : ℝ) := by
  apply X_of_le (hg j hj)
  rw [cum_zero, ← cum_zero g]
  exact cum_mono hg (Nat.zero_le _) hj.le

/-- Equal total masses suffice to put the last cut at the right endpoint. -/
theorem X_last (hg : ∀ r < N, 0 < g r) (hj : j < N)
    (htotal : cum g N = cum p M) : X g p j M = (j : ℝ) + 1 :=
  X_of_ge (hg j hj) ((cum_mono hg (Nat.succ_le_of_lt hj) le_rfl).trans_eq htotal)

theorem X_end (hg : ∀ r < N, 0 < g r) (hj : j < N)
    (hg₁ : ∑ r ∈ range N, g r = 1) (hp₁ : ∑ r ∈ range M, p r = 1) :
    X g p j M = (j : ℝ) + 1 :=
  X_last hg hj (hg₁.trans hp₁.symm)

/-- Cuts are ordered up to and including the last target breakpoint. -/
theorem X_mono (hj : 0 < g j) (hp : ∀ r < M, 0 < p r) (hih : i ≤ h) (hh : h ≤ M) :
    X g p j i ≤ X g p j h := by
  unfold X
  exact add_le_add le_rfl (clamp01_monotone (div_le_div_of_nonneg_right
    (sub_le_sub (cum_mono hp hih hh) le_rfl) hj.le))

/-- For globally nonnegative target masses, monotonicity also holds outside
the chosen finite range. -/
theorem X_monotone (hj : 0 < g j) (hp : ∀ r, 0 ≤ p r) : Monotone (X g p j) := by
  intro i h hih
  have hcum : cum p i ≤ cum p h :=
    sum_le_sum_of_subset_of_nonneg (range_mono hih) (fun r _ _ => hp r)
  exact add_le_add le_rfl (clamp01_monotone (div_le_div_of_nonneg_right
    (sub_le_sub hcum le_rfl) hj.le))

/-- The mass cut off before t is the difference of two clipped prefixes. -/
private theorem clamp01_mass (s t d : ℝ) (hd : 0 < d) :
    d * clamp01 ((t-s)/d) = min (s+d) t - min s t := by
  rcases le_total t s with h | h
  · rw [clamp01_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le),
      min_eq_right (by linarith : t ≤ s+d), min_eq_right h]
    ring
  rw [min_eq_left h]
  rcases le_total (s+d) t with h' | h'
  · rw [clamp01_one ((le_div_iff₀ hd).mpr (by linarith)), min_eq_left h']
    ring
  · have h₀ : 0 ≤ (t-s)/d := div_nonneg (sub_nonneg.mpr h) hd.le
    have h₁ : (t-s)/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    rw [clamp01, max_eq_right h₀, min_eq_right h₁, min_eq_right h']
    field_simp

theorem X_mass (hj : 0 < g j) (p : ℕ → ℝ) (i : ℕ) :
    g j * (X g p j i - j) =
      min (cum g (j+1)) (cum p i) - min (cum g j) (cum p i) := by
  rw [X, add_sub_cancel_left, cum_succ]
  exact clamp01_mass _ _ _ hj

/-- The two corresponding pieces have identical mass, including empty pieces. -/
theorem quantile_mass (hj : 0 < g j) (hi : 0 < p i) :
    g j * (X g p j (i+1) - X g p j i) =
      p i * (Y g p i (j+1) - Y g p i j) := by
  calc
    _ = g j * (X g p j (i+1) - j) - g j * (X g p j i - j) := by ring
    _ = p i * (Y g p i (j+1) - i) - p i * (Y g p i j - i) := by
      unfold Y
      rw [X_mass hj, X_mass hj, X_mass hi, X_mass hi]
      simp only [min_comm]
      ring
    _ = _ := by ring

theorem quantile_nonempty_iff (hj : 0 < g j) (hi : 0 < p i) :
    X g p j i < X g p j (i+1) ↔ Y g p i j < Y g p i (j+1) := by
  rw [← sub_pos, ← sub_pos (a := Y g p i (j+1)),
    ← mul_pos_iff_of_pos_left hj, quantile_mass hj hi, mul_pos_iff_of_pos_left hi]

/-- Intercept for the affine map with slope g j / p i. -/
def quantileOffset (g p : ℕ → ℝ) (j i : ℕ) :=
  Y g p i j - g j / p i * X g p j i

theorem quantile_affine (hj : 0 < g j) (hi : 0 < p i) :
    affine (g j / p i) (quantileOffset g p j i) (X g p j i) = Y g p i j ∧
    affine (g j / p i) (quantileOffset g p j i) (X g p j (i+1)) = Y g p i (j+1) := by
  have he : g j / p i * (X g p j (i+1) - X g p j i) = Y g p i (j+1) - Y g p i j := by
    rw [div_mul_eq_mul_div, div_eq_iff hi.ne', quantile_mass hj hi, mul_comm]
  unfold affine quantileOffset
  constructor
  · ring
  · linarith only [he]

/-- A nonempty piece belongs to cells with overlapping mass intervals. -/
theorem quantile_overlap (hj : 0 < g j) (hne : X g p j i < X g p j (i+1)) :
    cum p i < cum g (j+1) ∧ cum g j < cum p (i+1) := by
  constructor
  · by_contra! h
    rw [X_of_ge hj h] at hne
    exact hne.not_ge (X_bounds _ _ _ _).2
  · by_contra! h
    rw [X_of_le hj h] at hne
    exact hne.not_ge (X_bounds _ _ _ _).1

private theorem X_cells_le (g p : ℕ → ℝ) (hjk : j < k) (i h : ℕ) :
    X g p j i ≤ X g p k h := by
  have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hjk)
  exact (X_bounds _ _ _ _).2.trans (hcast.trans (X_bounds _ _ _ _).1)

/-- Nonempty source pieces in left-to-right order have images in that same order. -/
theorem Y_ordered (hg : ∀ r < N, 0 < g r) (hp : ∀ r < M, 0 < p r)
    (hj : j < N) (hk : k < N) (hi : i < M) (hh : h < M)
    (hne : X g p j i < X g p j (i+1)) (hne' : X g p k h < X g p k (h+1))
    (hord : X g p j (i+1) ≤ X g p k h) :
    Y g p i (j+1) ≤ Y g p h k := by
  have hjk : j ≤ k := by
    by_contra! hkj
    exact (hne.trans_le hord).not_ge (X_cells_le _ _ hkj _ _)
  rcases hjk.eq_or_lt with he | hlt
  · subst k
    have hih : i < h := by
      by_contra! hhi
      exact (hne.trans_le hord).not_ge (X_mono (hg j hj) hp hhi hi.le)
    exact X_cells_le _ _ hih _ _
  have hih : i ≤ h := by
    by_contra! hhi
    have h₁ := cum_mono hp (Nat.succ_le_of_lt hhi) hi.le
    have h₂ := (quantile_overlap (hg j hj) hne).1
    have h₃ := cum_mono hg (Nat.succ_le_of_lt hlt) hk.le
    have h₄ := (quantile_overlap (hg k hk) hne').2
    exact (h₁.trans_lt (h₂.trans_le h₃)).not_ge h₄.le
  rcases hih.eq_or_lt with he | hlt'
  · subst h
    exact X_mono (hp i hi) hg (Nat.succ_le_of_lt hlt) hk.le
  · exact X_cells_le _ _ hlt' _ _

/-- Distinct nonempty pieces have disjoint interiors on both axes, with the
same choice of order. Adjacent endpoints may coincide. -/
theorem quantile_disjoint (hg : ∀ r < N, 0 < g r) (hp : ∀ r < M, 0 < p r)
    (hj : j < N) (hk : k < N) (hi : i < M) (hh : h < M)
    (hne : X g p j i < X g p j (i+1)) (hne' : X g p k h < X g p k (h+1))
    (hd : (j,i) ≠ (k,h)) :
    (X g p j (i+1) ≤ X g p k h ∧ Y g p i (j+1) ≤ Y g p h k) ∨
    (X g p k (h+1) ≤ X g p j i ∧ Y g p h (k+1) ≤ Y g p i j) := by
  have ho : X g p j (i+1) ≤ X g p k h ∨ X g p k (h+1) ≤ X g p j i := by
    rcases lt_trichotomy j k with hlt | he | hgt
    · exact Or.inl (X_cells_le _ _ hlt _ _)
    · subst k
      rcases lt_trichotomy i h with hlt | he | hgt
      · exact Or.inl (X_mono (hg j hj) hp (Nat.succ_le_of_lt hlt) hh.le)
      · exact (hd (by rw [he])).elim
      · exact Or.inr (X_mono (hg j hj) hp (Nat.succ_le_of_lt hgt) hi.le)
    · exact Or.inr (X_cells_le _ _ hgt _ _)
  rcases ho with h₁ | h₂
  · exact Or.inl ⟨h₁, Y_ordered hg hp hj hk hi hh hne hne' h₁⟩
  · exact Or.inr ⟨h₂, Y_ordered hg hp hk hj hh hi hne' hne h₂⟩

end Peng.Ramps
end

-- SlicePack.lean
/-!
# Packing a slice of the transport rectangles

On x + y = s the separation of the two affine images decreases at rate
a + b. Each nonempty slice therefore contributes its length times a + b
to the occupied part of the target bin [n, n+1]. The argument compares
the maps on individual pieces, allowing jumps between adjacent pieces.
-/

noncomputable section

namespace Peng.Ramps

open Finset

/-- Length in the x coordinate of a rectangle slice whose target
separation lies in [n, n+1]. -/
def pieceSlice (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min (min x₁ (s-y₀)) ((b*s+v-u-n)/(a+b)) -
    max (max x₀ (s-y₁)) ((b*s+v-u-(n+1))/(a+b)))

theorem pieceSlice_nonneg (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :
    0 ≤ pieceSlice a b u v n x₀ x₁ y₀ y₁ s :=
  le_max_left _ _

namespace SlicePack

variable {ι : Type*} {p : Finset ι} {lo hi A U : ι → ℝ}

/-- A positive length subinterval of the indicated source piece. -/
structure Cut (p : Finset ι) (lo hi : ι → ℝ) (i : ι) (x y : ℝ) : Prop where
  mem : i ∈ p
  lower : lo i ≤ x
  pos : x < y
  upper : y ≤ hi i

theorem Cut.active {i : ι} {x y : ℝ} (c : Cut p lo hi i x y) :
    lo i < hi i :=
  (c.lower.trans_lt c.pos).trans_le c.upper

/-- Nondegenerate pieces are ordered in both source and target. -/
def Ordered (p : Finset ι) (lo hi A U : ι → ℝ) : Prop :=
  ∀ i ∈ p, lo i < hi i → ∀ j ∈ p, lo j < hi j → i ≠ j →
    (hi i ≤ lo j ∧ affine (A i) (U i) (hi i) ≤ affine (A j) (U j) (lo j)) ∨
    (hi j ≤ lo i ∧ affine (A j) (U j) (hi j) ≤ affine (A i) (U i) (lo i))

theorem Cut.separate (ho : Ordered p lo hi A U)
    {i j : ι} {x y z t : ℝ} (c : Cut p lo hi i x y) (d : Cut p lo hi j z t)
    (hne : i ≠ j) : y ≤ z ∨ t ≤ x := by
  rcases ho i c.mem c.active j d.mem d.active hne with h | h
  · exact Or.inl (c.upper.trans (h.1.trans d.lower))
  · exact Or.inr (d.upper.trans (h.1.trans c.lower))

/-- Transport the order of two subintervals, including contact at endpoints. -/
theorem Cut.transport (hA : ∀ i ∈ p, 0 < A i) (ho : Ordered p lo hi A U)
    {i j : ι} {x y z t : ℝ} (c : Cut p lo hi i x y) (d : Cut p lo hi j z t)
    (hyz : y ≤ z) : affine (A i) (U i) y ≤ affine (A j) (U j) z := by
  have mono (k : ι) (hk : k ∈ p) : Monotone (affine (A k) (U k)) :=
    fun _ _ hab => add_le_add_left (mul_le_mul_of_nonneg_left hab (hA k hk).le) _
  by_cases hij : i = j
  · subst j
    exact mono i c.mem hyz
  rcases ho i c.mem c.active j d.mem d.active hij with h | h
  · exact (mono i c.mem c.upper).trans (h.2.trans (mono j d.mem d.lower))
  · exact False.elim ((not_lt_of_ge hyz)
      (d.pos.trans_le (d.upper.trans (h.1.trans (c.lower.trans c.pos.le)))))

/-- The subintervals on both axes encode the same range of x on x+y=s. -/
structure Pair (p : Finset ι) (lo hi : ι → ℝ) (q : ι × ι) (s x y : ℝ) : Prop where
  first : Cut p lo hi q.1 x y
  second : Cut p lo hi q.2 (s-y) (s-x)

def delta (A U : ι → ℝ) (s : ℝ) (q : ι × ι) (x : ℝ) :=
  affine (A q.2) (U q.2) (s-x) - affine (A q.1) (U q.1) x

theorem delta_width (A U : ι → ℝ) (s : ℝ) (q : ι × ι) (x y : ℝ) :
    delta A U s q x - delta A U s q y = (A q.1 + A q.2) * (y-x) := by
  unfold delta affine
  ring

variable {q r : ι × ι} {s x y z t : ℝ}

theorem Pair.separate (ho : Ordered p lo hi A U)
    (c : Pair p lo hi q s x y) (d : Pair p lo hi r s z t)
    (hne : q ≠ r) : y ≤ z ∨ t ≤ x := by
  by_cases h : q.1 = r.1
  · have h' : q.2 ≠ r.2 := fun he => hne (Prod.ext h he)
    rcases c.second.separate ho d.second h' with hs | hs
    · exact Or.inr (by linarith only [hs])
    · exact Or.inl (by linarith only [hs])
  · exact c.first.separate ho d.first h

theorem Pair.reverse (hA : ∀ i ∈ p, 0 < A i) (ho : Ordered p lo hi A U)
    (c : Pair p lo hi q s x y) (d : Pair p lo hi r s z t)
    (hyz : y ≤ z) : delta A U s r z ≤ delta A U s q y :=
  sub_le_sub (d.second.transport hA ho c.second (sub_le_sub_left hyz s))
    (c.first.transport hA ho d.first hyz)

/-- Left endpoint in the x coordinate, before discarding empty slices. -/
def left (lo hi A U : ι → ℝ) (n s : ℝ) (q : ι × ι) :=
  max (max (lo q.1) (s - hi q.2))
    ((A q.2 * s + U q.2 - U q.1 - (n+1)) / (A q.1 + A q.2))

/-- Right endpoint in the x coordinate, before discarding empty slices. -/
def right (lo hi A U : ι → ℝ) (n s : ℝ) (q : ι × ι) :=
  min (min (hi q.1) (s - lo q.2))
    ((A q.2 * s + U q.2 - U q.1 - n) / (A q.1 + A q.2))

variable {n : ℝ}

theorem active_pair (hq : q ∈ p ×ˢ p)
    (h : left lo hi A U n s q < right lo hi A U n s q) :
    Pair p lo hi q s (left lo hi A U n s q) (right lo hi A U n s q) := by
  obtain ⟨hi₀,hj₀⟩ := mem_product.mp hq
  have hx : max (lo q.1) (s - hi q.2) ≤ left lo hi A U n s q := le_max_left _ _
  have hy : right lo hi A U n s q ≤ min (hi q.1) (s - lo q.2) := min_le_left _ _
  exact ⟨⟨hi₀, (le_max_left _ _).trans hx, h, hy.trans (min_le_left _ _)⟩,
    ⟨hj₀, by linarith only [hy.trans (min_le_right _ _)], sub_lt_sub_left h s,
      by linarith only [(le_max_right _ _).trans hx]⟩⟩

theorem bin_bounds (hA : ∀ i ∈ p, 0 < A i) (hq : q ∈ p ×ˢ p)
    (h : left lo hi A U n s q < right lo hi A U n s q) :
    n ≤ delta A U s q (right lo hi A U n s q) ∧
    delta A U s q (right lo hi A U n s q) ≤ delta A U s q (left lo hi A U n s q) ∧
    delta A U s q (left lo hi A U n s q) ≤ n+1 := by
  obtain ⟨hi₀,hj₀⟩ := mem_product.mp hq
  have hp := add_pos (hA _ hi₀) (hA _ hj₀)
  have hl : (A q.2 * s + U q.2 - U q.1 - (n+1)) / (A q.1 + A q.2) ≤
      left lo hi A U n s q := le_max_right _ _
  have hr : right lo hi A U n s q ≤
      (A q.2 * s + U q.2 - U q.1 - n) / (A q.1 + A q.2) := min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold delta affine
    linarith only [(le_div_iff₀ hp).mp hr]
  · rw [← sub_nonneg, delta_width]
    exact mul_nonneg hp.le (sub_nonneg.mpr h.le)
  · unfold delta affine
    linarith only [(div_le_iff₀ hp).mp hl]

theorem packing (hA : ∀ i ∈ p, 0 < A i) (ho : Ordered p lo hi A U) (n s : ℝ) :
    (∑ q ∈ p ×ˢ p, (A q.1 + A q.2) *
      ramp (right lo hi A U n s q - left lo hi A U n s q)) ≤ 1 := by
  let X := left lo hi A U n s
  let Y := right lo hi A U n s
  let active := (p ×ˢ p).filter fun q => X q < Y q
  have hpair (q : ι × ι) (hq : q ∈ active) : Pair p lo hi q s (X q) (Y q) :=
    active_pair (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have H := pack active (fun q => delta A U s q (Y q)) (fun q => delta A U s q (X q))
    (show n ≤ n+1 by linarith)
    (fun q hq => bin_bounds hA (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    (by
      intro q hq r hr hne
      rcases (hpair q hq).separate ho (hpair r hr) hne with h | h
      · exact Or.inr ((hpair q hq).reverse hA ho (hpair r hr) h)
      · exact Or.inl ((hpair r hr).reverse hA ho (hpair q hq) h))
  refine le_trans (le_of_eq ?_) (H.trans_eq (by ring))
  unfold active
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  change (A q.1 + A q.2) * max 0 (Y q - X q) = _
  split
  · rename_i h
    rw [max_eq_right (sub_nonneg.mpr h.le), delta_width]
  · rename_i h
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]

end SlicePack

/-- The images of all active rectangle slices fit in a single separation bin.
The pair order is required only for pieces of positive source length.
The result holds for every real bin origin and every real slice level. -/
theorem pieceSlice_packing {ι : Type*} (p : Finset ι) (lo hi A U : ι → ℝ)
    (hA : ∀ i ∈ p, 0 < A i) (_hspan : ∀ i ∈ p, lo i ≤ hi i)
    (ho : ∀ i ∈ p, lo i < hi i → ∀ j ∈ p, lo j < hi j → i ≠ j →
      (hi i ≤ lo j ∧ affine (A i) (U i) (hi i) ≤ affine (A j) (U j) (lo j)) ∨
      (hi j ≤ lo i ∧ affine (A j) (U j) (hi j) ≤ affine (A i) (U i) (lo i)))
    (n s : ℝ) :
    (∑ i ∈ p, ∑ j ∈ p, (A i + A j) *
      pieceSlice (A i) (A j) (U i) (U j) n (lo i) (hi i) (lo j) (hi j) s) ≤ 1 := by
  have H := SlicePack.packing (lo := lo) (hi := hi) (U := U) hA ho n s
  rw [sum_product] at H
  exact H

/-- Use one copy of the estimate for each sign of the separation. -/
theorem pieceSlice_packing_signed {ι : Type*} (p : Finset ι) (lo hi A U : ι → ℝ)
    (hA : ∀ i ∈ p, 0 < A i) (hspan : ∀ i ∈ p, lo i ≤ hi i)
    (ho : ∀ i ∈ p, lo i < hi i → ∀ j ∈ p, lo j < hi j → i ≠ j →
      (hi i ≤ lo j ∧ affine (A i) (U i) (hi i) ≤ affine (A j) (U j) (lo j)) ∨
      (hi j ≤ lo i ∧ affine (A j) (U j) (hi j) ≤ affine (A i) (U i) (lo i)))
    (n s : ℝ) :
    (∑ i ∈ p, ∑ j ∈ p, (A i + A j) *
      (pieceSlice (A i) (A j) (U i) (U j) n (lo i) (hi i) (lo j) (hi j) s +
       pieceSlice (A i) (A j) (U i) (U j) (-n-1) (lo i) (hi i) (lo j) (hi j) s)) ≤ 2 := by
  simp only [mul_add, sum_add_distrib]
  exact (add_le_add (pieceSlice_packing p lo hi A U hA hspan ho n s)
    (pieceSlice_packing p lo hi A U hA hspan ho (-n-1) s)).trans_eq (by norm_num)

end Peng.Ramps
end

-- Bin.lean
noncomputable section
namespace Peng.Ramps
open Finset
open scoped Interval

/-- The threshold at which the target difference on x+y=s equals n. -/
def cut (a b u v n s : ℝ) := (b*s+v-u-n)/(a+b)

/-- Length left in a rectangular slice by one target separation threshold. -/
def aboveSlice (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min (min x₁ (s-y₀)) (cut a b u v n s) - max x₀ (s-y₁))

/-- The length of the portion with target separation between n and n+1. -/
def slice (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min (min x₁ (s-y₀)) ((b*s+v-u-n)/(a+b)) -
    max (max x₀ (s-y₁)) ((b*s+v-u-(n+1))/(a+b)))

theorem slice_continuous (a b u v n x₀ x₁ y₀ y₁ : ℝ) :
    Continuous (slice a b u v n x₀ x₁ y₀ y₁) := by
  unfold slice ramp
  fun_prop

theorem slice_zero {a b u v n x₀ x₁ y₀ y₁ s : ℝ} (h : x₁+y₁ ≤ s) :
    slice a b u v n x₀ x₁ y₀ y₁ s = 0 := by
  unfold slice ramp
  apply max_eq_left
  apply sub_nonpos.mpr
  exact le_trans (min_le_of_left_le (min_le_left _ _))
    (le_trans (show x₁ ≤ s-y₁ by linarith) (le_max_of_le_left (le_max_right _ _)))

private theorem clip₁ {x y : ℝ} (h : x ≤ y) (t : ℝ) :
    ramp (t-x) - ramp (t-y) = ramp (min y t - x) := by
  unfold ramp
  rcases le_total y t with he|he
  · rw [min_eq_left he, max_eq_right (sub_nonneg.mpr (h.trans he)),
        max_eq_right (sub_nonneg.mpr he), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right he, max_eq_left (sub_nonpos.mpr he), sub_zero]

private theorem clip₂ {d c : ℝ} (h : d ≤ c) (x L : ℝ) :
    ramp (min x c - L) - ramp (min x d - L) = ramp (min x c - max L d) := by
  unfold ramp
  rcases le_total d x with hd|hd
  · rw [min_eq_right hd]
    rcases le_total L d with hl|hl
    · have h₀ := le_min hd h
      rw [max_eq_right hl, max_eq_right (sub_nonneg.mpr (hl.trans h₀)),
        max_eq_right (sub_nonneg.mpr hl), max_eq_right (sub_nonneg.mpr h₀)]
      ring
    · rw [max_eq_left hl, max_eq_left (sub_nonpos.mpr hl), sub_zero]
  · rw [min_eq_left (hd.trans h), min_eq_left hd, sub_self,
      max_eq_left (sub_nonpos.mpr (hd.trans (le_max_right L d)))]

theorem slice_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v n x₀ x₁ y₀ y₁ s : ℝ) :
    slice a b u v n x₀ x₁ y₀ y₁ s =
      aboveSlice a b u v n x₀ x₁ y₀ y₁ s -
      aboveSlice a b u v (n+1) x₀ x₁ y₀ y₁ s := by
  have hc : cut a b u v (n+1) s ≤ cut a b u v n s :=
    div_le_div_of_nonneg_right (by linarith) (add_pos ha hb).le
  unfold aboveSlice
  rw [clip₂ hc]
  rfl

private theorem wedge_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v n s x y : ℝ) :
    wedge a b (sep a b u v n x y) (s-x-y) =
      ramp (min (s-y) (cut a b u v n s) - x) := by
  unfold wedge ramp
  rw [← min_sub_sub_right, show s-x-y = s-y-x by ring]
  congr 2
  unfold sep affine cut
  field_simp
  ring

private theorem above_corners {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n s : ℝ) :
    corners (fun x y => wedge a b (sep a b u v n x y) (s-x-y)) x₀ x₁ y₀ y₁ =
      aboveSlice a b u v n x₀ x₁ y₀ y₁ s := by
  unfold corners
  simp only [wedge_eq ha hb]
  rw [sub_add, clip₁ hx, clip₁ hx]
  have h : s-y₁ ≤ s-y₀ := by linarith
  rw [min_comm (s-y₀), min_comm (s-y₁), ← min_assoc, ← min_assoc, clip₂ h]
  unfold aboveSlice
  rw [min_assoc, min_comm (cut _ _ _ _ _ _), ← min_assoc]

private theorem ramp_sq_deriv (x : ℝ) :
    HasDerivAt (fun t => ramp t ^ 2) (2 * ramp x) x := by
  have hp (z : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2*z) z := by
    simpa using (hasDerivAt_id' z).fun_pow 2
  rcases lt_trichotomy x 0 with hn|hz|hp'
  · rw [show ramp x = 0 from max_eq_left hn.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [ramp, max_eq_left (le_of_lt hy)]
  · subst x
    have hl : HasDerivWithinAt (fun t => ramp t ^ 2) (0:ℝ) (Set.Iic 0) 0 := by
      refine (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr ?_ (by simp [ramp])
      intro y hy
      simp [ramp, max_eq_left (show y ≤ 0 from hy)]
    have hr : HasDerivWithinAt (fun t => ramp t ^ 2) (0:ℝ) (Set.Ici 0) 0 := by
      have hh := hp 0
      rw [mul_zero] at hh
      refine hh.hasDerivWithinAt.congr ?_ (by simp [ramp])
      intro y hy
      simp [ramp, max_eq_right (show 0 ≤ y from hy)]
    have h := hl.union hr
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at h
    simpa [ramp] using h
  · rw [show ramp x = x from max_eq_right hp'.le]
    apply (hp x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp'] with y hy
    simp [ramp, max_eq_right (le_of_lt hy)]

private theorem wedge_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (δ q : ℝ) :
    HasDerivAt (wedgeArea a b δ) (wedge a b δ q) q := by
  by_cases hd : 0 ≤ δ
  · have h₀ := (ramp_sq_deriv q).div_const 2
    have hg : HasDerivAt (fun t : ℝ => a*t-δ) a q := by
      simpa using ((hasDerivAt_id' q).const_mul a).sub_const δ
    have h₁ := ((ramp_sq_deriv (a*q-δ)).comp q hg).div_const (2*a*(a+b))
    rw [wedge_pos ha hb hd]
    have h := h₀.fun_sub h₁
    rw [show 2*ramp q / 2 - 2*ramp (a*q-δ)*a / (2*a*(a+b)) =
        ramp q - ramp (a*q-δ) / (a+b) by field_simp] at h
    unfold wedgeArea
    simpa only [ if_pos hd, Function.comp_def] using h
  · have hg : HasDerivAt (fun t : ℝ => b*t+δ) b q := by
      simpa using ((hasDerivAt_id' q).const_mul b).add_const δ
    have h := ((ramp_sq_deriv (b*q+δ)).comp q hg).div_const (2*b*(a+b))
    rw [wedge_neg ha hb (lt_of_not_ge hd).le]
    rw [show 2*ramp (b*q+δ)*b / (2*b*(a+b)) =
        ramp (b*q+δ)/(a+b) by field_simp] at h
    unfold wedgeArea
    simpa only [ if_neg hd, Function.comp_def] using h

private theorem above_deriv {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n s : ℝ) :
    HasDerivAt (fun t => corners (cornerArea a b u v n t) x₀ x₁ y₀ y₁)
      (aboveSlice a b u v n x₀ x₁ y₀ y₁ s) s := by
  have hc (x y : ℝ) : HasDerivAt (fun t => cornerArea a b u v n t x y)
      (wedge a b (sep a b u v n x y) (s-x-y)) s := by
    have hg := ((hasDerivAt_id' s).sub_const x).sub_const y
    simpa only [cornerArea, Function.comp_def, mul_one] using
      (wedge_deriv ha hb (sep a b u v n x y) (s-x-y)).comp s hg
  rw [← above_corners ha hb hx hy]
  exact (((hc x₀ y₀).fun_sub (hc x₁ y₀)).fun_sub (hc x₀ y₁)).fun_add (hc x₁ y₁)

theorem binArea_deriv {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n s : ℝ) :
    HasDerivAt (fun t => binArea a b u v n t x₀ x₁ y₀ y₁)
      (slice a b u v n x₀ x₁ y₀ y₁ s) s := by
  rw [slice_sub ha hb]
  exact (above_deriv ha hb hx hy u v n s).fun_sub (above_deriv ha hb hx hy u v (n+1) s)

/-- The primitive gives the exact area over any strip of source sums. -/
theorem integral_slice {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n P U : ℝ) :
    (∫ s in P..U, slice a b u v n x₀ x₁ y₀ y₁ s) =
      binArea a b u v n U x₀ x₁ y₀ y₁ - binArea a b u v n P x₀ x₁ y₀ y₁ := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => binArea_deriv ha hb hx hy u v n t)
    ((slice_continuous _ _ _ _ _ _ _ _ _).intervalIntegrable _ _)

theorem binArea_zero {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (h₀ : 0 ≤ x₀+y₀) (u v n : ℝ) :
    binArea a b u v n 0 x₀ x₁ y₀ y₁ = 0 := by
  have he (m : ℝ) : corners (cornerArea a b u v m 0) x₀ x₁ y₀ y₁ = 0 := by
    unfold corners cornerArea
    rw [wedgeArea_vanish ha hb (by linarith : 0-x₀-y₀ ≤ 0),
        wedgeArea_vanish ha hb (by linarith : 0-x₁-y₀ ≤ 0),
        wedgeArea_vanish ha hb (by linarith : 0-x₀-y₁ ≤ 0),
        wedgeArea_vanish ha hb (by linarith : 0-x₁-y₁ ≤ 0)]
    ring
  rw [binArea, he, he, sub_zero]

theorem integral_slice_extend {a b u v n x₀ x₁ y₀ y₁ U U' : ℝ}
    (hu : x₁+y₁ ≤ U) (hu' : U ≤ U') :
    (∫ s in (0:ℝ)..U, slice a b u v n x₀ x₁ y₀ y₁ s) =
      ∫ s in (0:ℝ)..U', slice a b u v n x₀ x₁ y₀ y₁ s := by
  have hf := slice_continuous a b u v n x₀ x₁ y₀ y₁
  have he : (∫ s in U..U', slice a b u v n x₀ x₁ y₀ y₁ s) = 0 := by
    rw [← intervalIntegral.integral_zero (a := U) (b := U') (E := ℝ)
      (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu']
    exact fun s hs => slice_zero (hu.trans hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (0:ℝ) U) (hf.intervalIntegrable U U'), he, add_zero]

/-- The area under the clipped slice length, multiplied by the product of
the slopes, is the alternating sum of the four target corner primitives. -/
theorem integral_bin_transport {a b x₀ x₁ y₀ y₁ U : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (h₀ : 0 ≤ x₀+y₀) (hU : x₁+y₁ ≤ U) (u v n : ℝ) :
    a*b*(∫ s in (0:ℝ)..U, slice a b u v n x₀ x₁ y₀ y₁ s) =
      corners (binKernel n) (affine a u x₀) (affine a u x₁)
        (affine b v y₀) (affine b v y₁) := by
  let L := ((a+b)*y₁+v-u-n)/a
  let H := ((a+b)*x₁-v+u+n+1)/b
  let V := max U (max L H)
  have hu : U ≤ V := le_max_left _ _
  have hl : (a+b)*y₁+v-u-n ≤ V*a :=
    (div_le_iff₀ ha).mp (show L ≤ V from le_max_of_le_right (le_max_left _ _))
  have hh : (a+b)*x₁-v+u+n+1 ≤ V*b :=
    (div_le_iff₀ hb).mp (show H ≤ V from le_max_of_le_right (le_max_right _ _))
  rw [integral_slice_extend hU hu, integral_slice ha hb hx hy,
    binArea_zero ha hb hx hy h₀, sub_zero]
  apply bin_transport ha hb
  intro t ht x hxf y hyf
  simp only [mem_insert, mem_singleton] at ht hxf hyf
  have ht₀ : n ≤ t := by rcases ht with rfl|rfl <;> linarith
  have ht₁ : t ≤ n+1 := by rcases ht with rfl|rfl <;> linarith
  have hex : x ≤ x₁ := by rcases hxf with rfl|rfl; exact hx; exact le_rfl
  have hey : y ≤ y₁ := by rcases hyf with rfl|rfl; exact hy; exact le_rfl
  unfold Beyond sep affine
  constructor
  · linarith only [ht₀, hl, mul_le_mul_of_nonneg_left hey (add_pos ha hb).le]
  · linarith only [ht₁, hh, mul_le_mul_of_nonneg_left hex (add_pos ha hb).le]

/-- The unclipped source slice. -/
def rawSlice (x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min x₁ (s-y₀) - max x₀ (s-y₁))

/-- The two extreme thresholds have simple lengths if the affine images
are contained in [0,M]. It suffices to check their endpoints. -/
theorem above_extremes {a b u v x₀ x₁ y₀ y₁ M : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 ≤ affine a u x₀) (hx₁ : affine a u x₁ ≤ M)
    (hy₀ : 0 ≤ affine b v y₀) (hy₁ : affine b v y₁ ≤ M) (s : ℝ) :
    aboveSlice a b u v (-M) x₀ x₁ y₀ y₁ s = rawSlice x₀ x₁ y₀ y₁ s ∧
    aboveSlice a b u v M x₀ x₁ y₀ y₁ s = 0 := by
  let L := max x₀ (s-y₁)
  let H := min x₁ (s-y₀)
  unfold affine at hx₀ hx₁ hy₀ hy₁
  have hh : H ≤ cut a b u v (-M) s := by
    apply (le_div_iff₀ (add_pos ha hb)).mpr
    have hu := mul_le_mul_of_nonneg_left (show H ≤ x₁ from min_le_left _ _) ha.le
    have hv := mul_le_mul_of_nonneg_left (show H ≤ s-y₀ from min_le_right _ _) hb.le
    linarith only [hu,hv,hx₁,hy₀]
  have hl : cut a b u v M s ≤ L := by
    apply (div_le_iff₀ (add_pos ha hb)).mpr
    have hu := mul_le_mul_of_nonneg_left (show x₀ ≤ L from le_max_left _ _) ha.le
    have hv := mul_le_mul_of_nonneg_left (show s-y₁ ≤ L from le_max_right _ _) hb.le
    linarith only [hu,hv,hx₀,hy₁]
  unfold aboveSlice rawSlice ramp
  constructor
  · rw [min_eq_left hh]
  · exact max_eq_left (sub_nonpos.mpr (min_le_of_right_le hl))

/-- Summing all signed bins recovers the raw slice, including partial
boundary cells and the case where the slice misses the box. -/
theorem sum_slice {a b u v x₀ x₁ y₀ y₁ : ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 ≤ affine a u x₀) (hx₁ : affine a u x₁ ≤ M)
    (hy₀ : 0 ≤ affine b v y₀) (hy₁ : affine b v y₁ ≤ M) (s : ℝ) :
    (∑ n ∈ range M, (slice a b u v (n:ℝ) x₀ x₁ y₀ y₁ s +
      slice a b u v (-(n:ℝ)-1) x₀ x₁ y₀ y₁ s)) = rawSlice x₀ x₁ y₀ y₁ s := by
  let f (i : ℕ) := aboveSlice a b u v (i:ℝ) x₀ x₁ y₀ y₁ s
  let g (i : ℕ) := aboveSlice a b u v (-(i:ℝ)) x₀ x₁ y₀ y₁ s
  have he (i : ℕ) : slice a b u v (i:ℝ) x₀ x₁ y₀ y₁ s = f i - f (i+1) := by
    rw [slice_sub ha hb]
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
  have he' (i : ℕ) : slice a b u v (-(i:ℝ)-1) x₀ x₁ y₀ y₁ s = g (i+1) - g i := by
    rw [slice_sub ha hb]
    unfold g
    rw [sub_add_cancel, show -((i+1:ℕ):ℝ) = -(i:ℝ)-1 by push_cast; ring]
  simp only [he, he', sum_add_distrib]
  rw [sum_range_sub' f, sum_range_sub g]
  obtain ⟨hl,hh⟩ := above_extremes ha hb hx₀ hx₁ hy₀ hy₁ s
  unfold f g
  rw [Nat.cast_zero, neg_zero, hl, hh]
  ring

/-- Integrating and summing the paired bins over any source strip. -/
theorem sum_integral_slice {a b u v x₀ x₁ y₀ y₁ : ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 ≤ affine a u x₀) (hx₁ : affine a u x₁ ≤ M)
    (hy₀ : 0 ≤ affine b v y₀) (hy₁ : affine b v y₁ ≤ M) (P U : ℝ) :
    (∑ n ∈ range M, ((∫ s in P..U, slice a b u v (n:ℝ) x₀ x₁ y₀ y₁ s) +
      (∫ s in P..U, slice a b u v (-(n:ℝ)-1) x₀ x₁ y₀ y₁ s))) =
        ∫ s in P..U, rawSlice x₀ x₁ y₀ y₁ s := by
  let f (n : ℕ) (s : ℝ) := slice a b u v (n:ℝ) x₀ x₁ y₀ y₁ s +
    slice a b u v (-(n:ℝ)-1) x₀ x₁ y₀ y₁ s
  have hc (n : ℕ) : Continuous (f n) := (slice_continuous _ _ _ _ _ _ _ _ _).add
    (slice_continuous _ _ _ _ _ _ _ _ _)
  have he : (∫ s in P..U, ∑ n ∈ range M, f n s) =
      ∫ s in P..U, rawSlice x₀ x₁ y₀ y₁ s :=
    intervalIntegral.integral_congr (fun s _ => sum_slice ha hb hx₀ hx₁ hy₀ hy₁ s)
  rw [← he, intervalIntegral.integral_finsetSum
    (fun n _ => (hc n).intervalIntegrable _ _)]
  refine sum_congr rfl fun n hn => ?_
  exact (intervalIntegral.integral_add
    ((slice_continuous _ _ _ _ _ _ _ _ _).intervalIntegrable _ _)
    ((slice_continuous _ _ _ _ _ _ _ _ _).intervalIntegrable _ _)).symm

/-- Inclusion-exclusion for a source slice without a separation cut. -/
theorem rawSlice_corners {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (s : ℝ) :
    rawSlice x₀ x₁ y₀ y₁ s =
      corners (fun x y => ramp (s-y-x)) x₀ x₁ y₀ y₁ := by
  unfold corners rawSlice
  rw [sub_add, clip₁ hx, clip₁ hx, clip₂ (show s-y₁ ≤ s-y₀ by linarith)]

private theorem above_neg_deriv (s x y : ℝ) :
    HasDerivAt (fun t => above (-t) x (-y)) (-ramp (s-y-x)) s := by
  have he : (fun t => above (-t) x (-y)) = (fun t => -(ramp (t-y-x)^2)/2) := by
    funext t
    unfold above
    rw [show -y-x- -t = t-y-x by ring]
  rw [he]
  have h := (ramp_sq_deriv (s-y-x)).comp s
    (((hasDerivAt_id' s).sub_const y).sub_const x)
  rw [show -ramp (s-y-x) = -(2*ramp (s-y-x)*1)/2 by ring]
  exact h.neg.div_const 2

/-- The area under the raw slice on a unit interval is given by the same
bin kernel after reflecting the second coordinate. -/
theorem integral_rawSlice {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (k : ℝ) :
    (∫ s in k..k+1, rawSlice x₀ x₁ y₀ y₁ s) =
      corners (binKernel (-k-1)) x₀ x₁ (-y₁) (-y₀) := by
  let f (s : ℝ) := corners (above (-s)) x₀ x₁ (-y₁) (-y₀)
  have hf (s : ℝ) : HasDerivAt f (rawSlice x₀ x₁ y₀ y₁ s) s := by
    have h := (((above_neg_deriv s x₀ y₁).fun_sub (above_neg_deriv s x₁ y₁)).fun_sub
      (above_neg_deriv s x₀ y₀)).fun_add (above_neg_deriv s x₁ y₀)
    rw [rawSlice_corners hx hy]
    have he : corners (fun x y => ramp (s-y-x)) x₀ x₁ y₀ y₁ =
        -ramp (s-y₁-x₀) - -ramp (s-y₁-x₁) - -ramp (s-y₀-x₀) + -ramp (s-y₀-x₁) := by
      unfold corners
      ring
    rw [he]
    exact h
  have hc : Continuous (rawSlice x₀ x₁ y₀ y₁) := by unfold rawSlice ramp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    (hc.intervalIntegrable _ _)]
  unfold f corners binKernel
  rw [sub_add_cancel, show -(k+1) = -k-1 by ring]
  ring

/-- A unit source square contributes area one half to each of two strips. -/
theorem integral_rawSlice_unit (i j k : ℕ) :
    (∫ s in (k:ℝ)..(k:ℝ)+1, rawSlice i (i+1) j (j+1) s) =
      if i+j=k ∨ i+j+1=k then (1:ℝ)/2 else 0 := by
  rw [integral_rawSlice (by linarith : (i:ℝ) ≤ i+1) (by linarith : (j:ℝ) ≤ j+1)]
  have he := unit_bin i (-((j:ℤ)+1)) (-(k:ℤ)-1)
  push_cast at he
  rw [show -((j:ℝ)+1)+1 = -j by ring] at he
  rw [he]
  split <;> split <;> first | rfl | omega

end Peng.Ramps
end

-- Strips.lean
/-! Pair the two signed bins and integrate the resulting slice in each strip. -/
noncomputable section
namespace Peng.Ramps
open Finset MeasureTheory

def line (g p : ℕ → ℝ) (j i : Pair) (r : ℝ) :=
  slice (slope g p j.1 i.1) (slope g p j.2 i.2)
    (quantileOffset g p j.1 i.1) (quantileOffset g p j.2 i.2) r
    (X g p j.1 i.1) (X g p j.1 (i.1+1)) (X g p j.2 i.2) (X g p j.2 (i.2+1))

def width (g p : ℕ → ℝ) (j i : Pair) (n : ℕ) (s : ℝ) :=
  line g p j i n s + line g p j i (-(n:ℝ)-1) s

def strips (g p : ℕ → ℝ) : Area :=
  fun k j i n => ∫ s in (k:ℝ)..(k:ℝ)+1, width g p j i n s

theorem line_ct (g p : ℕ → ℝ) (j i : Pair) (r : ℝ) :
    Continuous (line g p j i r) := slice_continuous _ _ _ _ _ _ _ _ _

theorem width_ct (g p : ℕ → ℝ) (j i : Pair) (n : ℕ) :
    Continuous (width g p j i n) := (line_ct ..).add (line_ct ..)

lemma strips_nn (g p : ℕ → ℝ) (k : ℕ) (j i : Pair) (n : ℕ) :
    0 ≤ strips g p k j i n := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro s _
  exact add_nonneg (le_max_left _ _) (le_max_left _ _)

lemma combine {ι κ : Type*} (P : Finset ι) (Q : Finset κ)
    (f : ι → κ → ℝ → ℝ) (hf : ∀ i j, Continuous (f i j)) (a b : ℝ) :
    (∑ i ∈ P, ∑ j ∈ Q, ∫ s in a..b, f i j s) =
      ∫ s in a..b, ∑ i ∈ P, ∑ j ∈ Q, f i j s := by
  rw [intervalIntegral.integral_finsetSum (f := fun i s => ∑ j ∈ Q, f i j s)
    (fun i _ => (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable _ _)]
  exact sum_congr rfl fun i _ =>
    (intervalIntegral.integral_finsetSum (f := f i)
      (fun j _ => (hf i j).intervalIntegrable _ _)).symm

lemma strips_join (g p : ℕ → ℝ) (N : ℕ) (j i : Pair) (n : ℕ) :
    (∑ k ∈ range (2*N), strips g p k j i n) =
    (∫ s in (0:ℝ)..(↑(2*N:ℕ):ℝ), line g p j i n s) +
    (∫ s in (0:ℝ)..(↑(2*N:ℕ):ℝ), line g p j i (-(n:ℝ)-1) s) := by
  have hh := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)) (n := 2*N) (μ := volume)
    (f := width g p j i n) (fun _ _ => (width_ct ..).intervalIntegrable _ _)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hh
  unfold strips
  rw [hh]
  exact intervalIntegral.integral_add ((line_ct ..).intervalIntegrable _ _)
    ((line_ct ..).intervalIntegrable _ _)

variable {g p : ℕ → ℝ} {M N : ℕ}

lemma line_integral (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    {j i : Pair} (hj : j ∈ cells N) (hi : i ∈ cells M) (r : ℝ) :
    slope g p j.1 i.1 * slope g p j.2 i.2 *
      (∫ s in (0:ℝ)..(↑(2*N:ℕ):ℝ), line g p j i r s) =
    corners (binKernel r)
      (Y g p i.1 j.1) (Y g p i.1 (j.1+1)) (Y g p i.2 j.2) (Y g p i.2 (j.2+1)) := by
  have hj1 := mem_range.mp (mem_product.mp hj).1
  have hj2 := mem_range.mp (mem_product.mp hj).2
  have hi1 := mem_range.mp (mem_product.mp hi).1
  have hi2 := mem_range.mp (mem_product.mp hi).2
  have hlo : 0 ≤ X g p j.1 i.1 + X g p j.2 i.2 :=
    add_nonneg ((Nat.cast_nonneg _).trans (X_bounds ..).1) ((Nat.cast_nonneg _).trans (X_bounds ..).1)
  have hhi : X g p j.1 (i.1+1) + X g p j.2 (i.2+1) ≤ (↑(2*N:ℕ):ℝ) := by
    refine (add_le_add (X_bounds ..).2 (X_bounds ..).2).trans ?_
    exact_mod_cast (by omega : j.1+1+(j.2+1) ≤ 2*N)
  have h1 := quantile_affine (hg _ hj1) (hp _ hi1)
  have h2 := quantile_affine (hg _ hj2) (hp _ hi2)
  unfold line slope
  rw [integral_bin_transport (div_pos (hg _ hj1) (hp _ hi1)) (div_pos (hg _ hj2) (hp _ hi2))
    (X_mono (hg _ hj1) hp (Nat.le_succ _) hi1)
    (X_mono (hg _ hj2) hp (Nat.le_succ _) hi2) hlo hhi,
    h1.1,h1.2,h2.1,h2.2]

end Peng.Ramps
end

-- StripPack.lean
/-!
# Packing a strip cut by quantiles

Regroup each source-cell pair and target-cell pair into two individual
quantile pieces. Their target endpoints agree with the affine maps, so
the pointwise two-bin estimate applies. Integration over one unit of the
source sum gives the bound required by the transport design.
-/

noncomputable section

namespace Peng.Ramps

open Finset MeasureTheory

variable {N M : ℕ} {g p : ℕ → ℝ}

/-- Group the four indices by coordinate instead of by grid. -/
private theorem regroup (N M : ℕ) (f : Pair → Pair → ℝ) :
    (∑ j ∈ cells N, ∑ i ∈ cells M, f j i) =
      ∑ q ∈ range N ×ˢ range M, ∑ r ∈ range N ×ˢ range M,
        f (q.1,r.1) (q.2,r.2) := by
  simp only [cells, sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Both signs of the separation fit in two unit bins on each slice. -/
theorem width_packed (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (n : ℕ) (s : ℝ) :
    (∑ j ∈ cells N, ∑ i ∈ cells M,
      (slope g p j.1 i.1 + slope g p j.2 i.2) * width g p j i n s) ≤ 2 := by
  let P := range N ×ˢ range M
  let lo := fun q : Pair => X g p q.1 q.2
  let hi := fun q : Pair => X g p q.1 (q.2+1)
  let A := fun q : Pair => slope g p q.1 q.2
  let U := fun q : Pair => quantileOffset g p q.1 q.2
  have limits {q : Pair} (hq : q ∈ P) : q.1 < N ∧ q.2 < M :=
    ⟨mem_range.mp (mem_product.mp hq).1, mem_range.mp (mem_product.mp hq).2⟩
  have hA (q : Pair) (hq : q ∈ P) : 0 < A q :=
    div_pos (hg _ (limits hq).1) (hp _ (limits hq).2)
  have hx (q : Pair) (hq : q ∈ P) : lo q ≤ hi q :=
    X_mono (hg _ (limits hq).1) hp (Nat.le_succ _) (limits hq).2
  have ho : SlicePack.Ordered P lo hi A U := by
    intro q hq hne r hr hne' hqr
    obtain ⟨hq₁,hq₂⟩ := limits hq
    obtain ⟨hr₁,hr₂⟩ := limits hr
    have eq := quantile_affine (hg _ hq₁) (hp _ hq₂)
    have er := quantile_affine (hg _ hr₁) (hp _ hr₂)
    simp only [lo, hi, A, U, slope, eq.1, eq.2, er.1, er.2]
    exact quantile_disjoint hg hp hq₁ hr₁ hq₂ hr₂ hne hne' hqr
  rw [regroup]
  exact pieceSlice_packing_signed P lo hi A U hA hx ho n s

/-- The packing inequality of the finite transport design. -/
theorem strips_packed (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i) :
    ∀ k ∈ range (2*N), ∀ n ∈ range M,
      (∑ j ∈ cells N, ∑ i ∈ cells M,
        (slope g p j.1 i.1 + slope g p j.2 i.2) * strips g p k j i n) ≤ 2 := by
  intro k _ n _
  let f := fun (j i : Pair) (s : ℝ) =>
    (slope g p j.1 i.1 + slope g p j.2 i.2) * width g p j i n s
  have hc (j i : Pair) : Continuous (f j i) :=
    continuous_const.mul (width_ct g p j i n)
  have hs : Continuous (fun s => ∑ j ∈ cells N, ∑ i ∈ cells M, f j i s) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => hc j i
  calc
    _ = ∑ j ∈ cells N, ∑ i ∈ cells M, ∫ s in (k : ℝ)..(k : ℝ)+1, f j i s := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      unfold f strips
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ s in (k : ℝ)..(k : ℝ)+1, ∑ j ∈ cells N, ∑ i ∈ cells M, f j i s :=
      combine _ _ f hc _ _
    _ ≤ ∫ _s in (k : ℝ)..(k : ℝ)+1, (2 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun s _ => width_packed hg hp n s)
    _ = 2 := by simp

end Peng.Ramps
end

-- TargetArea.lean
noncomputable section
namespace Peng.Ramps
open Finset

lemma reverse_cell (i j n : ℕ) :
    corners (binKernel (-(n:ℝ)-1)) i (i+1) j (j+1) = halfCell j i n := by
  have he := unit_bin i j (-(n:ℤ)-1)
  push_cast at he
  rw [he,halfCell]
  split <;> split <;> first | rfl | omega

variable {g p : ℕ → ℝ} {M N : ℕ}

lemma target_eq (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (hg1 : ∑ j ∈ range N, g j = 1) (hp1 : ∑ i ∈ range M, p i = 1)
    (i : Pair) (hi : i ∈ cells M) (n : ℕ) :
    (∑ k ∈ range (2*N), ∑ j ∈ cells N,
      strips g p k j i n * slope g p j.1 i.1 * slope g p j.2 i.2) =
      halfCell i.1 i.2 n + halfCell i.2 i.1 n := by
  have hi1 := mem_range.mp (mem_product.mp hi).1
  have hi2 := mem_range.mp (mem_product.mp hi).2
  let c (r : ℝ) (j : Pair) := corners (binKernel r)
    (Y g p i.1 j.1) (Y g p i.1 (j.1+1)) (Y g p i.2 j.2) (Y g p i.2 (j.2+1))
  have hs (r : ℝ) : ∑ j ∈ cells N, c r j =
      corners (binKernel r) i.1 (i.1+1) i.2 (i.2+1) := by
    unfold cells c Y
    rw [sum_product]
    exact (sum_corners (binKernel r) (X p g i.1) (X p g i.2) N N).trans
      (by rw [X_zero g hp hi1, X_zero g hp hi2, X_end hp hi1 hp1 hg1, X_end hp hi2 hp1 hg1])
  rw [sum_comm]
  calc
    _ = ∑ j ∈ cells N, (c n j + c (-(n:ℝ)-1) j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_mul,← sum_mul,strips_join]
      unfold c
      rw [← line_integral hg hp hj hi, ← line_integral hg hp hj hi]
      ring
    _ = _ := by rw [sum_add_distrib,hs,hs,reverse_cell,halfCell_eq i.1]

end Peng.Ramps
end

-- SourceCell.lean
/-!
# Source area of a unit strip

At fixed sum s, the available x coordinates form the intersection of two
intervals. Its length is an alternating sum of ramps at the four corners.
On a unit source square this length has one rising and one falling segment.
-/

noncomputable section
namespace Peng.Ramps

private lemma source_clip {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (t : ℝ) :
    ramp (t-x₀) - ramp (t-x₁) = ramp (min x₁ t - x₀) := by
  unfold ramp
  rcases le_total t x₁ with h | h
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr (hx.trans h)),
      max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr hx)]
    ring

private lemma source_intersection {d c : ℝ} (hdc : d ≤ c) (x₀ x₁ : ℝ) :
    ramp (min x₁ c - x₀) - ramp (min x₁ d - x₀) =
      ramp (min x₁ c - max x₀ d) := by
  unfold ramp
  rcases le_total x₁ d with h | h
  · rw [min_eq_left (h.trans hdc), min_eq_left h, sub_self,
      max_eq_left (sub_nonpos.mpr (h.trans (le_max_right x₀ d)))]
  rw [min_eq_right h]
  rcases le_total d x₀ with h₀ | h₀
  · rw [max_eq_left h₀, max_eq_left (sub_nonpos.mpr h₀), sub_zero]
  · have hm := le_min h hdc
    rw [max_eq_right h₀, max_eq_right (sub_nonneg.mpr (h₀.trans hm)),
      max_eq_right (sub_nonneg.mpr h₀), max_eq_right (sub_nonneg.mpr hm)]
    ring

/-- Length of the part of x+y=s in the rectangle, measured in the x coordinate. -/
theorem sourceSlice {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (s : ℝ) :
    ramp (min x₁ (s-y₀) - max x₀ (s-y₁)) =
      corners (fun x y => ramp (s-x-y)) x₀ x₁ y₀ y₁ := by
  symm
  dsimp only [corners]
  rw [sub_right_comm s x₀ y₀, sub_right_comm s x₁ y₀, sub_right_comm s x₀ y₁,
    sub_right_comm s x₁ y₁, sub_add, source_clip hx, source_clip hx]
  exact source_intersection (by linarith : s-y₁ ≤ s-y₀) _ _

private lemma rising_half (t : ℝ) :
    (∫ s : ℝ in t..t+1, s-t) = 1/2 := by
  rw [intervalIntegral.integral_sub (f := fun s : ℝ => s) (g := fun _ => t)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma falling_half (t : ℝ) :
    (∫ s : ℝ in t..t+1, t+1-s) = 1/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => t+1) (g := fun s : ℝ => s)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Each unit source square contributes area one half in its two incident
strips and zero in every other strip. -/
theorem sourceCell (j l k : ℕ) :
    (∫ s : ℝ in (k:ℝ)..(k:ℝ)+1,
      corners (fun x y => ramp (s-x-y)) j (j+1) l (l+1)) =
      if j+l=k ∨ j+l+1=k then (1:ℝ)/2 else 0 := by
  have he := sourceSlice (show (j:ℝ) ≤ j+1 by linarith) (show (l:ℝ) ≤ l+1 by linarith)
  have hk : (k:ℝ) ≤ k+1 := by linarith
  split_ifs with h
  · rcases h with h | h
    · have h₀ : (j:ℝ) + l = k := by exact_mod_cast h
      rw [← rising_half k]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hk]
      intro s hs
      obtain ⟨hs₀, hs₁⟩ := hs
      dsimp only
      rw [← he, min_eq_right (by linarith), max_eq_left (by linarith), ramp,
        max_eq_right (by linarith)]
      linarith
    · have h₁ : (j:ℝ) + l + 1 = k := by exact_mod_cast h
      rw [← falling_half k]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hk]
      intro s hs
      obtain ⟨hs₀, hs₁⟩ := hs
      dsimp only
      rw [← he, min_eq_left (by linarith), max_eq_right (by linarith), ramp,
        max_eq_right (by linarith)]
      linarith
  · rw [← intervalIntegral.integral_zero (a := (k:ℝ)) (b := (k:ℝ)+1) (E := ℝ)
      (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hk]
    intro s hs
    obtain ⟨hs₀, hs₁⟩ := hs
    dsimp only
    rw [← he, ramp]
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases (show k+1 ≤ j+l ∨ j+l+2 ≤ k by omega) with hb | ha
    · have hb' : (k:ℝ)+1 ≤ j+l := by exact_mod_cast hb
      exact (min_le_right _ _).trans
        ((by linarith : s-l ≤ (j:ℝ)).trans (le_max_left _ _))
    · have ha' : (j:ℝ)+l+2 ≤ k := by exact_mod_cast ha
      exact (min_le_left _ _).trans
        ((by linarith : (j:ℝ)+1 ≤ s-(l+1)).trans (le_max_right _ _))

end Peng.Ramps
end

-- SourceArea.lean
noncomputable section
namespace Peng.Ramps
open Finset
variable {g p : ℕ → ℝ} {M N : ℕ}

lemma width_sum (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    {j i : Pair} (hj : j ∈ cells N) (hi : i ∈ cells M) (s : ℝ) :
    (∑ n ∈ range M, width g p j i n s) =
      corners (fun x y => ramp (s-x-y))
        (X g p j.1 i.1) (X g p j.1 (i.1+1)) (X g p j.2 i.2) (X g p j.2 (i.2+1)) := by
  have hj1 := mem_range.mp (mem_product.mp hj).1
  have hj2 := mem_range.mp (mem_product.mp hj).2
  have hi1 := mem_range.mp (mem_product.mp hi).1
  have hi2 := mem_range.mp (mem_product.mp hi).2
  have hs {a b : ℕ} (h : a < N) (h' : b < M) :
      0 ≤ affine (g a / p b) (quantileOffset g p a b) (X g p a b) ∧
      affine (g a / p b) (quantileOffset g p a b) (X g p a (b+1)) ≤ M := by
    have hu := quantile_affine (hg a h) (hp b h')
    rw [hu.1,hu.2]
    exact ⟨(Nat.cast_nonneg _).trans (X_bounds ..).1,(X_bounds ..).2.trans
      (by exact_mod_cast h' : (b:ℝ) + 1 ≤ M)⟩
  have h1 := hs hj1 hi1
  have h2 := hs hj2 hi2
  refine (sum_slice (div_pos (hg _ hj1) (hp _ hi1)) (div_pos (hg _ hj2) (hp _ hi2))
    h1.1 h1.2 h2.1 h2.2 s).trans ?_
  exact sourceSlice (X_mono (hg _ hj1) hp (Nat.le_succ _) hi1)
    (X_mono (hg _ hj2) hp (Nat.le_succ _) hi2) s

lemma source_eq (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (hg1 : ∑ j ∈ range N, g j = 1) (hp1 : ∑ i ∈ range M, p i = 1)
    (k : ℕ) (j : Pair) (hj : j ∈ cells N) :
    (∑ i ∈ cells M, ∑ n ∈ range M, strips g p k j i n) =
      if j.1+j.2 = k ∨ j.1+j.2+1 = k then (1:ℝ)/2 else 0 := by
  have hj1 := mem_range.mp (mem_product.mp hj).1
  have hj2 := mem_range.mp (mem_product.mp hj).2
  unfold strips
  rw [combine _ _ (width g p j) (width_ct g p j), ← sourceCell]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [sum_congr rfl (fun i hi => width_sum hg hp hj hi s)]
  unfold cells
  rw [sum_product]
  exact (sum_corners (fun x y => ramp (s-x-y)) (X g p j.1) (X g p j.2) M M).trans
    (by rw [X_zero p hg hj1, X_zero p hg hj2, X_end hg hj1 hg1 hp1, X_end hg hj2 hg1 hp1])

end Peng.Ramps
end

-- Peng.lean
/-!
Peng's cubic convolution problem. The geometric proof and the integer
transport certificate are closed here. The interval enclosures for the
ratio certificate are the remaining hypothesis.
-/
noncomputable section
namespace Peng.Ramps
open Finset

theorem correct_strips {g p : ℕ → ℝ} {M N : ℕ}
    (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (hg1 : ∑ j ∈ range N, g j = 1) (hp1 : ∑ i ∈ range M, p i = 1) :
    Correct N M g p (strips g p) where
  nn := fun k _ j _ i _ n _ => strips_nn g p k j i n
  src := fun k _ j hj => source_eq hg hp hg1 hp1 k j hj
  tgt := fun i hi n _ => target_eq hg hp hg1 hp1 i hi n
  packed := strips_packed hg hp

end Peng.Ramps
namespace Peng.Cert
open Finset Ramps OMA.S_arxiv_2606_27606

theorem designs : TransportDesigns := by
  intro M Z hm hz
  let G := fun i => (Concrete.G i : ℝ)
  let Q : ℝ := 639999998868932
  have hQ : 0 < Q := by unfold Q; norm_num
  have hg (j : ℕ) (hj : j < 3073) : 0 < G j / Q := by
    exact div_pos (by unfold G; exact_mod_cast (Concrete.G_bounds hj).1) hQ
  have hg1 : ∑ j ∈ range 3073, G j / Q = 1 := by
    have hh : ∑ j ∈ range 3073, G j = Q := by
      unfold G Q
      exact_mod_cast Concrete.sumG
    rw [← sum_div,hh,div_self hQ.ne']
  have hc := correct_strips hg (density_pos hm hz) hg1 (density_sum hm hz)
  exact ⟨Entry,entries 3073 M,⟨makeDesign hm hz hg hc⟩⟩

theorem positive_shifts : PositiveYoung :=
  transport_young designs

end Peng.Cert
end

-- Square.lean
/-!
One real inequality suffices to check a compact cell. In particular no
derivative of a square root at an unknown positive argument is required.
-/
noncomputable section
namespace Peng.Cert
open Real OMA.S_arxiv_2606_27606

def forward (r : ℝ) := interp r * (m (r+1) - interp (r+1))
def reverseTerm (r : ℝ) := m (1/r) * (m (1+1/r) - interp (1+1/r)) / r^3
def need (r : ℝ) := demand r - W r / scale r
def gap (r : ℝ) := (need r)^2 - forward r - reverseTerm r
def test (r : ℝ) := 4*forward r*reverseTerm r - (max 0 (gap r))^2

lemma sqrt_test {a b d : ℝ}
    (ht : 0 < 4*a*b - (max 0 (d^2-a-b))^2) :
    0 < a ∧ 0 < b ∧ d ≤ Real.sqrt a + Real.sqrt b := by
  have hp : 0 < a*b := by linarith only [ht,sq_nonneg (max 0 (d^2-a-b))]
  rcases (mul_pos_iff.mp hp) with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hh : max 0 (d^2-a-b) ≤ 2*Real.sqrt a*Real.sqrt b := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
      linarith only [ht]
    refine ⟨ha,hb,?_⟩
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [add_sq,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
    linarith only [(le_max_right 0 (d^2-a-b)).trans hh]
  · have hx : 0 ≤ -a-b := by linarith
    have hu : -a-b ≤ max 0 (d^2-a-b) :=
      le_trans (by linarith only [sq_nonneg d]) (le_max_right _ _)
    linarith only [pow_le_pow_left₀ hx hu 2, sq_nonneg (a-b),ht]

def ScalarTest : Prop := ∀ r : ℝ, 1 ≤ r → r ≤ 640 → 0 < test r

lemma ScalarTest.signs (ok : ScalarTest) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 640) :
    0 < forward r ∧ 0 < reverseTerm r ∧
    need r ≤ Real.sqrt (forward r) + Real.sqrt (reverseTerm r) :=
  sqrt_test (ok r hr hu)

lemma ScalarTest.next (ok : ScalarTest) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 640) :
    interp (r+1) ≤ m (r+1) := by
  have hh := (ok.signs hr hu).1
  unfold forward at hh
  exact le_of_not_gt fun h => (not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos (interp_nn _) (sub_nonpos.mpr h.le))) hh

lemma ScalarTest.recip (ok : ScalarTest) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 640)
    (hrec : 0 ≤ m (1/r)) : interp (1+1/r) ≤ m (1+1/r) := by
  have hh := (ok.signs hr hu).2.1
  unfold reverseTerm at hh
  have hp : 0 ≤ r := by linarith
  exact le_of_not_gt fun h => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hrec (sub_nonpos.mpr h.le)) (pow_nonneg hp _))) hh

theorem ScalarTest.compact (ok : ScalarTest)
    (low : ∀ r : ℝ, 1 ≤ r → r ≤ 1+1/640 → interp r ≤ m r)
    (recip_nn : ∀ r : ℝ, 1 ≤ r → 0 ≤ m (1/r)) :
    CompactMargins := by
  intro r hr hu
  have hp : 0 < r := by linarith
  refine ⟨?_,ok.next hr hu,recip_nn r hr,ok.recip hr hu (recip_nn r hr),?_⟩
  · rcases le_total r (1+1/640) with hl|hl
    · exact low r hr hl
    rcases le_total r 2 with hm|hm
    · have hq : 0 < r-1 := by linarith
      have h1 : 1 ≤ 1/(r-1) := (one_le_div hq).mpr (by linarith)
      have h2 : 1/(r-1) ≤ 640 := (div_le_iff₀ hq).mpr (by linarith)
      have h := ok.recip h1 h2 (recip_nn _ h1)
      rwa [show 1+1/(1/(r-1)) = r by rw [one_div,one_div,inv_inv];ring] at h
    · have h := ok.next (by linarith : 1 ≤ r-1) (by linarith)
      rwa [sub_add_cancel] at h
  · have hs := (ok.signs hr hu).2.2
    have he : Real.sqrt (reverseTerm r) =
        Real.sqrt (m (1/r)*(m (1+1/r)-interp (1+1/r))) / (r * Real.sqrt r) := by
      unfold reverseTerm
      rw [Real.sqrt_div (mul_nonneg (recip_nn _ hr)
        (sub_nonneg.mpr (ok.recip hr hu (recip_nn _ hr)))),
        show r^3 = r^2*r by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
    rw [he,need,forward] at hs
    exact sub_le_iff_le_add.mp hs

end Peng.Cert
end

-- Reciprocal.lean
/-!
# A uniform reciprocal budget

For r ≥ 1 the reciprocal term lies far below the centers of the Gaussian
windows. A uniform Gaussian estimate, a bound on the largest walk weight,
and elementary exponential estimates leave a positive margin for all four
rows together. This part does not depend on the interpolation table.
-/

noncomputable section

namespace Peng.Cert

open Finset Real MeasureTheory

/-- The first five summands alone contribute more than four times the
largest possible unnormalized walk weight. -/
lemma Row.lam_quarter {w : Row} (hw : w.Regular) (ha : 300 ≤ w.alpha) (j : ℕ) :
    w.lam j ≤ 1/4 := by
  have ha₀ : 0 ≤ w.alpha := by linarith
  have top : w.weight j ≤ w.alpha^2 := by
    unfold Row.weight
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (sub_le_self _ (sq_nonneg _)) ha₀) 2
  have bottom : 4 * w.alpha^2 ≤ w.norm := by
    calc
      _ ≤ ∑ _i ∈ Icc (1:ℕ) 5, (9/10 * w.alpha)^2 := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
        norm_num
        linarith only [sq_nonneg w.alpha]
      _ ≤ ∑ i ∈ Icc (1:ℕ) 5, w.weight i := by
        refine sum_le_sum fun i hi => ?_
        have h₅ : (i : ℝ) ≤ 5 := by exact_mod_cast (mem_Icc.mp hi).2
        have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₅ 2
        have h : 9/10 * w.alpha ≤ w.alpha - (i:ℝ)^2 := by linarith only [ha,h₂]
        exact pow_le_pow_left₀ (by positivity) (h.trans (le_max_left _ _)) 2
      _ ≤ w.norm := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => w.weight_nn i)
        intro i hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by decide)⟩
  apply (div_le_iff₀ (Row.norm_pos hw)).mpr
  linarith only [top,bottom]

lemma Row.B_half {w : Row} (hw : w.Regular) (ha : 300 ≤ w.alpha) :
    w.B ≤ 1/2 := by
  have hs : (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j)) ≤ 1/2 := by
    calc
      _ ≤ ∑ j ∈ Icc 1 74, w.lam j * (1/2) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Row.lam_nonneg hw j)
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, (Row.lam_quarter hw ha j).trans (by norm_num)⟩
      _ = _ := by rw [← sum_mul, Row.lam_sum hw, one_mul]
  have hn := sum_nonneg (s := Icc 1 74) (fun i _ =>
    mul_nonneg (Row.lam_nonneg hw i) (Real.sqrt_nonneg (w.lam i)))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
  rw [Row.B_cube]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2)
    (show 0 ≤ gamma by norm_num [gamma])).trans (by norm_num [gamma])

lemma exp_le_five_thirds {x : ℝ} (hx : x ≤ 1/2) : Real.exp x ≤ 5/3 := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  rw [sq, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show x+x ≤ 1 by linarith)).trans
    (by linarith only [Real.exp_one_lt_d9])

/-- The factor 1 - log r / ell offsets the exponential tilt within the
window. Beyond the window the triangular kernel vanishes. -/
lemma Row.D_reciprocal {w : Row} (hu : -2 ≤ w.u) {r : ℝ} (hr : 1 ≤ r) :
    w.D (1/r) ≤ 2 := by
  have hx := Real.log_nonneg hr
  unfold Row.D
  rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg hx]
  rcases le_total ell (Real.log r) with h | h
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div ell_pos).mpr h)), zero_mul]
    norm_num
  have h₁ : max (1 - Real.log r / ell) 0 ≤ Real.exp (-(Real.log r / ell)) := by
    refine max_le ?_ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-(Real.log r / ell))]
  have h₂ : (4/3)*Real.log r ≤ Real.log r / ell := by
    apply (le_div_iff₀ ell_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left ell_window.2.le hx, hx]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (exp_le_five_thirds
    (by linarith only [h,ell_window.2,h₂,mul_le_mul_of_nonneg_right hu hx])).trans (by norm_num)

/-- A quadratic in log r controls the tilted factor on the whole half-line. -/
lemma Row.E_reciprocal {w : Row} (hw : w.Regular) (hs : w.s ≤ 3/5)
    (ht : -7/5 ≤ w.t) {r : ℝ} (hr : 1 ≤ r) :
    w.E (1/r) ≤ 3 := by
  have hsp := hw.2.2.2.2.2.1
  have hx := Real.log_nonneg hr
  have hpi : Real.sqrt (2*Real.pi/3) ≤ 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have h₁ : w.s * Real.sqrt (2*Real.pi/3) / ell ≤ 9/5 := by
    apply (div_le_iff₀ ell_pos).mpr
    linarith only [ell_window.1, mul_le_mul hs hpi (Real.sqrt_nonneg _) (by norm_num)]
  have h₂ : (Real.log r)^2 ≤ 3*(Real.log r)^2 / (8*w.s^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le hs 2)
      (sq_nonneg (Real.log r)), sq_nonneg (Real.log r)]
  have h₃ : w.t * (-Real.log r) - 3*(Real.log r)^2/(8*w.s^2) ≤ 1/2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right ht hx, sq_nonneg (Real.log r - 7/10)]
  unfold Row.E
  rw [one_div, Real.log_inv, neg_sq]
  exact (mul_le_mul h₁ (exp_le_five_thirds h₃) (Real.exp_pos _).le
    (by norm_num)).trans (by norm_num)

/-- For the reverse window the Gaussian decay absorbs the multiplier r.
Even R ≥ 16 allows the same estimate throughout the integration interval. -/
lemma G_reciprocal {R s : ℝ} (hR : 16 ≤ R) (hsp : 0 < s) (hs : s ≤ 3/5)
    {r : ℝ} (hr : 1 ≤ r) :
    r * G s (Real.log ((1/r)/R)) ≤ 1/20000 := by
  have hrp := zero_lt_one.trans_le hr
  have hRp : 0 < R := by linarith
  have hx := Real.log_nonneg hr
  have hl : 4 * ell ≤ Real.log R := by
    have H := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (show (2:ℝ)^4 ≤ R by linarith)
    rw [Real.log_pow] at H
    simpa only [ell, Nat.cast_ofNat] using H
  unfold G
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  apply (div_le_iff₀ ell_pos).mpr
  calc
    _ ≤ ∫ _ in -(ell/2)..ell/2, (1/20000:ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      have hq : 2 + Real.log r ≤ -(Real.log ((1/r)/R) + t) := by
        rw [Real.log_div (by positivity) hRp.ne', one_div, Real.log_inv]
        linarith only [hl, ht.2, ell_window.1]
      have hsq : 10 + Real.log r ≤ (Real.log ((1/r)/R) + t)^2 / s^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ 2 + Real.log r) hq 2
        have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le hs 2)
          (show 0 ≤ 10 + Real.log r by linarith)
        linarith only [h₁,h₂,sq_nonneg (Real.log r),hx]
      calc
        _ = Real.exp (Real.log r + -((Real.log ((1/r)/R) + t)^2/s^2)) := by
          rw [Real.exp_add, Real.exp_log hrp]
        _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith only [hsq])
        _ ≤ _ := exp_neg_ten
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A rational upper bound independent of r. -/
def Row.reciprocalCap (w : Row) : ℝ :=
  w.p * (w.alpha * (1/20000) + (1/2)/3 * (w.z^2 * 2 + 2 * 3 / w.z))

lemma Row.used_reciprocal {w : Row} (hw : w.Regular) (hR : 16 ≤ w.R)
    (ha : 300 ≤ w.alpha) (hs : w.s ≤ 3/5) (hu : -2 ≤ w.u) (ht : -7/5 ≤ w.t)
    {r : ℝ} (hr : 1 ≤ r) : w.used (1/r) ≤ w.reciprocalCap := by
  have hsp := hw.2.2.2.2.2.1
  have hz := hw.2.2.2.2.2.2.2.1
  have hg := G_reciprocal hR hsp hs hr
  have hd := Row.D_reciprocal hu hr
  have he := Row.E_reciprocal hw hs ht hr
  have hD : 0 ≤ w.D (1/r) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hE : 0 ≤ w.E (1/r) :=
    mul_nonneg (div_nonneg (mul_nonneg hsp.le (Real.sqrt_nonneg _)) ell_pos.le)
      (Real.exp_pos _).le
  unfold Row.used Row.reciprocalCap
  apply mul_le_mul_of_nonneg_left _ hw.1.le
  apply add_le_add
  · rw [div_div_eq_mul_div, div_one, mul_assoc, mul_comm _ r]
    exact mul_le_mul (by linarith only [Row.M_le hw]) hg
      (mul_nonneg (zero_le_one.trans hr) (G_nn _ _)) (by linarith only [ha])
  · apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_div_of_nonneg_right (Row.B_half hw ha) (by norm_num)
    · exact add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hz.le)

/-- The four reciprocal charges use at most 95 percent of the budget. -/
theorem reciprocal_margin {r : ℝ} (hr : 1 ≤ r) : 1/10 ≤ m (1/r) := by
  have h₁ := Row.used_reciprocal regular1 (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [row1]) (by norm_num [row1]) (by norm_num [row1]) hr
  have h₂ := Row.used_reciprocal regular2 (by norm_num [row2]) (by norm_num [row2])
    (by norm_num [row2]) (by norm_num [row2]) (by norm_num [row2]) hr
  have h₃ := Row.used_reciprocal regular3 (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [row3]) (by norm_num [row3]) (by norm_num [row3]) hr
  have h₄ := Row.used_reciprocal regular4 (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4]) (by norm_num [row4]) hr
  have hcap : row1.reciprocalCap + row2.reciprocalCap +
      row3.reciprocalCap + row4.reciprocalCap ≤ 19/20 := by
    norm_num [Row.reciprocalCap, row1, row2, row3, row4]
  unfold m
  linarith only [hcap,h₁,h₂,h₃,h₄]

/-- This is the reciprocal input of the compact scalar reduction. -/
theorem reciprocal_nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ m (1/r) :=
  (by norm_num : (0:ℝ) ≤ 1/10).trans (reciprocal_margin hr)

end Peng.Cert
end

-- Near.lean
/-!
# The short interval next to one

Only the first three tabulated numerators can enter the interpolation.
A coarse common bound on the Gaussian contributions suffices here.
-/
noncomputable section
namespace Peng.Cert
open Finset Real MeasureTheory

private lemma first_three {i : ℕ} (hi : i ≤ 2) :
    (Peng.Table.ordinate i : ℝ) ≤ 350000000000 := by
  have hn : Peng.Table.ordinate i ≤ 350000000000 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h <;> subst i <;> decide +kernel
  exact_mod_cast hn

lemma interp_near {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 1 + 1/640) :
    interp r ≤ 7/20 := by
  have ha : address r = 1200*(r-1) := if_pos (by linarith : r < 2)
  have hi : ⌊address r⌋₊ ≤ 1 := by
    have hc := Nat.floor_le (show 0 ≤ address r by rw [ha]; linarith)
    have hlt : (⌊address r⌋₊ : ℝ) < 2 := by linarith only [hc, ha, hu]
    have hn : ⌊address r⌋₊ < 2 := by exact_mod_cast hlt
    omega
  have hmix (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ((1-t)*(Peng.Table.ordinate ⌊address r⌋₊ : ℝ) +
        t*(Peng.Table.ordinate (⌊address r⌋₊ + 1) : ℝ)) / 10^12 ≤ 7/20 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (first_three (i := ⌊address r⌋₊) (by omega)) (sub_nonneg.mpr ht')
    have h₂ := mul_le_mul_of_nonneg_left
      (first_three (i := ⌊address r⌋₊ + 1) (by omega)) ht
    linarith only [h₁, h₂]
  rw [interp, if_neg (by linarith : ¬640 ≤ r)]
  exact hmix _ (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

private lemma Row.B_near {w : Row} (hw : w.Regular) : w.B ≤ 7/10 := by
  have hs : (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j)) ≤ 1 := by
    rw [← Row.lam_sum hw]
    refine sum_le_sum fun j hj => mul_le_of_le_one_right (Row.lam_nonneg hw _) ?_
    apply Real.sqrt_le_one.mpr
    rw [← Row.lam_sum hw]
    exact single_le_sum (fun i _ => Row.lam_nonneg hw i) hj
  have hn := sum_nonneg (s := Icc 1 74) (fun i _ =>
    mul_nonneg (Row.lam_nonneg hw i) (Real.sqrt_nonneg (w.lam i)))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
  rw [Row.B_cube]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2)
    (show 0 ≤ gamma by norm_num [gamma])) ?_
  norm_num [gamma]

private lemma G_near {R s r : ℝ} (hR : 16 ≤ R) (hs : 0 < s) (hs' : s ≤ 3/5)
    (hr : 1 ≤ r) (hu : r ≤ 1 + 1/640) :
    G s (Real.log (r/R)) ≤ 1/20000 := by
  have hr₀ : 0 < r := by linarith
  have hR₀ : 0 < R := by linarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 16) hR
  rw [show (16:ℝ) = 2^(4:ℕ) by norm_num, Real.log_pow] at hl
  have hel := ell_window.1
  unfold ell at hel
  norm_num at hl
  unfold G
  apply (div_le_iff₀ ell_pos).mpr
  calc
    _ ≤ ∫ _ in -(ell/2)..ell/2, (1/20000:ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [ell_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      have hh : 2 ≤ -(Real.log (r/R) + t) := by
        rw [Real.log_div hr₀.ne' hR₀.ne']
        linarith only [hl, hel, Real.log_le_sub_one_of_pos hr₀, hu, ht.2, ell_window.2]
      apply le_trans _ exp_neg_ten
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 2
      rw [neg_sq] at hsq
      linarith only [hsq, pow_le_pow_left₀ hs.le hs' 2]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma Row.D_near {w : Row} {r : ℝ} (hu : w.u ≤ 0) (hr : 1 ≤ r) :
    w.D r ≤ 1 := by
  have hl := Real.log_nonneg hr
  have h₁ : max (1 - |Real.log r|/ell) 0 ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (abs_nonneg _) ell_pos.le)) zero_le_one
  have h₂ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu hl)
  exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)

private lemma Row.E_near {w : Row} {r : ℝ} (hw : w.Regular)
    (hs : w.s ≤ 3/5) (ht : w.t ≤ 0) (hr : 1 ≤ r) : w.E r ≤ 7/4 := by
  have hp := hw.2.2.2.2.2.1
  have hpi : Real.sqrt (2*Real.pi/3) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have ha : w.s * Real.sqrt (2*Real.pi/3) / ell ≤ 7/4 := by
    apply (div_le_iff₀ ell_pos).mpr
    linarith only [ell_window.1, mul_le_mul hs hpi (Real.sqrt_nonneg _) (by norm_num)]
  have he : w.t * Real.log r - 3*(Real.log r)^2 / (8*w.s^2) ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg ht (Real.log_nonneg hr)).trans (by positivity))
  exact (mul_le_mul ha (Real.exp_le_one_iff.mpr he) (Real.exp_pos _).le
    (by norm_num)).trans_eq (mul_one _)

private def Row.nearCap (w : Row) : ℝ :=
  w.p * (w.alpha*(1/20000) + (7/10)/3 * (w.z^2 + 2*(7/4)/w.z))

private lemma Row.near {w : Row} {r : ℝ} (hw : w.Regular) (hR : 16 ≤ w.R)
    (hs : w.s ≤ 3/5) (ht : w.t ≤ 0) (hu : w.u ≤ 0)
    (hr : 1 ≤ r) (hr' : r ≤ 1 + 1/640) : w.used r ≤ w.nearCap := by
  have hp := hw.2.2.2.2.2.1
  have hz := hw.2.2.2.2.2.2.2.1
  have ha : 0 ≤ w.alpha := by linarith only [hw.2.2.2.1]
  have hg := G_near hR hp hs hr hr'
  have he := Row.E_near hw hs ht hr
  have hd := Row.D_near hu hr
  have hn : 0 ≤ w.D r := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hE : 0 ≤ w.E r := mul_nonneg
    (div_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg _)) ell_pos.le) (Real.exp_pos _).le
  unfold Row.used Row.nearCap
  apply mul_le_mul_of_nonneg_left _ hw.1.le
  apply add_le_add
  · have hb := mul_le_mul (show w.M-1 ≤ w.alpha by linarith only [Row.M_le hw])
      hg (G_nn _ _) ha
    exact (div_le_iff₀ (by linarith : 0 < r)).mpr
      (hb.trans (le_mul_of_one_le_right (by positivity) hr))
  · apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_div_of_nonneg_right (Row.B_near hw) (by norm_num)
    · exact add_le_add (mul_le_of_le_one_right (sq_nonneg _) hd)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hz.le)

/-- Direct bound for the short interval omitted by the reciprocal grid. -/
theorem interp_le_m_near (r : ℝ) (hr : 1 ≤ r) (hu : r ≤ 1 + 1/640) : interp r ≤ m r := by
  have h₁ := Row.near regular1 (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [row1]) (by norm_num [row1]) hr hu
  have h₂ := Row.near regular2 (by norm_num [row2]) (by norm_num [row2])
    (by norm_num [row2]) (by norm_num [row2]) hr hu
  have h₃ := Row.near regular3 (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [row3]) (by norm_num [row3]) hr hu
  have h₄ := Row.near regular4 (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4]) hr hu
  have hc : row1.nearCap + row2.nearCap + row3.nearCap + row4.nearCap ≤ 4/5 := by
    norm_num [Row.nearCap, row1, row2, row3, row4]
  unfold m
  linarith only [interp_near hr hu, hc, h₁, h₂, h₃, h₄]

end Peng.Cert
end

namespace Peng.Cert
open OMA.S_arxiv_2606_27606
theorem bound_of_scalar (ok : ScalarTest)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  peng_2002927 (ok.compact interp_le_m_near reciprocal_nonneg)
    positive_shifts N x hx cut

end Peng.Cert

#check Peng.Cert.bound_of_scalar
#print axioms Peng.Cert.positive_shifts
#print axioms Peng.Cert.bound_of_scalar
