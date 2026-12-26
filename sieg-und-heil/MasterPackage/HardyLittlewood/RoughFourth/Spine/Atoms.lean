import MasterPackage.HardyLittlewood.RoughFourth.Spine.Calibration

/-!
# Exact outcomes in the finite Bernoulli model

All probabilities below prescribe the selected set completely. In
particular the unselected primes in the ambient set still contribute
their factors to the mass of each singleton and each pair.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

def odds (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1 / ((p : ℝ) - 1)

/-- Selecting one new element replaces its exclusion factor by 1/p. -/
theorem law_insert {s t : Finset ℕ} {p : ℕ} (hp : 1 < p)
    (hps : p ∈ s) (hpt : p ∉ t) :
    law s (insert p t) = law s t * (1 / ((p : ℝ) - 1)) := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hdiff : s \ t = insert p (s \ insert p t) := by
    ext q
    by_cases hq : q = p
    · subst q
      simp [hps, hpt]
    · simp [hq]
  have hnot : p ∉ s \ insert p t := by simp
  unfold law
  rw [Finset.prod_insert hpt, hdiff, Finset.prod_insert hnot]
  field_simp [hp0, hp1] <;> ring

theorem law_single {s : Finset ℕ} {p : ℕ} (hp : 1 < p) (hps : p ∈ s) :
    law s {p} = law s ∅ * (1 / ((p : ℝ) - 1)) := by
  simpa using law_insert (t := ∅) hp hps (by simp)

theorem law_pair {s : Finset ℕ} {q p : ℕ} (hq : 1 < q) (hp : 1 < p)
    (hqs : q ∈ s) (hps : p ∈ s) (hqp : q < p) :
    law s {q, p} =
      law s ∅ * (1 / ((q : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := by
  have hn : q ∉ ({p} : Finset ℕ) := by simp [hqp.ne]
  rw [law_insert hq hqs hn, law_single hp hps]
  ring

/-- Retain the empty outcome and the exact singletons indexed by A. -/
theorem expect_single_lower {s A : Finset ℕ} {f : Finset ℕ → ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hA : A ⊆ s) (h0 : f ∅ = 1)
    (ha : ∀ p ∈ A, 1 ≤ f {p}) (hn : ∀ t ∈ s.powerset, 0 ≤ f t) :
    law s ∅ * (1 + odds A) ≤ expect s f := by
  let g : Finset ℕ → ℝ := fun t => law s t * f t
  let singles : Finset (Finset ℕ) := A.image (fun p => {p})
  have hne : (∅ : Finset ℕ) ∉ singles := by
    intro ht
    obtain ⟨p, _, heq⟩ := Finset.mem_image.mp ht
    have hmem : p ∈ (∅ : Finset ℕ) := by rw [← heq]; simp
    exact Finset.notMem_empty p hmem
  have hsub : insert ∅ singles ⊆ s.powerset := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht'
      exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (hA hp))
  have himage : (∑ t ∈ singles, g t) = ∑ p ∈ A, g {p} := by
    unfold singles
    apply Finset.sum_image
    intro p _ q _ heq
    change ({p} : Finset ℕ) = {q} at heq
    have hmem : p ∈ ({q} : Finset ℕ) := by rw [← heq]; simp
    exact Finset.mem_singleton.mp hmem
  calc
    law s ∅ * (1 + odds A) =
        g ∅ + ∑ p ∈ A, law s ∅ * (1 / ((p : ℝ) - 1)) := by
      simp only [g, h0, odds, mul_add, mul_one, Finset.mul_sum]
    _ ≤ g ∅ + ∑ p ∈ A, g {p} := by
      refine add_le_add le_rfl ?_
      refine Finset.sum_le_sum ?_
      intro p hp
      rw [← law_single (hs p (hA hp)) (hA hp)]
      exact le_mul_of_one_le_right (law_nonneg s {p}) (ha p hp)
    _ = ∑ t ∈ insert ∅ singles, g t := by rw [Finset.sum_insert hne, himage]
    _ ≤ expect s f := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t ht _ => mul_nonneg (law_nonneg s t) (hn t ht))

/-- A fixed ordering makes the map from the rectangle to unordered pairs
injective. There is no symmetry factor in this bound. -/
theorem expect_pairs_lower {s A B : Finset ℕ} {f : Finset ℕ → ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hA : A ⊆ s) (hB : B ⊆ s)
    (hab : ∀ q ∈ A, ∀ p ∈ B, q < p) (h0 : f ∅ = 0)
    (ha : ∀ q ∈ A, ∀ p ∈ B, 1 ≤ f {q, p})
    (hn : ∀ t ∈ s.powerset, t ≠ ∅ → 0 ≤ f t) :
    law s ∅ * (odds A * odds B) ≤ expect s f := by
  let g : Finset ℕ → ℝ := fun t => law s t * f t
  let mark : ℕ × ℕ → Finset ℕ := fun x => {x.1, x.2}
  let pairs := (A.product B).image mark
  have hinj : Set.InjOn mark (↑(A.product B) : Set (ℕ × ℕ)) := by
    rintro ⟨q, p⟩ hqp ⟨r, l⟩ hrl heq
    change (q, p) ∈ A.product B at hqp
    change (r, l) ∈ A.product B at hrl
    obtain ⟨hq, hp⟩ := Finset.mem_product.mp hqp
    obtain ⟨hr, hl⟩ := Finset.mem_product.mp hrl
    change ({q, p} : Finset ℕ) = {r, l} at heq
    have hq' : q ∈ ({r, l} : Finset ℕ) := by rw [← heq]; simp
    have hp' : p ∈ ({r, l} : Finset ℕ) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq' hp'
    exact Prod.ext (hq'.resolve_right (hab q hq l hl).ne)
      (hp'.resolve_left (hab r hr p hp).ne')
  have hsub : pairs ⊆ s.powerset := by
    intro t ht
    obtain ⟨⟨q, p⟩, hqp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hq, hp⟩ := Finset.mem_product.mp hqp
    apply Finset.mem_powerset.mpr
    intro k hk
    change k ∈ ({q, p} : Finset ℕ) at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hA hq
    · exact hB hp
  have himage : (∑ t ∈ pairs, g t) = ∑ q ∈ A, ∑ p ∈ B, g {q, p} := by
    unfold pairs
    rw [Finset.sum_image hinj]
    exact Finset.sum_product A B (fun x => g (mark x))
  have hnonneg : ∀ t ∈ s.powerset, 0 ≤ g t := by
    intro t ht
    change 0 ≤ law s t * f t
    apply mul_nonneg (law_nonneg s t)
    by_cases he : t = ∅
    · simp [he, h0]
    · exact hn t ht he
  have hleft : law s ∅ * odds A =
      ∑ q ∈ A, law s ∅ * (1 / ((q : ℝ) - 1)) := by
    unfold odds
    rw [Finset.mul_sum]
  calc
    law s ∅ * (odds A * odds B) =
        ∑ q ∈ A, ∑ p ∈ B,
          law s ∅ * (1 / ((q : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := by
      rw [← mul_assoc, hleft, Finset.sum_mul]
      simp only [odds, Finset.mul_sum]
    _ ≤ ∑ q ∈ A, ∑ p ∈ B, g {q, p} := by
      refine Finset.sum_le_sum ?_
      intro q hq
      refine Finset.sum_le_sum ?_
      intro p hp
      rw [← law_pair (hs q (hA hq)) (hs p (hB hp)) (hA hq) (hB hp) (hab q hq p hp)]
      exact le_mul_of_one_le_right (law_nonneg s {q, p}) (ha q hq p hp)
    _ = ∑ t ∈ pairs, g t := himage.symm
    _ ≤ expect s f := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hnonneg t ht)

end MasterPackage.HardyLittlewood.RoughFourth
