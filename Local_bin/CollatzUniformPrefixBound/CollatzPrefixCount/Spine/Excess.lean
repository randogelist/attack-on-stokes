import CollatzPrefixCount.Spine.Mix
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ConditionalClosure.Reciprocal20
open CollatzAP
open scoped BigOperators

/-- All starts in a fiber of the t-step orbit. -/
def fiber (t Z y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter (fun n => orbit t n = y)

/-- Truncated subtraction implements the positive part. -/
def excess (t Z : ℕ) : ℕ :=
  ∑ y ∈ (Finset.Icc 1 Z).image (orbit t),
    (3 * ((fiber t Z y).filter (fun n => n % 3 = 2)).card - (fiber t Z y).card)

/-- Each (t,Z) comparison is finite. Uniformity in t is the open Lean input. -/
def IntegerMix (m : ℕ) : Prop :=
  ∃ L : ℕ, ∀ t Z : ℕ, 4 ^ t ≤ Z → Z ≤ 2 * 9^(t+1) →
    (t+1)^m * excess t Z ≤ L * Z

/-- The excess controls every test on the endpoint, including noncomputable ones. -/
theorem excess_controls (p : ℕ → Prop) (t Z : ℕ) :
    3 * prefixCount (fun n => marked t p n ∧ n % 3 = 2) Z ≤
      prefixCount (marked t p) Z + excess t Z := by
  classical
  let I := Finset.Icc 1 Z
  let J := I.image (orbit t)
  let members := fun (q : ℕ → Prop) => I.filter q
  have hsub (q : ℕ → Prop) : members q ⊆ I := Finset.filter_subset _ _
  have mem (q : ℕ → Prop) (n : ℕ) : n ∈ members q ↔ n ∈ I ∧ q n := by
    unfold members
    rw [Finset.mem_filter]
  let A := members (marked t p)
  let B := members (fun n => marked t p n ∧ n % 3 = 2)
  have hc (S : Finset ℕ) (hS : S ⊆ I) :
      S.card = ∑ y ∈ J, (S.filter (fun n => orbit t n = y)).card :=
    Finset.card_eq_sum_card_fiberwise (f := orbit t) (t := J)
      (fun _ hn => Finset.mem_image_of_mem _ (hS hn))
  change 3 * B.card ≤ A.card + excess t Z
  rw [hc B (hsub _), hc A (hsub _)]
  unfold excess
  dsimp only [J, I]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : p y
  · have ha : A.filter (fun n => orbit t n = y) = fiber t Z y := by
      ext n
      simp only [A, mem, I, fiber, Finset.mem_filter, marked]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    have hb : B.filter (fun n => orbit t n = y) =
        (fiber t Z y).filter (fun n => n % 3 = 2) := by
      ext n
      simp only [B, mem, I, fiber, Finset.mem_filter, marked]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    rw [ha, hb]
    omega
  · have hb : B.filter (fun n => orbit t n = y) = ∅ := by
      ext n
      simp only [B, mem, I, Finset.mem_filter, marked, Finset.notMem_empty]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    rw [hb, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- Mark exactly those fibers where the class 2 contributes a surplus. -/
def surplus (t Z y : ℕ) : Prop :=
  (fiber t Z y).card < 3 * ((fiber t Z y).filter (fun n => n % 3 = 2)).card

theorem excess_attained (t Z : ℕ) :
    3 * prefixCount (fun n => marked t (surplus t Z) n ∧ n % 3 = 2) Z =
      prefixCount (marked t (surplus t Z)) Z + excess t Z := by
  classical
  let I := Finset.Icc 1 Z
  let J := I.image (orbit t)
  let members := fun (q : ℕ → Prop) => I.filter q
  have hsub (q : ℕ → Prop) : members q ⊆ I := Finset.filter_subset _ _
  have mem (q : ℕ → Prop) (n : ℕ) : n ∈ members q ↔ n ∈ I ∧ q n := by
    unfold members
    rw [Finset.mem_filter]
  let A := members (marked t (surplus t Z))
  let B := members (fun n => marked t (surplus t Z) n ∧ n % 3 = 2)
  have hc (S : Finset ℕ) (hS : S ⊆ I) :
      S.card = ∑ y ∈ J, (S.filter (fun n => orbit t n = y)).card :=
    Finset.card_eq_sum_card_fiberwise (f := orbit t) (t := J)
      (fun _ hn => Finset.mem_image_of_mem _ (hS hn))
  change 3 * B.card = A.card + excess t Z
  rw [hc B (hsub _), hc A (hsub _)]
  unfold excess
  dsimp only [J, I]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases hy : surplus t Z y
  · have ha : A.filter (fun n => orbit t n = y) = fiber t Z y := by
      ext n
      simp only [A, mem, I, fiber, Finset.mem_filter, marked]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    have hb : B.filter (fun n => orbit t n = y) =
        (fiber t Z y).filter (fun n => n % 3 = 2) := by
      ext n
      simp only [B, mem, I, fiber, Finset.mem_filter, marked]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    rw [ha, hb]
    unfold surplus at hy
    omega
  · have ha : A.filter (fun n => orbit t n = y) = ∅ := by
      ext n
      simp only [A, mem, I, Finset.mem_filter, marked, Finset.notMem_empty]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    have hb : B.filter (fun n => orbit t n = y) = ∅ := by
      ext n
      simp only [B, mem, I, Finset.mem_filter, marked, Finset.notMem_empty]
      by_cases hn : orbit t n = y <;> simp [hn, hy]
    rw [ha, hb, Finset.card_empty]
    unfold surplus at hy
    omega

theorem integer_to_mix {m : ℕ} (hi : IntegerMix m) :
    ∃ D : ℝ, 0 ≤ D ∧ TernaryMix m D := by
  obtain ⟨L, h⟩ := hi
  refine ⟨L, Nat.cast_nonneg L, ?_⟩
  intro t Z hl hu p
  have he : (excess t Z : ℝ) ≤ L * (Z : ℝ) / ((t : ℝ) + 1)^m := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h t Z hl hu
  have hc : 3 * (prefixCount (fun n => marked t p n ∧ n % 3 = 2) Z : ℝ) ≤
      (prefixCount (marked t p) Z : ℝ) + (excess t Z : ℝ) := by
    exact_mod_cast excess_controls p t Z
  exact hc.trans (add_le_add le_rfl he)

end ConditionalClosure.Reciprocal20
