import RHRed.GIGAGP.Spine.TableProduct

/-!
# The M149 prime-product comparison as a family of GIGA_GP instances

The arithmetic search checks the diagonal q + n = s at stage s. It uses
the original comparison directly, so it never needs to construct 2 ^ A.
The singleton table is an exact mathematical encoding of that comparison.

The last theorem separates the blank-tape implementation obligations from
the arithmetic proof. No transition table or fixed-scalar CX admission is
assumed in the results about the diagonal search itself.
-/

set_option autoImplicit false

namespace GPArithmetic.M149

/-- The weighted product includes exactly the primes q*j+1 with 1 ≤ j ≤ t. -/
def U (q t : ℕ) : ℕ :=
  ∏ j ∈ (Finset.Icc 1 t).filter (fun j => Nat.Prime (q * j + 1)),
    (q * j + 1) ^ (t - j)

def A (q n : ℕ) : ℕ := U q (2 * n ^ 2)
def B (q n : ℕ) : ℕ := U q (n * (n + q)) ^ 4

def Admissible (q n : ℕ) : Prop := 2 ≤ q ∧ (q + n) % 2 = 0

def Comparisons : Prop :=
  ∀ q n : ℕ, Admissible q n → A q n ≤ B q n

def AllGIGA : Prop :=
  ∀ q n : ℕ, Admissible q n →
    GIGA_GP (2 ^ A q n) (Finsupp.single 2 (B q n))

/-- The encoded denominator is positive and the table is supported on primes. -/
theorem valid_input (a b : ℕ) :
    0 < (2 : ℕ) ^ a ∧ ∀ p ∈ (Finsupp.single 2 b : ℕ →₀ ℕ).support, Nat.Prime p := by
  refine ⟨Nat.two_pow_pos a, ?_⟩
  intro p hp
  have he : p = 2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  exact he.symm ▸ Nat.prime_two

/-- Also covers b = 0, when the support is empty and the product is one. -/
theorem single_two_iff (a b : ℕ) :
    GIGA_GP (2 ^ a) (Finsupp.single 2 b) ↔ a ≤ b := by
  have hc : C (Finsupp.single 2 b) = 2 ^ b :=
    Finsupp.prod_single_index (a := (2 : ℕ)) (b := b)
      (h := fun (p e : ℕ) => p ^ e) (pow_zero _)
  rw [GIGA_GP, hc]
  exact Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))

/-- Both directions hold uniformly, with no hypothesis about GRH. -/
theorem comparisons_iff_allGIGA : Comparisons ↔ AllGIGA := by
  unfold Comparisons AllGIGA
  simp only [single_two_iff]

/-- Search one finite diagonal. Strict reversal is the only success condition. -/
def scan (s : ℕ) : Bool :=
  (List.range (s + 1)).any fun q =>
    let n := s - q
    decide ((2 ≤ q ∧ (q + n) % 2 = 0) ∧ B q n < A q n)

def SearchHalts : Prop := ∃ s : ℕ, scan s = true

/-- Every success is genuine and every counterexample is visited at q+n. -/
theorem searchHalts_iff :
    SearchHalts ↔ ∃ q n : ℕ, Admissible q n ∧ B q n < A q n := by
  simp only [SearchHalts, scan, List.any_eq_true, List.mem_range, decide_eq_true_iff,
    Admissible]
  constructor
  · rintro ⟨s, q, _, h⟩
    exact ⟨q, s - q, h⟩
  · rintro ⟨q, n, h⟩
    refine ⟨q + n, q, Nat.lt_succ_of_le (Nat.le_add_right q n), ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact h

theorem search_nonhalt_iff_allGIGA : (¬ SearchHalts) ↔ AllGIGA := by
  rw [searchHalts_iff, ← comparisons_iff_allGIGA]
  constructor
  · intro h q n hqn
    exact le_of_not_gt (fun hlt => h ⟨q, n, hqn, hlt⟩)
  · rintro h ⟨q, n, hqn, hlt⟩
    exact (not_lt_of_ge (h q n hqn)) hlt

/-- Instantiate with the actual machine's blank-tape halting proposition
once soundness and completeness of its implementation have been proved. -/
theorem machine_nonhalt_iff_allGIGA {haltsOnBlank : Prop}
    (sound : haltsOnBlank → ∃ q n : ℕ, Admissible q n ∧ B q n < A q n)
    (complete : ∀ q n : ℕ, Admissible q n → B q n < A q n → haltsOnBlank) :
    (¬ haltsOnBlank) ↔ AllGIGA := by
  have h : haltsOnBlank ↔ SearchHalts := by
    rw [searchHalts_iff]
    refine ⟨sound, ?_⟩
    rintro ⟨q, n, hqn, hlt⟩
    exact complete q n hqn hlt
  exact (not_congr h).trans search_nonhalt_iff_allGIGA

#print axioms comparisons_iff_allGIGA
#print axioms search_nonhalt_iff_allGIGA
#print axioms machine_nonhalt_iff_allGIGA

end GPArithmetic.M149
