import PrimeHarness.Spine.PolynomialCodes

/-!
The nonnegative coefficient simplex. A code represents only the positive
powers of the input. Its integer offset is handled by the residue test.
-/
set_option autoImplicit false

namespace PrimeHarness

open Polynomial

/-- At stage d, keep the nonnegative digits with total mass at most d. -/
abbrev MassCode (d : ℕ) :=
  {a : PolyCode d // (∀ i, d ≤ (a i).val) ∧ (∑ i, ((a i).val - d)) ≤ d}

noncomputable def massValue (y : ℝ) (d : ℕ) (a : MassCode d) : ℝ :=
  polyValue y d a.val

theorem mass_exact (y : ℝ) :
    Transcendental ℤ y → ∀ d : ℕ, ∀ a b : MassCode d, a ≠ b → ∀ k : ℤ,
      massValue y d a - massValue y d b ≠ (k : ℝ) := by
  intro ht d a b hab k
  exact poly_exact y ht d a.val b.val (fun h => hab (Subtype.ext h)) k

private def codeOfMass (d : ℕ) (f : Fin d → ℕ) (h : (∑ i, f i) ≤ d) :
    MassCode d :=
  let a : PolyCode d := fun i =>
    ⟨d + f i, by
      have hi : f i ≤ d :=
        (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
      omega⟩
  ⟨a, by
    constructor
    · intro i
      change d ≤ d + f i
      exact Nat.le_add_right _ _
    · change (∑ i, (d + f i - d)) ≤ d
      simpa only [Nat.add_sub_cancel_left] using h⟩

private theorem codeOfMass_coeff (d : ℕ) (f : Fin d → ℕ) (h : (∑ i, f i) ≤ d)
    (i : Fin d) :
    (polyBody d (codeOfMass d f h).val).coeff i.val = (f i : ℤ) := by
  rw [body_coeff]
  change ((d + f i : ℕ) : ℤ) - d = (f i : ℤ)
  omega

private noncomputable def sideMass (P : Polynomial ℤ) (f : ℤ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), f (P.coeff i)

private theorem sideMass_eq (P : Polynomial ℤ) (f : ℤ → ℕ) (hf : f 0 = 0)
    (d : ℕ) (hd : P.natDegree + 1 ≤ d) :
    (∑ i : Fin d, f (P.coeff i.val)) = sideMass P f := by
  calc
    _ = ∑ i ∈ Finset.range d, f (P.coeff i) :=
      (Finset.sum_range (n := d) (fun i => f (P.coeff i))).symm
    _ = _ := by
      symm
      unfold sideMass
      apply Finset.sum_subset
      · intro i hi
        exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hd)
      · intro i _ hi
        rw [Finset.mem_range] at hi
        rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega), hf]

/-- Splitting coefficients by sign yields a pair of simplex codes at every
stage beyond the degree and both masses. -/
theorem mass_coverage (P : Polynomial ℤ) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∃ a b : MassCode d,
      polyBody d a.val - polyBody d b.val = P := by
  refine ⟨max (P.natDegree + 1) (max (sideMass P Int.toNat)
    (sideMass P (fun z => (-z).toNat))), ?_⟩
  intro d hd
  obtain ⟨hdeg, hs⟩ := max_le_iff.mp hd
  obtain ⟨hp, hn⟩ := max_le_iff.mp hs
  let pos : Fin d → ℕ := fun i => (P.coeff i.val).toNat
  let neg : Fin d → ℕ := fun i => (-(P.coeff i.val)).toNat
  have hp' : (∑ i, pos i) ≤ d :=
    (sideMass_eq P Int.toNat rfl d hdeg).le.trans hp
  have hn' : (∑ i, neg i) ≤ d :=
    (sideMass_eq P (fun z => (-z).toNat) (by simp) d hdeg).le.trans hn
  refine ⟨codeOfMass d pos hp', codeOfMass d neg hn', ?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_sub]
  by_cases hi : i < d
  · have h₁ : (polyBody d (codeOfMass d pos hp').val).coeff i =
        ((P.coeff i).toNat : ℤ) := codeOfMass_coeff d pos hp' ⟨i, hi⟩
    have h₂ : (polyBody d (codeOfMass d neg hn').val).coeff i =
        ((-(P.coeff i)).toNat : ℤ) := codeOfMass_coeff d neg hn' ⟨i, hi⟩
    rw [h₁, h₂]
    omega
  · have hdi : d ≤ i := le_of_not_gt hi
    rw [body_above d (codeOfMass d pos hp').val i hdi,
      body_above d (codeOfMass d neg hn').val i hdi, sub_zero,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega)]

theorem mass_obstruction (y : ℝ) :
    ¬ Transcendental ℤ y → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ∃ a b : MassCode d, a ≠ b ∧ ∃ k : ℤ,
        massValue y d a - massValue y d b = (k : ℝ) := by
  intro ht
  have halg : IsAlgebraic ℤ y := by
    by_contra hn
    exact ht hn
  obtain ⟨P, hp, hz⟩ := halg
  obtain ⟨D, hD⟩ := mass_coverage P
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨a, b, he⟩ := hD d hd
  refine ⟨a, b, ?_, 0, ?_⟩
  · intro hab
    subst b
    rw [sub_self] at he
    exact hp he.symm
  · unfold massValue polyValue
    rw [← map_sub, ← mul_sub, he, map_mul, hz, mul_zero, Int.cast_zero]

end PrimeHarness
