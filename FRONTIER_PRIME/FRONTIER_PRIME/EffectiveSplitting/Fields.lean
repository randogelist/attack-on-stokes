import FRONTIER_PRIME.Spine.Kummer

/-!
# Canonical fields for the split-prime estimates

The degree, discriminant and zero law all refer to the same splitting field
of the polynomial defining the restricted family.
-/

noncomputable section
namespace FrontierPrime.ES

abbrev KField (m n : ℕ) := (kummerPolynomial m n).SplittingField

instance (priority := low) kFieldNumberField (m n : ℕ) : NumberField (KField m n) :=
  NumberField.of_module_finite ℚ (kummerPolynomial m n).SplittingField

def degreeK (m n : ℕ) : ℕ := Module.finrank ℚ (KField m n)

def logDiscK (m n : ℕ) : ℝ := Real.log |(NumberField.discr (KField m n) : ℝ)|

-- The canonical polynomial construction and the number-field hypothesis
-- may supply their rational algebra structures through different instances.
private theorem split_transport {K : Type} [Field K] {A B : Algebra ℚ K}
    {f : Polynomial ℚ} (hs : @Polynomial.IsSplittingField ℚ K _ _ A f) :
    @Polynomial.IsSplittingField ℚ K _ _ B f := by
  rw [Subsingleton.elim B A]
  exact hs

theorem field_line (h : KummerLaw) {m n : ℕ} (hm : 2 ≤ m) (he : 2 ∣ m)
    (hn : 1 ≤ n) (hs : Squarefree n) (hc : Nat.Coprime n m) :
    TheEndOfRH.DedekindFieldRH (KField m n) := by
  refine h m n hm he hn hs hc (KField m n) ?_
  exact split_transport (Polynomial.IsSplittingField.splittingField (kummerPolynomial m n))

theorem logDisc_nonneg (m n : ℕ) : 0 ≤ logDiscK m n := by
  have hpos : (0 : ℤ) < |NumberField.discr (KField m n)| :=
    abs_pos.mpr (NumberField.discr_ne_zero (KField m n))
  have hone : (1 : ℤ) ≤ |NumberField.discr (KField m n)| := by omega
  unfold logDiscK
  apply Real.log_nonneg
  exact_mod_cast hone

end FrontierPrime.ES
end
