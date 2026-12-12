import KTheta6N.Spine.SmallResidues
import KTheta6N.Spine.SmallPolynomial
import KTheta6N.Spine.P9Comparison

/-!
Candidate assembly for the first, small-prime coefficient input. The exact
binomial residue identity, p-integrality of normalized pullback values, and
the shifted polynomial-part value bounds remain explicit premises. No Lean
compiler has checked these declarations.
-/

open Filter

namespace KTheta.SmallFocus.Assembly

noncomputable section

/-- The three still-open estimates for one concrete matrix entry. -/
def EntryInputs (n p : ℕ) (i j : Fin (6*n)) : Prop :=
  Residues.BinomialResidueIdentity n i j ∧
  (∀ a : ℕ, n < a → a ≤ 8*n →
    Apery.VG p (Residues.normalizedPullback n i j a) 0) ∧
  (∀ m ≤ 18*n+1,
    Apery.VG p ((PolynomialPart.concretePart n i j).eval
      (((8*n+1 : ℕ) : ℚ) + m))
      (-(2 * (Nat.log p (34*n+2) : ℚ))))

/-- These inputs hold for every concrete entry in the actual small band. -/
def SmallInputs : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n →
    ∀ i j : Fin (6*n), EntryInputs n p i j

/-- The three entry inputs imply the required matrix-entry depth. -/
theorem entry_depth_of_inputs (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n)) (h : EntryInputs n p i j) :
    Apery.GV p (Phase3Small.concreteMatrix n i j)
      (CustomSmallEntry.entryDepth n p) := by
  exact PolynomialPart.concrete_entry_of_shifted_values_and_residues n p i j
    h.2.2 (Residues.all_signed_of_binomial_identity_and_values n p i j h.1 h.2.1)

/-- The uniform entry inputs imply the existing small-coefficient premise. -/
theorem frozenSmall_of_inputs (h : SmallInputs) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply Phase5Small.frozenSmall_of_matrix_entry_depth
  filter_upwards [h] with n hn
  intro p hp hcut i j
  letI : Fact p.Prime := ⟨hp⟩
  exact entry_depth_of_inputs n p i j (hn p hp hcut i j)

/-- Conditional root with the small-prime input expressed through the
three concrete estimates above. The other five root inputs remain explicit. -/
theorem irrational_of_small_inputs
    (hsmall : SmallInputs)
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (htail : CustomChain.TailCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Phase9.Comparison.irrational_of_six_inputs
    (frozenSmall_of_inputs hsmall) hmiddle hhigh htail hconfig hmiddleRate

end
end KTheta.SmallFocus.Assembly
