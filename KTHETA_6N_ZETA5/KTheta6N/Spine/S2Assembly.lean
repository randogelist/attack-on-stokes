import KTheta6N.Spine.S2Identity
import KTheta6N.Spine.S2Values
import KTheta6N.Spine.S2Shifted

/-!
Candidate assembly of the small-prime entry bounds from four explicit
finite algebraic identities.  None of those identities is asserted here.
This file has not been compiled or axiom-audited.
-/

open Filter

namespace KTheta.SmallStep2.Assembly

noncomputable section

/-- Only retained positive poles and the shifted Newton nodes occur in the
entry estimates. -/
def RelevantNode (n a : ℕ) : Prop :=
  (n < a ∧ a ≤ 8*n) ∨
    ∃ m : ℕ, m ≤ 18*n+1 ∧ a = Shifted.shiftedNode n m

/-- Explicit algebraic formulas still to be proved for one index n.
The derivative formula is kept in the full range required by the existing
residue lemma; the other formulas are required only at relevant nodes. -/
def FiniteIdentities (n : ℕ) : Prop :=
  Identity.PoleDerivativeFormula (8*n) ∧
  (∀ a : ℕ, RelevantNode n a → Values.DenominatorBinomial n a) ∧
  (∀ a : ℕ, RelevantNode n a → ∀ i : Fin (6*n),
    i.val ≠ 0 → Values.RowBinomial i.val a) ∧
  (∀ m : ℕ, m ≤ 18*n+1 → Shifted.ShiftedDenominatorIdentity n m)

/-- The concrete algebraic identities imply the three previously audited
small-prime entry inputs.  The identities remain explicit hypotheses. -/
theorem entryInputs_of_finiteIdentities
    (n p : ℕ) [Fact p.Prime] (i j : Fin (6*n))
    (h : FiniteIdentities n) : SmallFocus.Assembly.EntryInputs n p i j := by
  have hW : ∀ a : ℕ, RelevantNode n a →
      Apery.VG p (SmallFocus.Residues.normalizedPullback n i j a) 0 := by
    intro a ha
    exact Values.normalizedPullback_integral_of_binomials n p i j a
      (h.2.1 a ha) (h.2.2.1 a ha i) (h.2.2.1 a ha j)
  have hid : SmallFocus.Residues.BinomialResidueIdentity n i j :=
    Identity.residue_identity_of_pole_derivative n h.1 i j
  have hret : ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (SmallFocus.Residues.normalizedPullback n i j a) 0 := by
    intro a ha ha8
    exact hW a (Or.inl ⟨ha, ha8⟩)
  have hres := SmallFocus.Residues.all_signed_of_binomial_identity_and_values
    n p i j hid hret
  have hraw : ∀ m ≤ 18*n+1, Apery.VG p
      ((Apery.pull (8*n) (Phase5Small.entryNumerator n i j)).eval
        ((Shifted.shiftedNode n m : ℕ) : ℚ) /
       (Apery.piPl (Apery.PlK (8*n))).eval
        ((Shifted.shiftedNode n m : ℕ) : ℚ))
      (-(2 * (Nat.log p (34*n+2) : ℚ))) := by
    intro m hm
    exact Shifted.raw_value_of_binomial_denominator n p m i j hm
      (h.2.2.2 m hm) (hW (Shifted.shiftedNode n m)
        (Or.inr ⟨m, hm, rfl⟩))
  exact ⟨hid, hret, Shifted.shifted_values_of_raw_and_residues n p i j hraw hres⟩

/-- Eventual validity of the four stated finite identities supplies the
previously audited small-prime coefficient premise. -/
theorem frozenSmall_of_finiteIdentities
    (h : ∀ᶠ n : ℕ in atTop, FiniteIdentities n) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply SmallFocus.Assembly.frozenSmall_of_inputs
  filter_upwards [h] with n hn
  intro p hp hcut i j
  letI : Fact p.Prime := ⟨hp⟩
  exact entryInputs_of_finiteIdentities n p i j hn

/-- The existing conditional irrationality theorem with the small-prime
input reduced to the explicit finite identities.  Its other five inputs
remain exactly as before. -/
theorem irrational_of_finiteIdentities
    (hsmall : ∀ᶠ n : ℕ in atTop, FiniteIdentities n)
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (htail : CustomChain.TailCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Phase9.Comparison.irrational_of_six_inputs
    (frozenSmall_of_finiteIdentities hsmall) hmiddle hhigh htail hconfig hmiddleRate

end
end KTheta.SmallStep2.Assembly
