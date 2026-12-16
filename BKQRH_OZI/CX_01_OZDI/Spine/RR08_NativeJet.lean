import CX_01_OZDI.Spine.RR07_RealCoefficients

noncomputable section
namespace CX01OZDI

-- Explicit source-identification obligation; not an axiom.
def RRNativeJetSeries : Prop :=
  ∀ i : Index, OZDI.jet i =
    ((∑' n : ℕ, (-Real.log ((n : ℝ) + 1)) ^ i.2 /
      ((n : ℝ) + 1) ^ (2 * i.1 + 3) : ℝ) : ℂ)

theorem rr_real_jet_of_series (h : RRNativeJetSeries) : RRRealJet := by
  intro i
  rw [h i]
  exact Complex.ofReal_im _

-- Alternative interface for a native reflection theorem.
theorem rr_real_jet_of_star
    (h : ∀ i : Index, star (OZDI.jet i) = OZDI.jet i) : RRRealJet := by
  intro i
  have hi := congrArg Complex.im (h i)
  change -(OZDI.jet i).im = (OZDI.jet i).im at hi
  linarith

end CX01OZDI
