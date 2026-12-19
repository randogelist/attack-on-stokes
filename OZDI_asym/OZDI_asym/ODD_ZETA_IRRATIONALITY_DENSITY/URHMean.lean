import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLogAverage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHReciprocal

/-!
# Logarithmic averages under the original seven contracts

Each object chooses its own prefix lengths. A single signed comparison
controls the whole prefix. No reflection or family extension is required.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

/-- A nonpositive mean on arbitrarily long prefixes suffices. -/
def ReciprocalMean (B R A : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, logAverage (reciprocalExcess B R A) n ≤ 0

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

theorem AxisReadout.iff_reciprocal_mean (W : AxisReadout Z B R A) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔ ReciprocalMean B R A := by
  constructor
  · intro h
    let u := reciprocalExcess B R A
    have hu : ∀ᶠ j in atTop, u j ≤ -1 := by
      filter_upwards [W.grows.eventually (eventually_ge_atTop 1)] with j hj
      have hz : axisKernel (B j) =ᵐ[W.divisor] (fun _ => 0) := by
        filter_upwards [W.support] with p hp
        obtain ⟨s,hs,he⟩ := hp
        simp [axisKernel,he,h s hs]
      have hgap : R j - A j = 0 := by
        rw [W.gap, integral_congr_ae hz, integral_zero]
      change B j * (B j * (R j - A j) - 1) ≤ -1
      rw [hgap, mul_zero, zero_sub, mul_neg, mul_one]
      exact neg_le_neg hj
    exact ((logAverage_eventually_lt hu (show (-1:ℝ) < 0 by norm_num)).mono
      fun _ hn => hn.le).frequently
  · intro h s hs
    by_contra hn
    obtain ⟨ε,hε,he⟩ := W.reciprocal_excess_eventual hs hn
    have ht := logAverage_eventually_gt (he.mono fun _ hj => hj.le) hε
    unfold ReciprocalMean at h
    obtain ⟨n,h₁,h₂⟩ := (h.and_eventually ht).exists
    exact h₁.not_gt h₂

section Selected

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}

/-- The two original readout families can stay independent. -/
theorem selected_iff_reciprocal_means (C : DownwardProviders selectedFamilies)
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (M : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g, ReciprocalMean (bG g) (fG g) (aG g)) ∧
      (∀ m, ReciprocalMean (bM m) (fM m) (aM m)) :=
  (selected_iff_grand_motivic C).trans
    (and_congr (forall_congr' fun g => (G g).iff_reciprocal_mean)
      (forall_congr' fun m => (M m).iff_reciprocal_mean))

theorem selected_iff_reciprocal (C : DownwardProviders selectedFamilies)
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (M : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, reciprocalExcess (bG g) (fG g) (aG g) j ≤ ε) ∧
      (∀ m, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, reciprocalExcess (bM m) (fM m) (aM m) j ≤ ε) :=
  (selected_iff_grand_motivic C).trans
    (and_congr (forall_congr' fun g => (G g).iff_reciprocal)
      (forall_congr' fun m => (M m).iff_reciprocal))

end Selected

#print axioms AxisReadout.iff_reciprocal_mean
#print axioms selected_iff_reciprocal_means
#print axioms selected_iff_reciprocal

end Secondgen.Admission.OddURH

end
