import CX_01_OZDI.Spine.RR12_NativeSineAPI
import CX_01_OZDI.Spine.RR08_NativeJet

noncomputable section
namespace CX01OZDI

-- Explicit API obligations, not axioms. The real-axis derivative argument
-- is documented in PRELEAN_R64.txt.
def RRRealAxis (f : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, 1 < x → (f (x : ℂ)).im = 0

def RRZetaAxisStep : Prop :=
  ∀ m : ℕ, RRRealAxis (iteratedDeriv m riemannZeta) →
    RRRealAxis (iteratedDeriv (m + 1) riemannZeta)

theorem rr_axis_induction (h0 : RRRealAxis riemannZeta)
    (hs : RRZetaAxisStep) (m : ℕ) :
    RRRealAxis (iteratedDeriv m riemannZeta) := by
  induction m with
  | zero => simpa using h0
  | succ m ih => exact hs m ih

theorem rr_native_jet_of_axis (h0 : RRRealAxis riemannZeta)
    (hs : RRZetaAxisStep) : RRRealJet := by
  intro i
  have hx : (1 : ℝ) < 2 * (i.1 : ℝ) + 3 := by
    have hn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have h := rr_axis_induction h0 hs i.2 (2 * (i.1 : ℝ) + 3) hx
  simpa [OZDI.jet] using h

end CX01OZDI
