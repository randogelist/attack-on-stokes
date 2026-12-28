import FourierCertificate
import ChordBivariate

/-! The two-stage interpolation rule used by the numerical certificate.
The nested interval and derivative witnesses remain proof obligations. -/
noncomputable section
namespace Peng.Fourier
open Peng.Chord OMA.S_arxiv_2606_27606

def ChordCertificate : Prop :=
  Cover (Rectangle margin (-3) 5) 1 5000

theorem compact_of_chords (h : ChordCertificate) : CompactScalar := by
  intro r s hr hu hs hv
  exact (rectangle_positive h (x := r) (y := s) ⟨hr.le,hu⟩ ⟨hs,hv⟩).le

theorem bound_of_chords (h : ChordCertificate)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200069 / 100000) * A N x * E3 N x :=
  peng_200069 (compact_of_chords h) N x hx cut

end Peng.Fourier
