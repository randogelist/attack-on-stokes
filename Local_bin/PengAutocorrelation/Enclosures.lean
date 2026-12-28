import Coverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A mathematical specification of the local enclosures in replay/verify.py.
The mean-value proof works at a knot even if the two adjacent cells have
different derivatives there. It only uses derivatives in the open cell.
-/
noncomputable section
namespace Peng.Cert
open Real Set

/-- Direct lower enclosure, or a midpoint lower enclosure and a derivative bound. -/
def Enclosed (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ l : ℝ, 0 ≤ l ∧ ∀ x ∈ Icc a b, l ≤ f x) ∨
    (ContinuousOn f (Icc a b) ∧ DifferentiableOn ℝ f (Ioo a b) ∧
      ∃ d : ℝ, 0 ≤ d ∧ (∀ t ∈ Ioo a b, |deriv f t| ≤ d) ∧
        d*((b-a)/2) ≤ f ((a+b)/2))

lemma Enclosed.sound {f : ℝ → ℝ} {a b : ℝ} (h : Enclosed f a b)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ f x := by
  rcases h with ⟨l,hl,he⟩|⟨hc,hd,d,hp,hder,hm⟩
  · exact hl.trans (he x hx)
  have diff {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u < v)
      (hlen : v-u ≤ (b-a)/2) : |f v-f u| ≤ f ((a+b)/2) := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f huv
      (hc.mono (Icc_subset_Icc hu hv)) (hd.mono (Ioo_subset_Ioo hu hv))
    have hh := hder z (Ioo_subset_Ioo hu hv hz)
    have hne := sub_pos.mpr huv
    rw [he,abs_div,abs_of_pos hne] at hh
    exact ((div_le_iff₀ hne).mp hh).trans
      ((mul_le_mul_of_nonneg_left hlen hp).trans hm)
  rcases lt_trichotomy x ((a+b)/2) with hlt|heq|hgt
  · have hh := diff hx.1 (by linarith [hx.1,hx.2]) hlt (by linarith [hx.1])
    linarith only [(abs_le.mp hh).2]
  · rw [heq]
    exact (mul_nonneg hp (by linarith [hx.1,hx.2])).trans hm
  · have hh := diff (by linarith [hx.1,hx.2]) hx.2 hgt (by linarith [hx.2])
    linarith only [(abs_le.mp hh).1]

def slack (r : ℝ) : ℝ :=
  Real.sqrt (interp r * (m (r+1) - interp (r+1))) +
    Real.sqrt (m (1/r) * (m (1+1/r) - interp (1+1/r))) / (r * Real.sqrt r) +
    W r / scale r - demand r

def Cell (a b : ℝ) : Prop :=
  Enclosed (fun r => m r - interp r) a b ∧
  Enclosed (fun r => m (r+1) - interp (r+1)) a b ∧
  Enclosed (fun r => m (1/r)) a b ∧
  Enclosed (fun r => m (1+1/r) - interp (1+1/r)) a b ∧
  Enclosed slack a b

lemma Cell.sound {a b : ℝ} (h : Cell a b) {x : ℝ} (hx : x ∈ Icc a b) : Margins x :=
  ⟨sub_nonneg.mp (h.1.sound hx),sub_nonneg.mp (h.2.1.sound hx),h.2.2.1.sound hx,
    sub_nonneg.mp (h.2.2.2.1.sound hx), sub_nonneg.mp (h.2.2.2.2.sound hx)⟩

/-- The cover only needs a common endpoint between adjacent cells.
No assumptions about sorting or density are needed. -/
theorem piecewise (f : ℕ → ℝ) (n : ℕ) (h : ∀ i ≤ n, Cell (f i) (f (i+1))) :
    ∀ x ∈ Icc (f 0) (f (n+1)), Margins x := by
  induction n with
  | zero => exact fun _ hx => (h 0 le_rfl).sound hx
  | succ n ih =>
    intro x hx
    rcases le_total x (f (n+1)) with hl|hr
    · exact ih (fun i hi => h i (by omega)) x ⟨hx.1,hl⟩
    · exact (h (n+1) le_rfl).sound ⟨hr,hx.2⟩

end Peng.Cert
