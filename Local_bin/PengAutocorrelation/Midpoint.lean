import Square
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Local certificate condition used by the single-test checker. -/
noncomputable section
namespace Peng.Cert
open Set

def MidCheck (a b : ℝ) : Prop :=
  0 < test ((a+b)/2) ∧ ContinuousOn test (Icc a b) ∧ DifferentiableOn ℝ test (Ioo a b) ∧
  ∀ x ∈ Ioo a b, |deriv test x| * ((b-a)/2) < test ((a+b)/2)

lemma MidCheck.sound {a b : ℝ} (h : MidCheck a b) {x : ℝ} (hx : x ∈ Icc a b) :
    0 < test x := by
  obtain ⟨hpos,hc,hd,hm⟩ := h
  have hab := hx.1.trans hx.2
  have diff {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u < v)
      (hlen : v-u ≤ (b-a)/2) : |test v-test u| < test ((a+b)/2) := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope test huv
      (hc.mono (Icc_subset_Icc hu hv)) (hd.mono (Ioo_subset_Ioo hu hv))
    have hh := hm z (Ioo_subset_Ioo hu hv hz)
    have hne := sub_pos.mpr huv
    have hu' := (mul_le_mul_of_nonneg_left hlen (abs_nonneg (deriv test z))).trans_lt hh
    rwa [he,abs_div,abs_of_pos hne,div_mul_cancel₀ _ hne.ne'] at hu'
  rcases lt_trichotomy x ((a+b)/2) with hlt|heq|hgt
  · have hh := diff hx.1 (by linarith) hlt (by linarith [hx.1])
    linarith only [(abs_lt.mp hh).2]
  · exact heq.symm ▸ hpos
  · have hh := diff (by linarith) hx.2 hgt (by linarith [hx.2])
    linarith only [(abs_lt.mp hh).1]

lemma mids_cover (f : ℕ → ℝ) (n : ℕ)
    (h : ∀ i ≤ n, MidCheck (f i) (f (i+1))) :
    ∀ x ∈ Icc (f 0) (f (n+1)), 0 < test x := by
  induction n with
  | zero => exact fun _ hx => (h 0 le_rfl).sound hx
  | succ n ih =>
    intro x hx
    rcases le_total x (f (n+1)) with hl|hr
    · exact ih (fun i hi => h i (by omega)) x ⟨hx.1,hl⟩
    · exact (h (n+1) le_rfl).sound ⟨hr,hx.2⟩

end Peng.Cert
