import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCharacters
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeDegree

/-!
# WX-04 from the first local powers at bounded degree

The comparison list is fixed. WX-01 extends its initial agreement to
every exponent, so it suffices to move the convergence boundary for
each point separately. No independent reflection of Z is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open TheEndOfRH

namespace CharacterPresentation

variable {Z : ℂ → Prop} {n : ℕ} (T : Fin n → WX01.DirichletTwist)

theorem branch_degree : WX01.DegreeBound (branch T).coeff n := by
  have hh := WX01.DegreeBound.sum (c := fun i => (T i).logCoeff)
    (r := fun _ => 1) (fun i => WX01.DegreeBound.linear (T i).linear)
  change WX01.DegreeBound (∑ i, (T i).logCoeff) n
  simpa using hh

theorem strip_iff_of_degree (V : WX01.EulerBranch) {d k : ℕ}
    (hd : WX01.DegreeBound V.coeff d) (hk : max d n < k)
    (h : WX01.PrimeMatch V.coeff (branch T).coeff k)
    {s : ℂ} (hs : InCriticalStrip s) : V.value s = 0 ↔ (branch T).value s = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / s.re)
  have ht : 1 / s.re < ((max k m : ℕ) : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (le_max_right k m))
  have hp := (one_div_pos.mpr hs.1).trans ht
  exact V.zero_iff (branch T) (h.extend hd (branch_degree T) hk (le_max_left k m))
    hs (Nat.cast_pos.mp hp) ((one_div_lt hp hs.1).mpr ht)

def of_degree (V : WX01.EulerBranch) {d k : ℕ}
    (hz : ∀ s, Z s ↔ InCriticalStrip s ∧ V.value s = 0)
    (hd : WX01.DegreeBound V.coeff d) (hk : max d n < k)
    (h : WX01.PrimeMatch V.coeff (branch T).coeff k) : CharacterPresentation Z where
  count := n
  term := T
  marks := by
    intro s
    rw [hz, ← branch_marks]
    exact and_congr_right (fun hs => strip_iff_of_degree T V hd hk h hs)

def of_degree_two (V : WX01.EulerBranch)
    (hz : ∀ s, Z s ↔ InCriticalStrip s ∧ V.value s = 0)
    (hd : WX01.DegreeBound V.coeff 2) (hn : n ≤ 2)
    (h : WX01.PrimeMatch V.coeff (branch T).coeff 3) : CharacterPresentation Z :=
  of_degree T V hz hd (by omega : max 2 n < 3) h

end CharacterPresentation

#print axioms CharacterPresentation.branch_degree
#print axioms CharacterPresentation.strip_iff_of_degree
#print axioms CharacterPresentation.of_degree
#print axioms CharacterPresentation.of_degree_two

end Secondgen.Admission.OddURH.GrandReadout

end
