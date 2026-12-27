import PNorm.Spine.Classes
import Mathlib

/-!
Directed uniform separation on the very Boolean sequences of PNorm.
The set of admissible margins contains zero even for an empty class.
A single language must work against every polynomial-time machine.
-/

set_option autoImplicit false
noncomputable section
namespace SCBGoal02

def margins : Set ℝ :=
  {z | z = 0 ∨ (z ≤ 1 ∧ ∃ f ∈ PNorm.NP, ∀ g ∈ PNorm.P,
    ∃ i : ℕ, z ≤ |PNorm.val f i - PNorm.val g i|)}

def gap : ℝ := sSup margins

theorem gap_of_eq (he : PNorm.P = PNorm.NP) : gap = 0 := by
  have h : IsGreatest margins 0 := by
    refine ⟨Or.inl rfl, ?_⟩
    intro z hz
    rcases hz with hzero | ⟨_, f, hf, hall⟩
    · exact hzero.le
    · have hp : f ∈ PNorm.P := he.symm ▸ hf
      obtain ⟨i, hi⟩ := hall f hp
      simpa only [sub_self, abs_zero] using hi
  exact h.csSup_eq

theorem gap_of_ne (hne : PNorm.P ≠ PNorm.NP) : gap = 1 := by
  have hex : ∃ f ∈ PNorm.NP, f ∉ PNorm.P := by
    by_contra hn
    apply hne
    refine Set.Subset.antisymm PNorm.P_subset_NP ?_
    intro f hf
    by_contra hnf
    exact hn ⟨f, hf, hnf⟩
  obtain ⟨f, hf, hnf⟩ := hex
  have h : IsGreatest margins 1 := by
    constructor
    · refine Or.inr ⟨le_rfl, f, hf, ?_⟩
      intro g hg
      have hw : ∃ i : ℕ, f i ≠ g i := by
        by_contra hn
        have hfg : f = g := by
          funext i
          by_contra hne'
          exact hn ⟨i, hne'⟩
        exact hnf (hfg.symm ▸ hg)
      obtain ⟨i, hi⟩ := hw
      refine ⟨i, ?_⟩
      cases hfi : f i <;> cases hgi : g i <;>
        simp [PNorm.val, hfi, hgi] at hi ⊢
    · intro z hz
      rcases hz with hzero | hle
      · exact hzero.le.trans zero_le_one
      · exact hle.1
  exact h.csSup_eq

theorem gap_one_iff : gap = 1 ↔ PNorm.P ≠ PNorm.NP := by
  refine ⟨?_, gap_of_ne⟩
  intro h he
  exact zero_ne_one ((gap_of_eq he).symm.trans h)

end SCBGoal02
end
