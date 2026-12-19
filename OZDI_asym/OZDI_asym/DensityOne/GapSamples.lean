import OZDI_asym.DensityOne.JetForm
import OZDI_asym.DensityOne.GapPoint
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Sampling a derivative in consecutive gaps

Every gap gives an exact derivative zero or a controlled derivative value
away from the right endpoint. All the older witnesses lie strictly to the
right of that endpoint. This keeps the controlled values separated even
when some intervening gaps supplied exact zeros.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem sample_in_gap (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    {a b d E : ℝ} (hdp : 0 < d) (he : 0 ≤ E) (hab : a < b)
    (ha : |f a| ≤ E) (hb : |f b| ≤ E) (hsep : E = 0 ∨ d ≤ b - a) :
    (∃ x ∈ Set.Ioo a b, g x = 0) ∨
      (0 < E ∧ ∃ x ∈ Set.Ioo a (b - d / 4), |g x| ≤ 4 * E / d) := by
  by_cases heq : E = 0
  · have hfa : f a = 0 := abs_eq_zero.mp (le_antisymm (ha.trans_eq heq) (abs_nonneg _))
    have hfb : f b = 0 := abs_eq_zero.mp (le_antisymm (hb.trans_eq heq) (abs_nonneg _))
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    exact Or.inl (exists_hasDerivAt_eq_zero (f' := g) hab hf.continuousOn
      (hfa.trans hfb.symm) (fun x _ => hd x))
  · rcases gap_point f g hd hdp (hsep.resolve_left heq) ha hb with h | ⟨x, hx, hg⟩
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_le_of_ne he (fun h => heq h.symm), x, ⟨by linarith only [hx.1, hdp], hx.2⟩, hg⟩

private theorem apart_insert_left {S : Finset ℝ} {a d : ℝ} (hd : 0 < d)
    (hs : apart S d) (ha : ∀ x ∈ S, d ≤ x - a) : apart (insert a S) d := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    rcases Finset.mem_insert.mp hy with hy | hy
    · exact (hxy.ne hy.symm).elim
    · exact ha y hy
  · rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      linarith only [hd, ha x hx, hxy]
    · exact hs x hx y hy hxy

private theorem gap_samples_aux (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (Z : Finset ℝ) {L E d : ℝ} (hdp : 0 < d) (he : 0 ≤ E) :
    (∀ x ∈ Z, x ∈ Set.Icc (0 : ℝ) L) → (∀ x ∈ Z, |f x| ≤ E) →
    (E = 0 ∨ apart Z d) →
    ∃ A B : Finset ℝ, Z.card ≤ A.card + B.card + 1 ∧
      (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) L ∧ g x = 0) ∧
      (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) L ∧ |g x| ≤ 4 * E / d) ∧
      apart B (d / 4) ∧ (E = 0 → B = ∅) ∧
      (∀ x ∈ A, ∃ z ∈ Z, z < x) ∧ (∀ x ∈ B, ∃ z ∈ Z, z < x) := by
  classical
  induction Z using Finset.induction_on_min with
  | empty => exact fun _ _ _ => ⟨∅, ∅, by simp [apart]⟩
  | insert a S ha ih =>
    intro hZ hz hsep
    by_cases hne : S.Nonempty
    · let b := S.min' hne
      have hb : b ∈ S := S.min'_mem hne
      have haa : a ∈ insert a S := Finset.mem_insert_self _ _
      have hbb : b ∈ insert a S := Finset.mem_insert_of_mem hb
      have haS : a ∉ S := fun h => (lt_irrefl a) (ha a h)
      have hs : E = 0 ∨ apart S d := by
        rcases hsep with h | h
        · exact Or.inl h
        · exact Or.inr fun x hx y hy =>
            h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hpair : E = 0 ∨ d ≤ b - a := by
        rcases hsep with h | h
        · exact Or.inl h
        · exact Or.inr (h a haa b hbb (ha b hb))
      obtain ⟨A, B, hc, hA, hB, hgap, hzero, hA', hB'⟩ := ih
        (fun x h => hZ x (Finset.mem_insert_of_mem h))
        (fun x h => hz x (Finset.mem_insert_of_mem h)) hs
      have older_right (x : ℝ) (h : ∃ z ∈ S, z < x) : b < x := by
        obtain ⟨z, hzs, hzx⟩ := h
        exact lt_of_le_of_lt (S.min'_le z hzs) hzx
      have old (x : ℝ) (h : ∃ z ∈ S, z < x) : ∃ z ∈ insert a S, z < x :=
        ⟨b, hbb, older_right x h⟩
      have inside (x : ℝ) (hl : a < x) (hr : x < b) : x ∈ Set.Icc (0 : ℝ) L :=
        ⟨(hZ a haa).1.trans hl.le, hr.le.trans (hZ b hbb).2⟩
      rcases sample_in_gap f g hd hdp he (ha b hb) (hz a haa) (hz b hbb) hpair with
        ⟨x, hx, hg⟩ | ⟨hp, x, hx, hg⟩
      · have hxA : x ∉ A := fun h => (older_right x (hA' x h)).not_ge hx.2.le
        refine ⟨insert x A, B, ?_, ?_, hB, hgap, hzero, ?_, fun y hy => old y (hB' y hy)⟩
        · rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hxA]
          omega
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨inside _ hx.1 hx.2, hg⟩
          · exact hA y hy
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨a, haa, hx.1⟩
          · exact old y (hA' y hy)
      · have hxb : x < b := by linarith only [hx.2, hdp]
        have hxB : x ∉ B := fun h => (older_right x (hB' x h)).not_ge hxb.le
        refine ⟨A, insert x B, ?_, hA, ?_, ?_, fun h => (hp.ne' h).elim,
          fun y hy => old y (hA' y hy), ?_⟩
        · rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hxB]
          omega
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨inside _ hx.1 hxb, hg⟩
          · exact hB y hy
        · apply apart_insert_left (by linarith only [hdp]) hgap
          intro y hy
          linarith only [hx.2, older_right y (hB' y hy)]
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨a, haa, hx.1⟩
          · exact old y (hB' y hy)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, ∅, by simp [apart]⟩

/-- At most one sample is lost in going to the derivative. The first
family consists of zeros and the second has gap at least d/4. -/
theorem gap_samples (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (Z : Finset ℝ) {L E d : ℝ} (hdp : 0 < d) (he : 0 ≤ E)
    (hZ : ∀ x ∈ Z, x ∈ Set.Icc (0 : ℝ) L)
    (hz : ∀ x ∈ Z, |f x| ≤ E) (hsep : E = 0 ∨ apart Z d) :
    ∃ A B : Finset ℝ, Z.card ≤ A.card + B.card + 1 ∧
      (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) L ∧ g x = 0) ∧
      (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) L ∧ |g x| ≤ 4 * E / d) ∧
      apart B (d / 4) ∧ (E = 0 → B = ∅) := by
  obtain ⟨A, B, hc, hA, hB, hgap, hzero, _⟩ := gap_samples_aux f g hd Z hdp he hZ hz hsep
  exact ⟨A, B, hc, hA, hB, hgap, hzero⟩

end Secondgen.Admission.OZDIAsym.DensityOne

end
