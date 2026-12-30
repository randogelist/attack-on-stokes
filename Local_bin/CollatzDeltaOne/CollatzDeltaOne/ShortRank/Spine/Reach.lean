import CollatzDeltaOne.ShortRank.Spine.Fourier
import CollatzDeltaOne.ShortRank.Spine.Path
import CollatzDeltaOne.ShortRank.Spine.Alphabet

namespace CollatzDeltaOne.ShortRank
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def WindowEstimate (l k r : ℕ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ i, 0 ≤ M i) ∧ M 0 = 0 ∧
    (∀ i : ℕ, i < 20 →
      M (i+1)^2 ≤ (6 : ℝ) / 3^((2 : ℕ)^28) + M i) ∧
    ∀ w : Fin (3^r), ∀ a : ZMod (3^(k+r)), a * 3 ≠ 0 →
      (∃ j, coeff (letter l k r w.val) a j = 0) ∨
      ∀ j, ‖coeff (letter l k r w.val) a j‖ ≤ M 20

theorem reach {l k r : ℕ} (hl : 0 < l) (hk : 0 < k) (hr : r = 160*k)
    (hw : WindowEstimate l k r) (w : Fin (3^r)) :
    ∃ z ∈ Inverse.layer (2*l*k), z % 3^r = w.val := by
  obtain ⟨M,hn,hz,hs,hb⟩ := hw
  have he := decay_twenty M hn hz hs
  have hd : (3:ℕ)^(k+r) = 3^(161*k) := by
    rw [show k+r = 161*k by omega]
  have hi : ∀ a : ZMod (3^(k+r)), a * 3 ≠ 0 →
      (∃ j, coeff (letter l k r w.val) a j = 0) ∨
      ∀ j, ‖coeff (letter l k r w.val) a j‖ ≤ 1 / (3 : ℝ)^162 := by
    intro a ha
    rcases hb w a ha with h | h
    · exact Or.inl h
    · exact Or.inr fun j => (h j).trans he
  obtain ⟨v,hv⟩ := inversion (letter l k r w.val) hl hk hd (low hk) hi
  obtain ⟨z,ho,hm⟩ := path (y := 4) (r := r) (w := w.val) v (sum_eq hk v hv)
  refine ⟨z, (Inverse.mem_layer_iff _ _).mpr ho, ?_⟩
  change z % 3^r = w.val % 3^r at hm
  exact hm.trans (Nat.mod_eq_of_lt w.isLt)

end
end CollatzDeltaOne.ShortRank
