import CollatzDeltaOne.ShortRank.Spine.Reach
import CollatzDeltaOne.ShortRank.Spine.Band
import CollatzDeltaOne.ShortRank.Spine.Tail

/-! WindowEstimate and DigitEstimate are outstanding analytic inputs. -/
namespace CollatzDeltaOne.ShortRank
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def DigitEstimate (d r : ℕ) : Prop :=
  ∃ g : Fin (3^r) → ℝ, (9/100 : ℝ) * ((3^r : ℕ) : ℝ) ≤ ∑ i, g i ∧
    ∀ i : Fin (3^r), ∀ y ∈ Inverse.layer d, y % 3^r = i.val →
      ∃ b e f : ℝ, Close (g i) b e f ∧
        ∃ J : ℕ, ∀ j ≥ J, b ≤ band y j + 1/1000

private theorem large_site {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ)
    (hm : (9/100 : ℝ) * n ≤ ∑ i, g i) : ∃ i, 9/100 ≤ g i := by
  by_contra! h
  have hw : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, mem_univ _⟩
  have he : (∑ i, g i) < ∑ _i : Fin n, (9/100 : ℝ) :=
    sum_lt_sum_of_nonempty hw (fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ)] at he
  exact (not_lt_of_ge hm) he

theorem of_estimates {l k r : ℕ} (hl : 0 < l) (hk : 0 < k) (hr : r = 160*k)
    (hd : 2*l*k ≤ Q*L)
    (hw : WindowEstimate l k r) (hg : DigitEstimate (2*l*k) r) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨g,hm,hc⟩ := hg
  obtain ⟨i,hi⟩ := large_site (pow_pos (by decide : 0 < (3:ℕ)) r) g hm
  obtain ⟨y,hy,hr'⟩ := reach hl hk hr hw i
  obtain ⟨b,e,f,hclose,J,hJ⟩ := hc i y hy hr'
  have hb := closed hi hclose
  apply of_band hy hd
  refine ⟨J, fun j hj => ?_⟩
  linarith only [hb, hJ j hj]

def windows : ℕ := 2^31
def rank : ℕ := 160 * windows

private theorem depth_le (l k q : ℕ) (h : 2*k ≤ q) : 2*l*k ≤ q*l := by
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right l h

theorem main (hw : WindowEstimate L windows rank)
    (hg : DigitEstimate (2*L*windows) rank) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  of_estimates (l := L) (k := windows) (r := rank)
    (pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ))
    (show 0 < windows by unfold windows; decide) rfl
    (depth_le L windows Q (by unfold windows Q; decide)) hw hg

#print axioms closed
#print axioms rectangle
#print axioms transfer
#print axioms reach
#print axioms main

end
end CollatzDeltaOne.ShortRank
