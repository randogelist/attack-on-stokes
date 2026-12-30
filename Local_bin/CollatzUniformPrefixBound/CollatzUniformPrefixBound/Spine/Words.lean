import CollatzPrefixCount.Spine.Histogram

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open ConditionalClosure.Reciprocal20
open scoped Classical

abbrev Word (t : ℕ) := Fin t → Bool

def wt : {t : ℕ} → Word t → ℕ
  | 0, _ => 0
  | t+1, w => wt (Fin.tail w) + (w 0).toNat

/-- Integer offset in 2^t T^t(n) = 3^h n + offset. Bits are in forward order. -/
def offset : {t : ℕ} → Word t → ℕ
  | 0, _ => 0
  | t+1, w => 2 * offset (Fin.tail w) + 3 ^ wt (Fin.tail w) * (w 0).toNat

abbrev Res (h : ℕ) := ZMod (3^(h+1))

def freq (t h : ℕ) (v : Res h) : ℕ :=
  (univ.filter fun w : Word t => wt w = h ∧ (offset w : Res h) = v).card

def diff (h : ℕ) (f : Res h → ℝ) (v : Res h) : ℝ :=
  2 * f v - f (v + 3^h) - f (v + 2 * 3^h)

def err (t : ℕ) : ℝ :=
  ∑ h ∈ range (t+1), ∑ v : Res h, |diff h (fun x => (freq t h x : ℝ)) v|

def Joint (m : ℕ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℕ, 1 ≤ t →
    (t : ℝ)^m * err t ≤ L * (2 : ℝ)^t

theorem wt_le {t : ℕ} (w : Word t) : wt w ≤ t := by
  induction t with
  | zero => simp [wt]
  | succ t ih =>
    rw [wt]
    have := ih (Fin.tail w)
    cases w 0 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

end CollatzUniformPrefixBound
end
