import CollatzDeltaOne.ShortCut.Average.Spine.WordCode

/-! A prefix in inverse time is a suffix of the forward parity word.
The suffix operation is total, with bounds stated only for valid lengths.
-/
namespace CollatzDeltaOne.ShortCut.Average

open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def suffix {n : ℕ} (w : Word n) (p : ℕ) : Word p :=
  fun i => if h : i.val + (n-p) < n then w ⟨_,h⟩ else false

private theorem suffix_bit {n p : ℕ} (w : Word n) (hp : p ≤ n) (i : Fin p) :
    suffix w p i = w ⟨i.val + (n-p), by omega⟩ := by
  have hi : i.val + (n-p) < n := by omega
  simp only [suffix, dif_pos hi]

theorem suffix_self {n : ℕ} (w : Word n) : suffix w n = w := by
  funext i
  rw [suffix_bit w (le_refl n) i]
  exact congrArg w (Fin.ext (by simp))

theorem suffix_cons {n p : ℕ} (b : Bool) (w : Word n) (hp : p ≤ n) :
    suffix (firstBit n (b,w)) p = suffix w p := by
  have he : Fin.tail (firstBit n (b,w)) = w :=
    congrArg Prod.snd ((firstBit n).symm_apply_apply (b,w))
  funext i
  rw [suffix_bit (firstBit n (b,w)) (hp.trans (Nat.le_succ n)) i,
    suffix_bit w hp i]
  let k : Fin n := ⟨i.val + (n-p), by omega⟩
  have hk : (⟨i.val + (n+1-p), by omega⟩ : Fin (n+1)) = k.succ := by
    apply Fin.ext
    change i.val + (n+1-p) = i.val + (n-p) + 1
    omega
  rw [hk]
  exact congrFun he k

theorem suffix_parity {p t : ℕ} (a : ℕ) (hp : p ≤ t) :
    suffix (parityWord t a) p = parityWord p (orbit (t-p) a) := by
  funext i
  rw [suffix_bit (parityWord t a) hp i]
  change decide (orbit (i.val + (t-p)) a % 2 ≠ 0) =
    decide (orbit i.val (orbit (t-p) a) % 2 ≠ 0)
  rw [orbit_add]

theorem suffix_suffix {n i p : ℕ} (w : Word n) (hi : i ≤ p) (hp : p ≤ n) :
    suffix (suffix w p) i = suffix w i := by
  funext k
  rw [suffix_bit (suffix w p) hi k, suffix_bit w hp, suffix_bit w (hi.trans hp) k]
  apply congrArg w
  apply Fin.ext
  change k.val + (p-i) + (n-p) = k.val + (n-i)
  omega

private theorem suffix_wt_le {n p : ℕ} (w : Word n) (hp : p ≤ n) :
    wt (suffix w p) ≤ wt w := by
  induction n with
  | zero =>
    have h : p = 0 := by omega
    subst p
    simpa only [suffix_self] using le_refl (wt w)
  | succ n ih =>
    by_cases h : p ≤ n
    · obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit n).surjective w
      rw [suffix_cons b v h, wt_head]
      exact (ih v h).trans (Nat.le_add_right _ _)
    · have he : p = n+1 := by omega
      subst p
      simpa only [suffix_self] using le_refl (wt w)

theorem suffix_wt_mono {n i p : ℕ} (w : Word n) (hi : i ≤ p) (hp : p ≤ n) :
    wt (suffix w i) ≤ wt (suffix w p) := by
  rw [← suffix_suffix w hi hp]
  exact suffix_wt_le _ hi

theorem suffix_offset {n p : ℕ} (w : Word n) (hp : p ≤ n)
    (hz : offset w ≤ 8*2^n) : offset (suffix w p) ≤ 8*2^p := by
  induction n with
  | zero =>
    have h : p = 0 := by omega
    subst p
    rw [suffix_self]
    exact hz
  | succ n ih =>
    by_cases h : p ≤ n
    · obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit n).surjective w
      rw [suffix_cons b v h]
      rw [offset_head, pow_succ (2:ℕ) n] at hz
      exact ih v h (by omega)
    · have he : p = n+1 := by omega
      subst p
      rw [suffix_self]
      exact hz

end
end CollatzDeltaOne.ShortCut.Average
