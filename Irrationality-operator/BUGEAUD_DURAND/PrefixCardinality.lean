import BUGEAUD_DURAND.PrefixPrelean

/-! Exact finite geometry of a prefix fibre: the free suffix digits
are in canonical bijection with all its extensions. -/
namespace BugeaudDurand.PrefixCardinality

open BugeaudDurand.Prefix

noncomputable section

def suffixWord {h m : ℕ} (hh : h ≤ m) (a : Word m) :
    Word (m-h) := fun i =>
  a ⟨h+i.val,by have hi := i.isLt; omega⟩

def appendWord {h m : ℕ} (hh : h ≤ m) (w : Word h) (s : Word (m-h)) :
    Word m := fun i =>
  if hi : i.val < h then w ⟨i.val,hi⟩
  else s ⟨i.val-h,by have him := i.isLt; omega⟩

theorem BD_append_restrict {h m : ℕ} (hh : h ≤ m) (w : Word h)
    (s : Word (m-h)) :
    restrictWord hh (appendWord hh w s) = w := by
  funext i
  unfold restrictWord appendWord
  have hi : (Fin.castLE hh i).val < h := i.isLt
  rw [dif_pos hi]
  congr 1
  exact Fin.ext rfl

theorem BD_append_suffix {h m : ℕ} (hh : h ≤ m) (w : Word h)
    (s : Word (m-h)) :
    suffixWord hh (appendWord hh w s) = s := by
  funext i
  unfold suffixWord appendWord
  have hn : ¬ h+i.val < h := by omega
  rw [dif_neg hn]
  congr 1
  apply Fin.ext
  change h+i.val-h = i.val
  omega

theorem BD_append_split {h m : ℕ} (hh : h ≤ m) (w : Word h)
    (a : Word m) (ha : a ∈ extensions hh w) :
    appendWord hh w (suffixWord hh a) = a := by
  funext i
  unfold appendWord
  by_cases hi : i.val < h
  · rw [dif_pos hi]
    have he := congrFun ((BD_mem_extensions hh w a).mp ha) (⟨i.val,hi⟩:Fin h)
    have hidx : Fin.castLE hh (⟨i.val,hi⟩:Fin h) = i := Fin.ext rfl
    change a (Fin.castLE hh (⟨i.val,hi⟩:Fin h)) = w ⟨i.val,hi⟩ at he
    rw [hidx] at he
    exact he.symm
  · rw [dif_neg hi]
    unfold suffixWord
    apply congrArg a
    apply Fin.ext
    change h+(i.val-h) = i.val
    omega

def prefixSuffixEquiv {h m : ℕ} (hh : h ≤ m) (w : Word h) :
    {a : Word m // a ∈ extensions hh w} ≃ Word (m-h) where
  toFun := fun a => suffixWord hh a.val
  invFun := fun s => ⟨appendWord hh w s,
    (BD_mem_extensions hh w _).mpr (BD_append_restrict hh w s)⟩
  left_inv := fun a => Subtype.ext (BD_append_split hh w a.val a.property)
  right_inv := fun s => BD_append_suffix hh w s

/-- All prefix fibres contain exactly the same number of free words,
including at terminal depth where the cardinality is one. -/
theorem BD_extensions_card {h m : ℕ} (hh : h ≤ m) (w : Word h) :
    (extensions hh w).card = 2^(m-h) := by
  classical
  have he := Fintype.card_congr (prefixSuffixEquiv hh w)
  simpa [Word] using he

#print axioms BD_append_restrict
#print axioms BD_append_suffix
#print axioms BD_append_split
#print axioms BD_extensions_card

end
end BugeaudDurand.PrefixCardinality
