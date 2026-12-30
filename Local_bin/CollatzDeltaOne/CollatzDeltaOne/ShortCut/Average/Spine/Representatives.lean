import Mathlib

/-! Choosing one cut node per residue and separating its lower and upper digits. -/
namespace CollatzDeltaOne.ShortCut.Average

set_option autoImplicit false

structure Representatives (Y : Finset ℕ) (q : ℕ) : Prop where
  size : Y.card = 3^q
  unique : ∀ a ∈ Y, ∀ b ∈ Y, a % (3^q) = b % (3^q) → a = b

theorem Representatives.extension {Y : Finset ℕ} {q k a b : ℕ}
    (H : Representatives Y q) (hk : k ≤ q) (ha : a ∈ Y) (hb : b ∈ Y)
    (he : a ≡ b [MOD 3^k])
    (hh : (a % (3^q)) / (3^k) = (b % (3^q)) / (3^k)) : a = b := by
  have hd : (3:ℕ)^k ∣ 3^q := by
    refine ⟨3^(q-k), ?_⟩
    rw [← pow_add, show k+(q-k) = q by omega]
  have hm : (a % (3^q)) % (3^k) = (b % (3^q)) % (3^k) := by
    rw [Nat.mod_mod_of_dvd a hd, Nat.mod_mod_of_dvd b hd]
    exact he
  apply H.unique a ha b hb
  calc
    _ = (a % (3^q)) % (3^k) + 3^k * ((a % (3^q)) / (3^k)) :=
      (Nat.mod_add_div _ _).symm
    _ = (b % (3^q)) % (3^k) + 3^k * ((b % (3^q)) / (3^k)) := by rw [hm, hh]
    _ = _ := Nat.mod_add_div _ _

theorem extension_lt (q k a : ℕ) (hk : k ≤ q) :
    (a % (3^q)) / (3^k) < 3^(q-k) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < (3:ℕ)^k),
    ← pow_add, Nat.sub_add_cancel hk]
  exact Nat.mod_lt _ (by positivity)

theorem select_representatives {S : Finset ℕ} {q : ℕ}
    (hs : ∀ i : Fin (3^q), ∃ y ∈ S, y % (3^q) = i.val) :
    ∃ Y : Finset ℕ, Y ⊆ S ∧ Representatives Y q := by
  let f : Fin (3^q) → ℕ := fun i => Classical.choose (hs i)
  have hf (i : Fin (3^q)) : f i ∈ S ∧ f i % (3^q) = i.val :=
    Classical.choose_spec (hs i)
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin (3^q))) := by
    intro i _ j _ he
    apply Fin.ext
    rw [← (hf i).2, ← (hf j).2, he]
  refine ⟨Finset.univ.image f, ?_, ⟨?_, ?_⟩⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hf i).1
  · rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rw [(hf i).2, (hf j).2] at he
    exact congrArg f (Fin.ext he)


theorem Representatives.choose_offset {Y : Finset ℕ} {q : ℕ}
    (H : Representatives Y q) (t z : ℕ) :
    ∃ y ∈ Y, 2^t * y ≡ z [MOD 3^q] := by
  let f : ℕ → ℕ := fun y => (2^t * y) % (3^q)
  have hc : Nat.Coprime (3^q) (2^t) :=
    ((show Nat.Coprime 3 2 by decide).pow_left q).pow_right t
  have hinj : Set.InjOn f ↑Y := by
    intro a ha b hb he
    have hm : 2^t * a ≡ 2^t * b [MOD 3^q] := he
    exact H.unique a ha b hb (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm)
  have hfull : Y.image f = Finset.range (3^q) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.mod_lt (2^t * y) (by positivity : 0 < (3:ℕ)^q))
    · exact le_of_eq (by rw [Finset.card_range, Finset.card_image_of_injOn hinj, H.size])
  have hz : z % (3^q) ∈ Y.image f := by
    rw [hfull, Finset.mem_range]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz
  exact ⟨y, hy, he⟩

end CollatzDeltaOne.ShortCut.Average
