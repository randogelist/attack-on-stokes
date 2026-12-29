import SCBConservation.Link.Spine.Semantics
import Init.Data.Nat.Bitwise.Lemmas

/-!
Realize the standard bit-membership structure inside ZFSet. Its image is
the least set containing an empty set and closed under adjunction.
-/
set_option autoImplicit false
namespace SCBConservation.Link.Universe

private theorem bit_lt {n i : ℕ} (h : Nat.testBit n i = true) : i < n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

private noncomputable def decodeStep (n : ℕ) (f : ∀ i : ℕ, i < n → V) : V :=
  ZFSet.range (fun i : {i : ℕ // Nat.testBit n i = true} => f i.1 (bit_lt i.2))

/-- Decode a natural number by taking exactly the sets indexed by its set bits. -/
noncomputable def code : ℕ → V :=
  Nat.lt_wfRel.wf.fix (C := fun _ => V) decodeStep

private theorem code_eq (n : ℕ) :
    code n = ZFSet.range (fun i : {i : ℕ // Nat.testBit n i = true} => code i.1) :=
  WellFounded.fix_eq (C := fun _ => V) Nat.lt_wfRel.wf decodeStep n

private theorem mem_code_iff (z : V) (n : ℕ) :
    z ∈ code n ↔ ∃ i : ℕ, Nat.testBit n i = true ∧ code i = z := by
  rw [code_eq n, ZFSet.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨⟨i, h⟩, hi⟩

private theorem code_eq_imp (n : ℕ) : ∀ m : ℕ, code n = code m → n = m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m he
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hk
      have hm : code k ∈ code m := by
        rw [← he]
        exact (mem_code_iff _ _).mpr ⟨k, hk, rfl⟩
      obtain ⟨i, hi, hik⟩ := (mem_code_iff _ _).mp hm
      have hki : k = i := ih k (bit_lt hk) i hik.symm
      rw [hki]
      exact hi
    · intro hk
      have hn : code k ∈ code n := by
        rw [he]
        exact (mem_code_iff _ _).mpr ⟨k, hk, rfl⟩
      obtain ⟨i, hi, hik⟩ := (mem_code_iff _ _).mp hn
      have hik' : i = k := ih i (bit_lt hi) k hik
      rw [← hik']
      exact hi

theorem code_injective : Function.Injective code := by
  intro n m
  exact code_eq_imp n m

theorem mem_code (x y : ℕ) : code x ∈ code y ↔ Nat.testBit y x = true := by
  rw [mem_code_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [← code_injective he]
    exact hi
  · exact fun h => ⟨x, h, rfl⟩

private theorem bit_adjoin (n j i : ℕ) :
    Nat.testBit (n ||| 2 ^ j) i = true ↔ Nat.testBit n i = true ∨ j = i := by
  simp [Nat.testBit_two_pow]

theorem adj_code : AdjV (ZFSet.range code) := by
  constructor
  · refine ⟨code 0, ZFSet.mem_range_self (f := code) 0, ?_⟩
    intro z hz
    obtain ⟨i, hi, _⟩ := (mem_code_iff _ _).mp hz
    exact Nat.not_lt_zero i (bit_lt hi)
  · rintro x y ⟨hx, hy⟩
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨j, rfl⟩ := ZFSet.mem_range.mp hy
    refine ⟨code (n ||| 2 ^ j), ZFSet.mem_range_self (f := code) _, ?_⟩
    intro z
    rw [mem_code_iff, mem_code_iff]
    constructor
    · rintro ⟨i, hi, he⟩
      rcases (bit_adjoin n j i).mp hi with hin | hji
      · exact Or.inl ⟨i, hin, he⟩
      · exact Or.inr (he.symm.trans (congrArg code hji.symm))
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, (bit_adjoin n j i).mpr (Or.inl hi), he⟩
      · exact ⟨j, (bit_adjoin n j j).mpr (Or.inr rfl), he.symm⟩

/-- Adjoin the selected elements below a finite bound. -/
private theorem segment (v : V) (hv : AdjV v) (n : ℕ)
    (ih : ∀ i : ℕ, i < n → code i ∈ v) (j : ℕ) :
    ∃ b : V, b ∈ v ∧ ∀ z : V,
      z ∈ b ↔ ∃ i : ℕ, i < j ∧ Nat.testBit n i = true ∧ code i = z := by
  induction j with
  | zero =>
    obtain ⟨b, hb, h⟩ := hv.1
    refine ⟨b, hb, fun z => ⟨fun hz => (h z hz).elim, ?_⟩⟩
    rintro ⟨i, hi, _⟩
    exact (Nat.not_lt_zero i hi).elim
  | succ j hj =>
    obtain ⟨b, hb, h⟩ := hj
    by_cases hbit : Nat.testBit n j = true
    · obtain ⟨c, hc, hc'⟩ := hv.2 b (code j) ⟨hb, ih j (bit_lt hbit)⟩
      refine ⟨c, hc, ?_⟩
      intro z
      rw [hc', h]
      constructor
      · rintro (⟨i, hi, hi'⟩ | he)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
        · exact ⟨j, Nat.lt_succ_self j, hbit, he.symm⟩
      · rintro ⟨i, hi, hi', he⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hij
        · exact Or.inr he.symm
        · exact Or.inl ⟨i, hij, hi', he⟩
    · refine ⟨b, hb, ?_⟩
      intro z
      rw [h]
      constructor
      · rintro ⟨i, hi, hi'⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
      · rintro ⟨i, hi, hi', he⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hij
        · exact (hbit hi').elim
        · exact ⟨i, hij, hi', he⟩

private theorem code_mem (v : V) (hv : AdjV v) (n : ℕ) : code n ∈ v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨b, hb, h⟩ := segment v hv n ih n
    have he : b = code n := by
      apply ZFSet.ext
      intro z
      rw [h, mem_code_iff]
      constructor
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi, hz⟩
        exact ⟨i, bit_lt hi, hi, hz⟩
    exact he ▸ hb

theorem least_code (v : V) (hv : AdjV v) :
    ∀ z : V, z ∈ ZFSet.range code → z ∈ v := by
  intro z hz
  obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
  exact code_mem v hv n

end SCBConservation.Link.Universe
