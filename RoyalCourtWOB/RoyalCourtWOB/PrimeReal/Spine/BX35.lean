import RoyalCourtWOB.PrimeReal.Spine.Core

/-!
BX35. A rule is represented by a total function on ℝ. All evaluations
are on K = range z. Equality of rules is pointwise equality on K.
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false

variable {z : Set ℕ → ℝ} {f : ℝ → ℚ} {U : Family}

theorem Normalized.union (hf : Normalized z f) (hz : BinaryCode z)
    {A B : Set ℕ} (h : Disjoint A B) :
    f (z (A ∪ B)) = f (z A) + f (z B) := by
  have e := (hz A B (A ∪ B)).mpr ⟨h, rfl⟩
  have ha := hf.2.2 (z A) ⟨A, rfl⟩ (z B) ⟨B, rfl⟩ ⟨A ∪ B, e.symm⟩
  rw [e] at ha
  exact ha

theorem Normalized.parts (hf : Normalized z f) (hz : BinaryCode z) (A B : Set ℕ) :
    f (z A) = f (z (A ∩ B)) + f (z (A \ B)) := by
  have hd : Disjoint (A ∩ B) (A \ B) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  have e : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    by_cases h : x ∈ B <;> simp [h]
  have h := hf.union hz hd
  rw [e] at h
  exact h

theorem Normalized.empty (hf : Normalized z f) (hz : BinaryCode z) :
    f (z ∅) = 0 := by
  have h := hf.union hz (A := ∅) (B := ∅) (by simp)
  rw [Set.empty_union] at h
  linarith

theorem Normalized.upward (hf : Normalized z f) (hz : BinaryCode z)
    {A B : Set ℕ} (ha : f (z A) = 1) (hab : A ⊆ B) : f (z B) = 1 := by
  have h := hf.parts hz B A
  have heq : B ∩ A = A :=
    Set.Subset.antisymm (fun _ hx => hx.2) (fun _ hx => ⟨hab hx,hx⟩)
  rw [heq, ha] at h
  rcases hf.2.1 (B \ A) with he | he
  · linarith
  · rcases hf.2.1 B with hb | hb <;> linarith

theorem Normalized.compl (hf : Normalized z f) (hz : BinaryCode z) (A : Set ℕ) :
    f (z A) + f (z Aᶜ) = 1 := by
  have hd : Disjoint A Aᶜ := Set.disjoint_left.mpr fun _ ha hc => hc ha
  have h := hf.union hz hd
  have heq : A ∪ Aᶜ = Set.univ := by
    ext n
    by_cases hn : n ∈ A <;> simp [hn]
  rw [heq, hf.1] at h
  exact h.symm

theorem BX35_toUltra (hz : BinaryCode z) (hf : Normalized z f) :
    Ultra (Decodes z f) where
  top := hf.1
  bottom := by
    intro h
    change f (z ∅) = 1 at h
    exact zero_ne_one ((hf.empty hz).symm.trans h)
  up := fun {_ _} ha hsub => hf.upward hz ha hsub
  both := by
    intro A B ha hb
    change f (z A) = 1 at ha
    change f (z B) = 1 at hb
    change f (z (A ∩ B)) = 1
    have e := hf.parts hz A B
    rcases hf.2.1 (A \ B) with he | he
    · linarith
    · have hbc : f (z Bᶜ) = 1 := hf.upward hz he (fun _ hx => hx.2)
      linarith [hf.compl hz B]
  dichotomy := by
    intro A
    rcases hf.2.1 A with h | h
    · right
      change f (z Aᶜ) = 1
      linarith [hf.compl hz A]
    · exact Or.inl h

theorem vote_one_iff (U : Family) (A : Set ℕ) : vote U A = 1 ↔ U A := by
  classical
  by_cases h : U A <;> simp [vote, h]

theorem vote_union (hu : Ultra U) {A B : Set ℕ} (h : Disjoint A B) :
    vote U (A ∪ B) = vote U A + vote U B := by
  classical
  have hx : U A → U B → False := by
    intro ha hb
    exact hu.bottom (hu.up (hu.both ha hb)
      (fun _ ht => (Set.disjoint_left.mp h ht.1 ht.2).elim))
  by_cases ha : U A
  · have hb : ¬ U B := hx ha
    have hab : U (A ∪ B) := hu.up ha Set.subset_union_left
    simp [vote, ha, hb, hab]
  by_cases hb : U B
  · have hab : U (A ∪ B) := hu.up hb Set.subset_union_right
    simp [vote, ha, hb, hab]
  have hab : ¬ U (A ∪ B) := by
    intro he
    have hc := hu.both ((hu.dichotomy A).resolve_left ha)
      ((hu.dichotomy B).resolve_left hb)
    apply hu.bottom
    apply hu.up (hu.both he hc)
    intro x h'
    rcases h'.1 with hA | hB
    · exact (h'.2.1 hA).elim
    · exact (h'.2.2 hB).elim
  simp [vote, ha, hb, hab]

theorem BX35_ofUltra (hz : BinaryCode z) (hu : Ultra U)
    (h : ∀ A, f (z A) = vote U A) : Normalized z f := by
  refine ⟨(h _).trans ((vote_one_iff U _).mpr hu.top), ?_, ?_⟩
  · intro A
    rw [h]
    unfold vote
    split <;> simp
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ ⟨C, hc⟩
    obtain ⟨hd, he⟩ := (hz A B C).mp hc.symm
    rw [← hc, ← he, h (A ∪ B), h A, h B]
    exact vote_union hu hd

theorem BX35 (hz : BinaryCode z) (hinj : Function.Injective z) (U : Family) :
    Ultra U ↔ ∃ f : ℝ → ℚ, Normalized z f ∧ Decodes z f = U := by
  constructor
  · intro hu
    let f : ℝ → ℚ := fun x => vote U (Function.invFun z x)
    have h : ∀ A, f (z A) = vote U A := by
      intro A
      exact congrArg (vote U) (Function.leftInverse_invFun hinj A)
    refine ⟨f, BX35_ofUltra hz hu h, ?_⟩
    funext A
    apply propext
    change f (z A) = 1 ↔ U A
    rw [h, vote_one_iff]
  · rintro ⟨f, hf, rfl⟩
    exact BX35_toUltra hz hf

theorem BX35_uniqueOn {g : ℝ → ℚ} (hf : Normalized z f) (hg : Normalized z g)
    (he : Decodes z f = Decodes z g) : Set.EqOn f g (Set.range z) := by
  rintro _ ⟨A, rfl⟩
  have h : f (z A) = 1 ↔ g (z A) = 1 := by
    change Decodes z f A ↔ Decodes z g A
    rw [he]
  rcases hf.2.1 A with h₁ | h₁
  · rcases hg.2.1 A with h₂ | h₂
    · exact h₁.trans h₂.symm
    · linarith [h.mpr h₂]
  · exact h₁.trans (h.mp h₁).symm

end RoyalCourtWOB.PrimeReal
