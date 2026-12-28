import RoyalCourtHistory.Spine.Sequences

/-! A diagonal argument selects a sequence from the same marker family,
without assuming an additional supply above a given list of bounds. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

private def key (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => f k

private def code (n : ℕ) (f : ℕ → ℕ) : Set ℕ :=
  {z | snd z = key n f (fst z)}

private theorem code_eq {n m : ℕ} {f g : ℕ → ℕ} (h : code n f = code m g) :
    n = m ∧ f = g := by
  have he (i : ℕ) : key n f i = key m g i := by
    have hh : pack i (key n f i) ∈ code n f := by
      change snd (pack i (key n f i)) = key n f (fst (pack i (key n f i)))
      simp only [snd_pack,fst_pack]
    rw [h] at hh
    change snd (pack i (key n f i)) = key m g (fst (pack i (key n f i))) at hh
    simpa only [snd_pack,fst_pack] using hh
  exact ⟨he 0,funext (fun i => he (i+1))⟩

private def flag (k : ℕ) : Set ℕ := {pack 0 k}

private theorem flag_ne (k n : ℕ) (f : ℕ → ℕ) : flag k ≠ code n f := by
  intro h
  have hx : pack 1 (key n f 1) ∈ code n f := by
    change snd (pack 1 (key n f 1)) = key n f (fst (pack 1 (key n f 1)))
    simp only [snd_pack,fst_pack]
  rw [← h] at hx
  have e : pack 1 (key n f 1) = pack 0 k := hx
  have hh := congrArg fst e
  simp only [fst_pack] at hh
  exact Nat.one_ne_zero hh

theorem avoid_sequence (m : Markers) (D : ℕ → Point) :
    ∃ t : ℕ → Labels, Function.Injective t ∧ ∀ k n, ¬ RK (m.pt (t k)) (D n) := by
  classical
  let hit (S : Set ℕ) : Prop :=
    ∃ n f i, code n f = S ∧ Push (D n) f (m.pt i) ∧ S ∈ i
  let t (k : ℕ) : Labels :=
    {S | S = flag k ∨ ((∃ n f, code n f = S) ∧ ¬ hit S)}
  have flag_mem (k j : ℕ) (h : flag k ∈ t j) : k = j := by
    rcases h with he | ⟨⟨n,f,hf⟩,_⟩
    · have hkj : pack 0 k ∈ flag j := by rw [← he] <;> rfl
      have e : pack 0 k = pack 0 j := hkj
      simpa only [snd_pack] using congrArg snd e
    · exact (flag_ne k n f hf.symm).elim
  refine ⟨t,?_,?_⟩
  · intro k j he
    apply flag_mem
    rw [← he]
    exact Or.inl rfl
  · rintro k n ⟨f,hf⟩
    have no : code n f ∉ t k := by
      intro hx
      have hh : hit (code n f) := ⟨n,f,t k,rfl,hf,hx⟩
      rcases hx with e | ⟨_,hno⟩
      · exact flag_ne k n f e.symm
      · exact hno hh
    apply no
    refine Or.inr ⟨⟨n,f,rfl⟩,?_⟩
    rintro ⟨j,g,i,hc,hg,hmem⟩
    obtain ⟨hj,hg'⟩ := code_eq hc
    subst j
    subst g
    have hh : m.pt i = m.pt (t k) := hg.eq.symm.trans hf.eq
    have hi : i = t k := by
      by_contra hn
      apply m.avoid hn
      rw [hh]
      exact RK.refl _
    subst i
    exact no hmem

theorem sequence_counterexample {p : Set Orbit} (b : Ladder p) {L : Point}
    (hl : WeakP L) (m : Markers) :
    ∃ x y : ℕ → Orbit, seqLift b L x < seqLift b L y ∧ ∀ n, ¬ x n ≤ y n := by
  let D : ℕ → Point := Nat.rec (motive := fun _ => Point) L (fun i _ => rep (b.d i))
  obtain ⟨t,ht,hn⟩ := avoid_sequence m D
  refine unrestricted_failure b hl (fun i => m.pt (t i)) (fun i => m.weak _) ?_
    (fun i => hn i 0) ?_
  · intro i j h
    exact m.avoid (fun h' => h (ht h'))
  · intro i j h
    apply hn i (j+1)
    have hh : cls (m.pt (t i)) ≤ cls (rep (b.d j)) := by rwa [cls_rep]
    exact cls_le.mp hh

end
end RoyalCourtHistory
