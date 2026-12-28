import RoyalCourtWOB.PrimeReal.Spine.BX35

/-!
BX37. The trace on the old Boolean algebra need not be an ultrafilter
on all current sets. A countable part can be met by moving one whole
array along an increasing sequence. The ambient existence proof does
not infer membership in any House.
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section

universe u

structure OldTrace (O V : Family) : Prop where
  old : ∀ A, V A → O A
  sides : ∀ A, O A → V A ∨ V Aᶜ
  top : V Set.univ
  both : ∀ {A B}, V A → V B → V (A ∩ B)
  infinite : ∀ A, V A → A.Infinite
  tails : ∀ k, V (Set.Ici k)

def moved (e : ℕ → ℕ) (U : Family) : Family := fun A => U (e ⁻¹' A)

def SelectiveOnNat (U : Family) : Prop :=
  ∀ f : ℕ → ℕ, ∃ A, U A ∧ ((∃ k, ∀ n ∈ A, f n = k) ∨ Set.InjOn f A)

def BelowRK (U V : Family) : Prop := ∃ f : ℕ → ℕ, moved f V = U

structure Supply (M : House) (ι : Type u) where
  seed : ι → Family
  inside : ∀ i, M.family (seed i)
  ultra : ∀ i, Ultra (seed i)
  free : ∀ i, Free (seed i)
  selective : ∀ i, SelectiveOnNat (seed i)
  apart : ∀ i j, i ≠ j → ¬ BelowRK (seed i) (seed j)
  move : ∀ (e : ℕ → ℕ), Function.Injective e → ∀ i, M.family (moved e (seed i))

variable {O V U : Family} {M : House} {ι : Type u}

theorem ultra_conflict (hu : Ultra U) (A : Set ℕ) (ha : U A) (hn : U Aᶜ) : False :=
  hu.bottom (hu.up (hu.both ha hn) (fun _ hx => (hx.2 hx.1).elim))

theorem ultra_tails (hu : Ultra U) (hf : Free U) (k : ℕ) : U (Set.Ici k) := by
  rcases hu.dichotomy (Set.Ici k) with h | h
  · exact h
  · exfalso
    apply hf _ h
    refine (Set.finite_Iio k).subset ?_
    intro n hn
    change ¬ k ≤ n at hn
    exact lt_of_not_ge hn

theorem moved_ultra (e : ℕ → ℕ) (hu : Ultra U) : Ultra (moved e U) where
  top := hu.top
  bottom := hu.bottom
  up := fun {_ _} hs hst => hu.up hs (fun _ hx => hst hx)
  both := fun {_ _} hs ht => hu.both hs ht
  dichotomy := fun A => hu.dichotomy (e ⁻¹' A)

theorem moved_free {e : ℕ → ℕ} (he : Function.Injective e) (hf : Free U) :
    Free (moved e U) := by
  intro A hA hfin
  apply hf (e ⁻¹' A) hA
  refine (hfin.image (Function.invFun e)).subset ?_
  intro n hn
  exact ⟨e n,hn,Function.leftInverse_invFun he n⟩

theorem moved_selective (e : ℕ → ℕ) (hu : Ultra U) (hs : SelectiveOnNat U) :
    SelectiveOnNat (moved e U) := by
  intro f
  obtain ⟨A,hA,h⟩ := hs (f ∘ e)
  refine ⟨e '' A, hu.up hA (fun n hn => ⟨n,hn,rfl⟩), ?_⟩
  rcases h with ⟨k,hk⟩ | hinj
  · left
    refine ⟨k, ?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact hk n hn
  · right
    rintro _ ⟨n,hn,rfl⟩ _ ⟨m,hm,rfl⟩ heq
    exact congrArg e (hinj hn hm heq)

theorem moved_reflects {e : ℕ → ℕ} (he : Function.Injective e)
    (h : BelowRK (moved e U) (moved e V)) : BelowRK U V := by
  obtain ⟨f, hf⟩ := h
  let g := Function.invFun e
  have inv : Function.LeftInverse g e := Function.leftInverse_invFun he
  refine ⟨g ∘ f ∘ e, ?_⟩
  funext A
  have hx : V ((g ∘ f ∘ e) ⁻¹' A) = U (e ⁻¹' (g ⁻¹' A)) :=
    congrFun hf (g ⁻¹' A)
  have heq : e ⁻¹' (g ⁻¹' A) = A := by
    ext n
    change g (e n) ∈ A ↔ n ∈ A
    rw [inv n]
  exact hx.trans (congrArg U heq)

theorem OldTrace.ambient (t : OldTrace O V) :
    ∃ U, Ultra U ∧ Free U ∧ ExtendsFamily V U := by
  let p : Filter ℕ := {
    sets := {s | ∃ A, V A ∧ A ⊆ s}
    univ_sets := ⟨Set.univ, t.top, Set.Subset.rfl⟩
    sets_of_superset := by
      rintro s s' ⟨A,hA,hs⟩ hss
      exact ⟨A,hA,hs.trans hss⟩
    inter_sets := by
      rintro s s' ⟨A,hA,hs⟩ ⟨B,hB,hs'⟩
      exact ⟨A ∩ B,t.both hA hB,fun _ h => ⟨hs h.1, hs' h.2⟩⟩
  }
  letI : Filter.NeBot p := by
    refine ⟨?_⟩
    intro he
    have hempty : (∅ : Set ℕ) ∈ p := by rw [he]; simp
    obtain ⟨A,hA,hsub⟩ := (show ∃ A, V A ∧ A ⊆ ∅ from hempty)
    exact t.infinite A hA (Set.finite_empty.subset hsub)
  let u := Ultrafilter.of p
  let g : Filter ℕ := ↑u
  let W : Family := fun A => A ∈ g
  have hg : g ≤ p := Ultrafilter.of_le p
  have hw : Ultra W := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · exact Filter.univ_mem
    · exact Filter.empty_notMem (↑u : Filter ℕ)
    · intro s s' hs hss
      exact Filter.mem_of_superset hs hss
    · intro s s' hs ht
      exact Filter.inter_mem hs ht
    · intro s
      exact u.mem_or_compl_mem s
  have he : ExtendsFamily V W := fun A hA =>
    hg (show A ∈ p from ⟨A,hA,Set.Subset.rfl⟩)
  refine ⟨W,hw,?_,he⟩
  intro A hA hfin
  obtain ⟨k,hk⟩ := hfin.bddAbove
  refine hw.bottom (hw.up (hw.both hA (he _ (t.tails (k+1)))) ?_)
  rintro n ⟨hn,hle⟩
  exact (Nat.not_succ_le_self k (le_trans hle (hk hn))).elim

def segment (c : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => c 0
  | n+1 => segment c n ∩ c (n+1)

theorem segment_mem {c : ℕ → Set ℕ} {m n x : ℕ}
    (h : x ∈ segment c n) (hm : m ≤ n) : x ∈ c m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact h
  | succ n ih =>
    rw [segment] at h
    rcases Nat.eq_or_lt_of_le hm with he | hl
    · subst m
      exact h.2
    · exact ih h.1 (Nat.le_of_lt_succ hl)

/-- A single strictly increasing diagonal works for all free seeds. -/
theorem OldTrace.diagonal (t : OldTrace O V) {S : Set (Set ℕ)}
    (hc : S.Countable) (hs : ∀ A ∈ S, V A) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ A ∈ S, ∃ k, ∀ n ≥ k, e n ∈ A := by
  classical
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp hc
  let c : ℕ → Set ℕ := fun n => if f n ∈ S then f n else Set.univ
  have hvc (n : ℕ) : V (c n) := by
    unfold c
    split
    · exact hs _ (by assumption)
    · exact t.top
  have hv (n : ℕ) : V (segment c n) := by
    induction n with
    | zero => exact hvc 0
    | succ n ih => exact t.both ih (hvc _)
  have pick (n k : ℕ) : ∃ x ∈ segment c n, k < x := by
    by_contra hn
    apply t.infinite _ (hv n)
    apply (Set.finite_Iic k).subset
    intro x hx
    exact le_of_not_gt (fun h => hn ⟨x,hx,h⟩)
  choose pickAt hnext hgt using pick
  let e : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) (pickAt 0 0) (fun n v => pickAt (n+1) v)
  have hem (n : ℕ) : e n ∈ segment c n := by
    cases n with
    | zero => exact hnext 0 0
    | succ n => exact hnext (n+1) (e n)
  refine ⟨e, strictMono_nat_of_lt_succ (fun n => hgt (n+1) (e n)), ?_⟩
  intro A hA
  obtain ⟨k, rfl⟩ := hf hA
  refine ⟨k, fun n hn => ?_⟩
  simpa only [c, if_pos hA] using segment_mem (hem n) hn

end
end RoyalCourtWOB.PrimeReal
