import LihWang.WX02.Spine.SixReplay
import LihWang.WX02.Spine.Frame
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! From the native ordered coefficient formula to a symmetric tensor
on six padded rows. The permutation count here follows the private
Counting.lean argument, now used also on the row frame. -/

noncomputable section
namespace LihWang.WX02.SixReplay
namespace Blocks
open Finset
variable {n k m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

theorem move_tuple (y z : Fin k ↪ Fin n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, τ (y i) = z i := by
  classical
  let f : Fin n → Fin n := Function.extend y z id
  have hf (i : Fin k) : f (y i) = z i := y.injective.extend_apply z id i
  have hi : Set.InjOn f (↑(univ.image y) : Set (Fin n)) := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [hf, hf] at hab
    exact congrArg y (z.injective hab)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (α := Fin n) (t := (univ : Finset (Fin n))) (s := univ.image y)
    (f := f) rfl (subset_univ _) hi
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), fun i => ?_⟩
  exact (hg (y i) (mem_image_of_mem y (mem_univ i))).trans (hf i)

private theorem perm_sum_same (y z : Fin k ↪ Fin n) (F : (Fin k ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), F (y.trans σ.toEmbedding)) =
      ∑ σ : Equiv.Perm (Fin n), F (z.trans σ.toEmbedding) := by
  obtain ⟨τ, hτ⟩ := move_tuple z y
  refine Fintype.sum_equiv (Equiv.equivCongr τ.symm (Equiv.refl (Fin n))) _ _ ?_
  intro σ
  apply congrArg F
  apply Function.Embedding.ext
  intro i
  change σ (y i) = σ (τ (z i))
  rw [hτ]

/-- Double count over permutations and ordered tuples, avoiding division. -/
theorem perm_average (y : Fin k ↪ Fin n) (F : (Fin k ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), F (y.trans σ.toEmbedding)) * (n.descFactorial k : ℝ) =
      ∑ _σ : Equiv.Perm (Fin n), ∑ x : Fin k ↪ Fin n, F x := by
  calc
    _ = ∑ _z : Fin k ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), F (y.trans σ.toEmbedding) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    _ = ∑ z : Fin k ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), F (z.trans σ.toEmbedding) :=
      sum_congr rfl (fun z _ => perm_sum_same y z F)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro σ _
      exact Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin k)) σ)
        (fun z => F (z.trans σ.toEmbedding)) F (fun _ => rfl)


/-- The factor dₙ is included so every identity is in the normalization of coeff. -/
def symmTensor (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (y : Fin k → Fin n) : ℝ :=
  (d n / 720) * ∑ σ : Equiv.Perm (Fin 6), ∏ i : Fin k, X A (R (σ (idx i.val))) (y i)

def distinctSum (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) (p : Fin k → Fin m) : ℝ :=
  ∑ e : Fin m ↪ Fin n, symmTensor A R (fun i => e (p i))

def freeSum (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) (p : Fin k → Fin m) : ℝ :=
  ∑ e : Fin m → Fin n, symmTensor A R (fun i => e (p i))

def pick (hk : k ≤ 6) : Fin k ↪ Fin 6 :=
  ⟨fun i => idx i.val, by
    intro i j h
    have e := congrArg Fin.val h
    change i.val % 6 = j.val % 6 at e
    rw [Nat.mod_eq_of_lt (by omega : i.val < 6), Nat.mod_eq_of_lt (by omega : j.val < 6)] at e
    exact Fin.ext e⟩

private theorem frame_sum (hR : Frame A R) (y : Fin k ↪ Fin n) :
    (∑ e : Fin k ↪ Fin 6, ∏ i : Fin k, X A (R (e i)) (y i)) =
    ∑ e : Fin k ↪ Fin n, ∏ i : Fin k, X A (e i) (y i) := by
  classical
  let f (e : Fin k ↪ Fin 6) : Fin k ↪ Fin n := e.trans ⟨R,hR.1⟩
  have hi : Function.Injective f := by
    intro e e' he
    apply Function.Embedding.ext
    intro i
    exact hR.1 (congrArg (fun u : Fin k ↪ Fin n => u i) he)
  let F (e : Fin k ↪ Fin n) := ∏ i : Fin k, X A (e i) (y i)
  calc
    _ = ∑ e ∈ univ.image f, F e := by rw [sum_image hi.injOn] <;> rfl
    _ = ∑ e, F e := by
      refine sum_subset (subset_univ _) ?_
      intro e _ he
      have hb : ∃ i, e i ∉ Set.range R := by
        by_contra h
        have hpre : ∀ i, ∃ j, R j = e i := by
          intro i
          exact Classical.byContradiction fun hne => h ⟨i, hne⟩
        let g (i : Fin k) := Classical.choose (hpre i)
        have hg (i : Fin k) : R (g i) = e i := Classical.choose_spec (hpre i)
        have hgi : Function.Injective g := fun i j h => e.injective
          ((hg i).symm.trans ((congrArg R h).trans (hg j)))
        exact he (mem_image.mpr ⟨⟨g,hgi⟩, mem_univ _, Function.Embedding.ext hg⟩)
      obtain ⟨i,hi'⟩ := hb
      exact prod_eq_zero (mem_univ i) (hR.2 _ hi' (y i))

theorem diagonal (hn : 6 ≤ n) (hR : Frame A R) (hk : k ≤ 6) :
    coeff A k * ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) =
      ((6 : ℕ).descFactorial k : ℝ) * distinctSum A R (id : Fin k → Fin k) := by
  rw [coeff_ordered A (by omega) (by omega : k ≤ n)]
  unfold ordered distinctSum
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro y _
  rw [← frame_sum hR y]
  let F (e : Fin k ↪ Fin 6) := ∏ i : Fin k, X A (R (e i)) (y i)
  have he := perm_average (pick hk) F
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin,
    show (6 : ℕ).factorial = 720 by decide, Nat.cast_ofNat] at he
  change d n * (∑ e, F e) = ((6 : ℕ).descFactorial k : ℝ) *
    (d n / 720 * ∑ σ : Equiv.Perm (Fin 6), F ((pick hk).trans σ.toEmbedding))
  calc
    _ = (d n / 720) * (720 * ∑ e, F e) := by ring
    _ = _ := by rw [← he]; ring

theorem tensor_relabel (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (hk : k ≤ 6) (π : Equiv.Perm (Fin k)) (y : Fin k → Fin n) :
    symmTensor A R (fun i => y (π i)) = symmTensor A R y := by
  let F (e : Fin k ↪ Fin 6) := ∏ i : Fin k, X A (R (e i)) (y i)
  have he := perm_sum_same (π.symm.toEmbedding.trans (pick hk)) (pick hk) F
  unfold symmTensor
  apply congrArg (fun t : ℝ => d n / 720 * t)
  refine Eq.trans ?_ he
  refine sum_congr rfl ?_
  intro σ _
  unfold F
  refine Fintype.prod_equiv π _ _ ?_
  intro i
  change X A (R (σ (idx i.val))) (y (π i)) =
    X A (R (σ (idx (π.symm (π i)).val))) (y (π i))
  rw [π.symm_apply_apply]

def permOf (a b : Fin k → Fin k) (h : ∀ i, b (a i) = i) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective a (Finite.injective_iff_bijective.mp
    (show Function.LeftInverse b a from h).injective)

theorem relabel (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    {p q : Fin k → Fin m} (hk : k ≤ 6) (a b : Fin k → Fin k) (c d' : Fin m → Fin m)
    (ha : ∀ i, b (a i) = i) (hc : ∀ i, d' (c i) = i) (he : ∀ i, p i = c (q (a i))) :
    distinctSum A R p = distinctSum A R q := by
  let π := permOf a b ha
  let τ := permOf c d' hc
  unfold distinctSum
  refine Fintype.sum_equiv (Equiv.embeddingCongr τ.symm (Equiv.refl (Fin n))) _ _ ?_
  intro e
  have he' : (fun i => e (p i)) = fun i => e (τ (q (π i))) := by
    funext i
    exact congrArg e (he i)
  rw [he']
  exact tensor_relabel A R hk π (fun i => e (τ (q i)))

/-- Split the free first column into an unused choice and one collision.
All other columns are distinct. -/
theorem peel (F : (Fin (m+1) → Fin n) → ℝ) :
    (∑ e : Fin (m+1) ↪ Fin n, F e) +
      (∑ i : Fin m, ∑ e : Fin m ↪ Fin n, F (Fin.cons (e i) e)) =
      ∑ e : Fin m ↪ Fin n, ∑ j : Fin n, F (Fin.cons j e) := by
  classical
  let G (p : (Fin m ↪ Fin n) × Fin n) := F (Fin.cons p.2 p.1)
  let P (p : (Fin m ↪ Fin n) × Fin n) := p.2 ∉ Set.range p.1
  let rest (e : Fin (m+1) ↪ Fin n) : Fin m ↪ Fin n :=
    ⟨fun i => e i.succ, fun _ _ h => Fin.succ_injective _ (e.injective h)⟩
  have hh : (∑ e : Fin (m+1) ↪ Fin n, F e) = ∑ p ∈ univ.filter P, G p := by
    refine sum_bij (fun e _ => (rest e,e 0)) ?_ ?_ ?_ ?_
    · intro e _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rintro ⟨i,hi⟩
      exact Fin.succ_ne_zero i (e.injective hi)
    · intro e _ y _ h
      apply Function.Embedding.ext
      intro i
      cases i using Fin.cases with
      | zero => exact congrArg Prod.snd h
      | succ i =>
        exact congrArg (fun p : (Fin m ↪ Fin n) × Fin n => p.1 i) h
    · rintro ⟨e,j⟩ hp
      have hj : j ∉ Set.range e := (mem_filter.mp hp).2
      let g : Fin (m+1) ↪ Fin n := ⟨Fin.cons j e, Fin.cons_injective_of_injective hj e.injective⟩
      refine ⟨g,mem_univ _,Prod.ext ?_ ?_⟩
      · apply Function.Embedding.ext
        intro i
        exact Fin.cons_succ (α := fun _ : Fin (m+1) => Fin n) j e i
      · exact Fin.cons_zero (α := fun _ : Fin (m+1) => Fin n) j e
    · intro e _
      apply congrArg F
      exact (Fin.cons_self_tail (α := fun _ : Fin (m+1) => Fin n) e).symm
  have hc : (∑ i : Fin m, ∑ e : Fin m ↪ Fin n, F (Fin.cons (e i) e)) =
      ∑ p ∈ univ.filter (fun p => ¬ P p), G p := by
    rw [← Fintype.sum_prod_type (fun p : Fin m × (Fin m ↪ Fin n) => F (Fin.cons (p.2 p.1) p.2))]
    refine sum_bij (fun p _ => (p.2,p.2 p.1)) ?_ ?_ ?_ ?_
    · intro p _
      exact mem_filter.mpr ⟨mem_univ _,fun h => h ⟨p.1,rfl⟩⟩
    · rintro ⟨i,e⟩ _ ⟨j,f⟩ _ he
      have h : e = f := congrArg Prod.fst he
      subst f
      exact Prod.ext (e.injective (congrArg Prod.snd he)) rfl
    · rintro ⟨e,j⟩ hp
      have hj : j ∈ Set.range e := Classical.byContradiction (mem_filter.mp hp).2
      obtain ⟨i,rfl⟩ := hj
      exact ⟨(i,e),mem_univ _,rfl⟩
    · intro p _
      rfl
  rw [hh,hc, sum_filter_add_sum_filter_not, Fintype.sum_prod_type] <;> rfl

def merge (p : Fin k → Fin (m+1)) (j : Fin m) : Fin k → Fin m :=
  fun i => (Fin.cons j id : Fin (m+1) → Fin m) (p i)

def mixed (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (p : Fin k → Fin (m+1)) : ℝ :=
  ∑ e : Fin m ↪ Fin n, ∑ j : Fin n,
    symmTensor A R (fun i => (Fin.cons j e : Fin (m+1) → Fin n) (p i))

theorem step (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (p : Fin k → Fin (m+1)) :
    distinctSum A R p + ∑ j : Fin m, distinctSum A R (merge p j) = mixed A R p := by
  have he (e : Fin m ↪ Fin n) (j : Fin m) (i : Fin (m+1)) :
      (Fin.cons (e j) e : Fin (m+1) → Fin n) i =
        e ((Fin.cons j id : Fin (m+1) → Fin m) i) := by
    cases i using Fin.cases <;> simp
  have h := peel (fun f : Fin (m+1) → Fin n => symmTensor A R (fun i => f (p i)))
  simp only [he] at h
  exact h

theorem single (hA : DS A) (R : Fin 6 → Fin n)
    (p : Fin (k+1) → Fin (m+1)) (hp : p 0 = 0) (ht : ∀ i : Fin k, p i.succ ≠ 0) :
    mixed A R p = 0 := by
  unfold mixed
  refine sum_eq_zero ?_
  intro e _
  let f (j : Fin n) : Fin (m+1) → Fin n := Fin.cons j e
  have hh (i : Fin k) (j : Fin n) : f j (p i.succ) = f (R 0) (p i.succ) := by
    have hu := ht i
    generalize p i.succ = a at hu ⊢
    cases a using Fin.cases
    · exact (hu rfl).elim
    · simp [f]
  unfold symmTensor
  rw [← mul_sum, sum_comm]
  refine mul_eq_zero.mpr (Or.inr ?_)
  refine sum_eq_zero ?_
  intro σ _
  let b := ∏ i : Fin k, X A (R (σ (idx i.succ.val))) (f (R 0) (p i.succ))
  change (∑ j : Fin n, ∏ i : Fin (k+1), X A (R (σ (idx i.val))) (f j (p i))) = 0
  calc
    _ = ∑ j : Fin n, X A (R (σ (idx 0))) j * b := by
      refine sum_congr rfl ?_
      intro j _
      rw [Fin.prod_univ_succ, hp]
      change X A (R (σ (idx 0))) j * _ = _
      apply congrArg (fun z : ℝ => X A (R (σ (idx 0))) j * z)
      refine prod_congr rfl ?_
      intro i _
      rw [hh i j]
    _ = 0 := by rw [← sum_mul, X_row_sum hA, zero_mul]

theorem tuple_sum (F : (Fin (m+1) → Fin n) → ℝ) :
    (∑ e : Fin (m+1) → Fin n, F e) =
      ∑ j : Fin n, ∑ e : Fin m → Fin n, F (Fin.cons j e) := by
  let L := Fin.consEquiv (fun _ : Fin (m+1) => Fin n)
  rw [← Fintype.sum_equiv L (fun x => F (L x)) F (fun _ => rfl), Fintype.sum_prod_type] <;> rfl

theorem one_sum (F : (Fin 1 → Fin n) → ℝ) :
    (∑ e : Fin 1 ↪ Fin n, F e) = ∑ e : Fin 1 → Fin n, F e := by
  classical
  refine sum_bij (fun e _ => (e : Fin 1 → Fin n)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro e _ e' _ h
    exact Function.Embedding.ext (congrFun h)
  · intro f _
    exact ⟨⟨f, fun i j _ => Subsingleton.elim i j⟩,mem_univ _,rfl⟩

theorem one_block (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (p : Fin k → Fin 1) : distinctSum A R p = freeSum A R p :=
  one_sum (fun e => symmTensor A R (fun i => e (p i)))

theorem two_blocks (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (p : Fin k → Fin 2) : mixed A R p = freeSum A R p := by
  unfold mixed freeSum
  rw [sum_comm, tuple_sum]
  refine sum_congr rfl ?_
  intro j _
  exact one_sum (fun e => symmTensor A R (fun i => (Fin.cons j e : Fin 2 → Fin n) (p i)))

theorem three_blocks (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (p : Fin k → Fin 3) :
    mixed A R p + freeSum A R (fun i => (![0,1,1] : Fin 3 → Fin 2) (p i)) =
    freeSum A R p := by
  unfold mixed freeSum
  rw [sum_comm,
    tuple_sum (m := 1), tuple_sum (m := 2), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  let F (e : Fin 2 → Fin n) :=
    symmTensor A R (fun i => (Fin.cons j e : Fin 3 → Fin n) (p i))
  have h := peel F
  rw [Fin.sum_univ_one, one_sum (fun e => F (Fin.cons (e 0) e)),
    one_sum (fun e => ∑ l : Fin n, F (Fin.cons l e)), sum_comm, ← tuple_sum F] at h
  refine Eq.trans ?_ h
  apply congrArg (fun z : ℝ => (∑ e : Fin 2 ↪ Fin n, F e) + z)
  refine sum_congr rfl ?_
  intro e _
  apply congrArg (symmTensor A R)
  funext i
  have hcons (a : Fin 3) :
      (Fin.cons j e : Fin 2 → Fin n) ((![0,1,1] : Fin 3 → Fin 2) a) =
        (Fin.cons j (Fin.cons (e 0) e) : Fin 3 → Fin n) a := by
    fin_cases a <;> rfl
  exact hcons (p i)

end Blocks
end LihWang.WX02.SixReplay
end
