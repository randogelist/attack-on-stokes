import CollatzUniformPrefixBound.Spine.CarrySelect
import CollatzUniformPrefixBound.Spine.Walk

/-! Counting without conditional probability. First fix the prefix, so the
predicted exit time is constant. Then fix the suffix for each tested length.
For a fixed prefix and suffix the middle word determines the whole word. -/
namespace CollatzUniformPrefixBound.Carry
open Finset
open scoped Classical
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Extract l pairs beginning at pair u, padding by zeros if necessary. -/
def cut {N : ℕ} (u l : ℕ) (w : Word N) : Word (2*l) :=
  fun i => decide (bitAt w (2*u+i.val) = 1)

theorem cut_bit {N : ℕ} (w : Word N) (u l i : ℕ) (hi : i < 2*l) :
    bitAt (cut u l w) i = bitAt w (2*u+i) := by
  rw [bitAt, dif_pos hi]
  have h := bitAt_le_one w (2*u+i)
  change (decide (bitAt w (2*u+i) = 1)).toNat = _
  rcases (show bitAt w (2*u+i) = 0 ∨ bitAt w (2*u+i) = 1 by omega) with hz | hz <;>
    rw [hz] <;> decide

theorem cut_pair {N : ℕ} (w : Word N) (u l i : ℕ) (hi : i < l) :
    pc (cut u l w) i = pc w (u+i) := by
  rw [pc,pc, cut_bit w u l (2*i) (by omega), cut_bit w u l (2*i+1) (by omega)]
  simp only [mul_add,add_assoc]

theorem cut_wt {N : ℕ} (w : Word N) (u l : ℕ) :
    wt (cut u l w) = ∑ i ∈ range l, pc w (u+i) := by
  rw [← ones_eq_wt, ← sum_pc]
  exact sum_congr rfl fun i hi => cut_pair w u l i (mem_range.mp hi)

private theorem eq_on_cut {N u l : ℕ} {w v : Word N}
    (h : cut u l w = cut u l v) (i : ℕ) (hl : 2*u ≤ i) (hu : i < 2*(u+l)) :
    bitAt w i = bitAt v i := by
  have he := congrArg (fun x : Word (2*l) => bitAt x (i-2*u)) h
  change bitAt (cut u l w) (i-2*u) = bitAt (cut u l v) (i-2*u) at he
  rw [cut_bit w u l (i-2*u) (by omega),cut_bit v u l (i-2*u) (by omega),Nat.add_sub_of_le hl] at he
  exact he

theorem cut_inj {n u l : ℕ} {w v : Word (2*n)}
    (hp : cut 0 u w = cut 0 u v)
    (hm : cut u l w = cut u l v)
    (hs : cut (u+l) (n-(u+l)) w = cut (u+l) (n-(u+l)) v) : w = v := by
  funext i
  have he : bitAt w i.val = bitAt v i.val := by
    by_cases h : i.val < 2*u
    · exact eq_on_cut hp i.val (by omega) (by omega)
    by_cases h' : i.val < 2*(u+l)
    · exact eq_on_cut hm i.val (by omega) h'
    exact eq_on_cut hs i.val (by omega) (by omega)
  rw [bitAt,bitAt,dif_pos i.isLt,dif_pos i.isLt] at he
  change (w i).toNat = (v i).toNat at he
  cases hw : w i <;> cases hv : v i <;> simp [hw,hv] at he ⊢

/-- Union bound with a common real-valued fibre estimate. -/
private theorem cover_card {α β : Type} (S : Finset α) (I : Finset β)
    (P : β → α → Prop) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ w ∈ S, ∃ i ∈ I, P i w)
    (hf : ∀ i ∈ I, ∀ T : Finset α, T ⊆ S → (∀ w ∈ T, P i w) →
      ∀ x ∈ T, (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ (I.card : ℝ) * B := by
  let F := fun i => S.filter (P i)
  have hs : S ⊆ I.biUnion F := by
    intro w hw
    obtain ⟨i,hi,hp⟩ := hc w hw
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hw,hp⟩⟩
  have ha : S.card ≤ ∑ i ∈ I, (F i).card :=
    (card_le_card hs).trans (by apply card_biUnion_le)
  calc
    _ ≤ ∑ i ∈ I, ((F i).card : ℝ) := by exact_mod_cast ha
    _ ≤ ∑ _i ∈ I, B := by
      refine sum_le_sum ?_
      intro i hi
      by_cases h : (F i).Nonempty
      · obtain ⟨x,hx⟩ := h
        exact hf i hi (F i) (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2) x hx
      · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
        exact hb
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem fibre_card {α : Type} {q : ℕ} (S : Finset α) (f : α → Word (2*q))
    {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ T : Finset α, T ⊆ S → ∀ x ∈ T, (∀ w ∈ T, f w = f x) →
      (T.card : ℝ) ≤ B) : (S.card : ℝ) ≤ (4:ℝ)^q * B := by
  have h := cover_card S univ (fun i w => f w = i) hb
    (fun w _ => ⟨f w,mem_univ _,rfl⟩)
    (fun _ _ T hT hh x hx => hf T hT x hx (fun w hw => (hh w hw).trans (hh x hx).symm))
  have hd : ((univ : Finset (Word (2*q))).card : ℝ) = 4^q := by
    simp [Word,Fintype.card_fun,pow_mul]
    <;> norm_num
  rwa [hd] at h

/-- With the past fixed, fixing the last n-u-l pairs costs exactly
4^(n-u-l) choices. Within each fibre only the intervening l pairs vary. -/
private theorem middle_bound {n u l : ℕ} (hu : u+l ≤ n) (S : Finset (Word (2*n)))
    (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ T : Finset (Word (2*n)), T ⊆ S → ∀ x ∈ T,
      (∀ w ∈ T, cut (u+l) (n-(u+l)) w = cut (u+l) (n-(u+l)) x) →
      ((T.image (cut u l)).card : ℝ) ≤ (4:ℝ)^l * B) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * B := by
  have he : (4:ℝ)^(n-u) * B = 4^(n-(u+l)) * (4^l * B) := by
    rw [← mul_assoc, ← pow_add,show n-(u+l)+l = n-u by omega]
  rw [he]
  refine fibre_card S (cut (u+l) (n-(u+l))) (by positivity) ?_
  intro T ht x hx hs
  have hinj : Set.InjOn (cut u l) (T : Set (Word (2*n))) := by
    intro w hw v hv heq
    exact cut_inj (hp w (ht hw) v (ht hv)) heq ((hs w hw).trans (hs v hv).symm)
  have h := hf T ht x hx hs
  rwa [card_image_of_injOn hinj] at h

def earlyCost (r L : ℕ) : ℝ := ((r:ℝ)+1)*(3/2)*(121/128)^L
def forcedCost (K L g : ℕ) : ℝ := (13*(g:ℝ)+1)^K / Real.sqrt ((L:ℝ)+1)
def cost (r K L g : ℕ) : ℝ := earlyCost r L + forcedCost K L g

private theorem early_bound {n r u L : ℕ} {z : ℤ} (hroom : u+depth z ≤ n)
    (hd : depth z ≤ r) (S : Finset (Word (2*n)))
    (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, ∃ l : ℕ, L ≤ l ∧ l < depth z ∧
       4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, pc w (u+i))) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * earlyCost r L := by
  let P := fun (l : ℕ) (w : Word (2*n)) => L ≤ l ∧ l < depth z ∧
    4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, pc w (u+i))
  have hcov : ∀ w ∈ S, ∃ l ∈ range (r+1), P l w := by
    intro w hw
    obtain ⟨l,h1,h2,h3⟩ := he w hw
    exact ⟨l,mem_range.mpr (by omega),h1,h2,h3⟩
  have heq : (4:ℝ)^(n-u) * earlyCost r L =
      ((range (r+1)).card : ℝ) * (4^(n-u) * (3/2 * (121/128)^L)) := by
    rw [earlyCost,card_range,Nat.cast_succ]; ring
  rw [heq]
  refine cover_card S _ P (by positivity) hcov ?_
  intro l _ T ht hP x hx
  obtain ⟨hl,hd',_⟩ := hP x hx
  refine middle_bound (u := u) (l := l) (by omega) T
    (fun w hw v hv => hp w (ht hw) v (ht hv)) (by positivity) ?_
  intro F hf _ _ _
  have htest : ∀ v ∈ F.image (cut u l), 4*(4:ℤ)^l ≤ 9*3^(wt v) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [cut_wt]
    exact (hP w (hf hw)).2.2
  have hdec : (121/128:ℝ)^l ≤ (121/128:ℝ)^L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  refine (early_paths _ htest).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec (by norm_num)) (by positivity)

private theorem forced_bound {n r u L K : ℕ} {z : ℤ} (hr : 17 ≤ r)
    (hroom : u+depth z+(Nat.log 2 r+1) ≤ n) (hl : L ≤ depth z)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (S : Finset (Word (2*n))) (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, Admits (3^(r+1)) (reduced z)
      (fun i => pc w (u+depth z+i)) (Nat.log 2 r+1) K
      (∑ i ∈ range (depth z), pc w (u+i))) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * forcedCost K L (Nat.log 2 r+1) := by
  refine middle_bound (u := u) (l := depth z) (by omega) S hp
    (by unfold forcedCost; positivity) ?_
  intro T ht x _ hs
  let c := pc (cut (u+depth z) (n-(u+depth z)) x)
  have htest : ∀ v ∈ T.image (cut u (depth z)),
      Admits (3^(r+1)) (reduced z) c (Nat.log 2 r+1) K (wt v) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [cut_wt]
    apply (he w (ht hw)).congr
    intro i hi
    unfold c
    rw [← hs w hw,cut_pair w (u+depth z) (n-(u+depth z)) i (by omega)]
  have hh := forced_fraction (c := c) hr hnz hz hl
    (fun i _ => pc_le_two (cut (u+depth z) (n-(u+depth z)) x) i) _ htest
  rw [div_le_iff₀ (by positivity), mul_comm _ ((4:ℝ)^depth z)] at hh
  simpa only [forcedCost,Nat.cast_add,Nat.cast_one] using hh

private theorem fixed_prefix {n r u L K : ℕ} {z : ℤ} (hr : 17 ≤ r)
    (hroom : u+depth z+(Nat.log 2 r+1) ≤ n) (hl : L ≤ depth z)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (S : Finset (Word (2*n))) (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, Alternative r (Nat.log 2 r+1) K u L z (pc w)) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * cost r K L (Nat.log 2 r+1) := by
  let E := fun w : Word (2*n) => ∃ l : ℕ, L ≤ l ∧ l < depth z ∧
       4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, pc w (u+i))
  have hd : depth z ≤ r := by
    have := (depth_spec hnz hz).2.2.1
    omega
  have h1 := early_bound (u := u) (L := L) (by omega : u+depth z ≤ n) hd (S.filter E)
    (fun w hw v hv => hp w (mem_filter.mp hw).1 v (mem_filter.mp hv).1)
    (fun w hw => (mem_filter.mp hw).2)
  have h2 := forced_bound (K := K) hr hroom hl hnz hz (S.filter (fun w => ¬ E w))
    (fun w hw v hv => hp w (mem_filter.mp hw).1 v (mem_filter.mp hv).1)
    (fun w hw => Or.resolve_left (he w (mem_filter.mp hw).1) (mem_filter.mp hw).2)
  have hcards : ((S.filter E).card : ℝ) + (S.filter (fun w => ¬ E w)).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) E
  rw [cost,mul_add,← hcards]
  exact add_le_add h1 h2

/-- Uniform estimate at a prescribed deterministic origin. We expose the
history only on fibres containing at least one member of the event. -/
theorem origin_bound {n r u L K : ℕ} (hr : 17 ≤ r)
    (S : Finset (Word (2*n))) (b : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hu : u ≤ n)
    (he : ∀ w ∈ S, L ≤ depth (b w u) ∧ u+depth (b w u)+(Nat.log 2 r+1) ≤ n ∧
      Alternative r (Nat.log 2 r+1) K u L (b w u) (pc w)) :
    (S.card : ℝ) ≤ cost r K L (Nat.log 2 r+1) * (4:ℝ)^n := by
  have hmul : cost r K L (Nat.log 2 r+1) * (4:ℝ)^n =
      4^u * (4^(n-u) * cost r K L (Nat.log 2 r+1)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hu,mul_comm]
  rw [hmul]
  refine fibre_card S (cut 0 u) (by unfold cost earlyCost forcedCost; positivity) ?_
  intro T ht x hx hp
  have hxt := ht hx
  obtain ⟨hl,hrm,_⟩ := he x hxt
  refine fixed_prefix hr hrm hl (hne x hxt u hu) (hb x hxt u hu) T
    (fun w hw v hv => (hp w hw).trans (hp v hv).symm) ?_
  intro w hw
  have hhist : b w u = b x u := by
    apply hh
    intro i hi
    have h1 := cut_pair w 0 u i hi
    rw [hp w hw,cut_pair x 0 u i hi,Nat.zero_add] at h1
    exact h1.symm
  rw [← hhist]
  exact (he w (ht hw)).2.2

/-- BXM.2, deterministic finite-word form. No restriction is imposed on the
suffix in the early-exit branch. In the forced branch the suffix is fixed
before applying the binomial atom estimate to the intervening segment. -/
theorem words_bound {r M n : ℕ} (hr : 1000 ≤ r) (hg : 100*(Nat.log 2 r+1) ≤ r)
    (hL : 1 ≤ r/(100*(2*M+1+1))) (hn : n = 9*r/10)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M) :
    let K := 2*M+1
    let L := r/(100*(K+1))
    let g := Nat.log 2 r+1
    (S.card:ℝ) ≤ ((K+1:ℕ):ℝ)*(((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
      ((13*(g:ℝ)+1)^K)/Real.sqrt ((L:ℝ)+1))*4^n := by
  subst n
  let K := 2*M+1
  let L := r/(100*(K+1))
  let g := Nat.log 2 r+1
  let P := fun (a : ℕ) (w : Word (2*(9*r/10))) =>
    L ≤ depth (b w (a*L)) ∧ a*L+depth (b w (a*L))+g ≤ 9*r/10 ∧
      Alternative r g K (a*L) L (b w (a*L)) (pc w)
  have hcov : ∀ w ∈ S, ∃ a ∈ range (K+1), P a w := by
    intro w hw
    obtain ⟨a,ha,ha'⟩ := cover_log hr hg (h w hw) (fun i _ => pc_le_two w i)
      (hb w hw) (hne w hw) (hm w hw) hL
    exact ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),ha'⟩
  change (S.card : ℝ) ≤ ((K+1:ℕ):ℝ) * cost r K L g * 4^(9*r/10)
  rw [mul_assoc, ← card_range (K+1)]
  refine cover_card S (range (K+1)) P (by unfold cost earlyCost forcedCost; positivity) hcov ?_
  intro a _ T ht hP x hx
  have hu : a*L ≤ 9*r/10 := by have := (hP x hx).2.1; omega
  exact origin_bound (r := r) (by omega) T b hh (fun w hw => hb w (ht hw))
    (fun w hw => hne w (ht hw)) hu hP

end
end CollatzUniformPrefixBound.Carry
