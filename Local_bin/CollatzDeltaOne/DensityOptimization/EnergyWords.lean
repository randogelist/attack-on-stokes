import CollatzDeltaOne.Positive.EnergyWindow

/-! Fibre counting adapted from CarryWords and Attenuation. The
budget is now the sum of absolute carries in the paired word. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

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

def budgetCost (K L g : ℕ) : ℝ := ((16:ℝ)^K*(8/7:ℝ)^g) / Real.sqrt ((L:ℝ)+1) + 1/2^60
def expense (r K L g : ℕ) : ℝ := earlyCost r L + budgetCost K L g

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
    (hroom : u+depth z+(span r) ≤ n) (hl : L ≤ depth z)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (S : Finset (Word (2*n))) (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, Budget (3^(r+1)) (reduced z)
      (fun i => pc w (u+depth z+i)) (span r) K
      (∑ i ∈ range (depth z), pc w (u+i))) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * budgetCost K L (span r) := by
  refine middle_bound (u := u) (l := depth z) (by omega) S hp
    (by unfold budgetCost; positivity) ?_
  intro T ht x _ hs
  let c := pc (cut (u+depth z) (n-(u+depth z)) x)
  have htest : ∀ v ∈ T.image (cut u (depth z)),
      Budget (3^(r+1)) (reduced z) c (span r) K (wt v) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [cut_wt]
    apply (he w (ht hw)).congr
    intro i hi
    unfold c
    rw [← hs w hw,cut_pair w (u+depth z) (n-(u+depth z)) i (by omega)]
  have hh := budget_fraction (c := c) hr hnz hz hl
    (fun i _ => pc_le_two (cut (u+depth z) (n-(u+depth z)) x) i) _ htest
  rw [div_le_iff₀ (by positivity), mul_comm _ ((4:ℝ)^depth z)] at hh
  simpa only [budgetCost,Nat.cast_add,Nat.cast_one] using hh

private theorem fixed_prefix {n r u L K : ℕ} {z : ℤ} (hr : 17 ≤ r)
    (hroom : u+depth z+(span r) ≤ n) (hl : L ≤ depth z)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (S : Finset (Word (2*n))) (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, Options r (span r) K u L z (pc w)) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * expense r K L (span r) := by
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
  rw [expense,mul_add,← hcards]
  exact add_le_add h1 h2

/-- Uniform estimate at a prescribed deterministic origin. We expose the
history only on fibres containing at least one member of the event. -/
theorem origin_estimate {n r u L K : ℕ} (hr : 17 ≤ r)
    (S : Finset (Word (2*n))) (b : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hu : u ≤ n)
    (he : ∀ w ∈ S, L ≤ depth (b w u) ∧ u+depth (b w u)+(span r) ≤ n ∧
      Options r (span r) K u L (b w u) (pc w)) :
    (S.card : ℝ) ≤ expense r K L (span r) * (4:ℝ)^n := by
  have hmul : expense r K L (span r) * (4:ℝ)^n =
      4^u * (4^(n-u) * expense r K L (span r)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hu,mul_comm]
  rw [hmul]
  refine fibre_card S (cut 0 u) (by unfold expense earlyCost budgetCost; positivity) ?_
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
theorem word_estimate {r K n : ℕ} (hr : 10000 ≤ r) (hg : 1000*(span r) ≤ r)
    (hL : 1 ≤ r/(1000*(K+1))) (hn : n = 319*r/400)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, fuel (m w) n ≤ K) :
    let L := r/(1000*(K+1))
    let g := span r
    (S.card:ℝ) ≤ ((K+1:ℕ):ℝ)*(((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
      (((16:ℝ)^K*(8/7:ℝ)^g)/Real.sqrt ((L:ℝ)+1)+1/2^60))*4^n := by
  subst n
  let L := r/(1000*(K+1))
  let g := span r
  let P := fun (a : ℕ) (w : Word (2*(319*r/400))) =>
    L ≤ depth (b w (a*L)) ∧ a*L+depth (b w (a*L))+g ≤ 319*r/400 ∧
      Options r g K (a*L) L (b w (a*L)) (pc w)
  have hcov : ∀ w ∈ S, ∃ a ∈ range (K+1), P a w := by
    intro w hw
    obtain ⟨a,ha,ha'⟩ := coverage hr hg (h w hw) (fun i _ => pc_le_two w i)
      (hb w hw) (hne w hw) (hm w hw) hL
    exact ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),ha'⟩
  change (S.card : ℝ) ≤ ((K+1:ℕ):ℝ) * expense r K L g * 4^(319*r/400)
  rw [mul_assoc, ← card_range (K+1)]
  refine cover_card S (range (K+1)) P (by unfold expense earlyCost budgetCost; positivity) hcov ?_
  intro a _ T ht hP x hx
  have hu : a*L ≤ 319*r/400 := by have := (hP x hx).2.1; omega
  exact origin_estimate (r := r) (by omega) T b hh (fun w hw => hb w (ht hw))
    (fun w hw => hne w (ht hw)) hu hP

theorem few_carries {i K n h t j : ℕ} {z : Res h}
    (hi : 10000 ≤ i) (hg : 1000*(span i) ≤ i)
    (hL : 1 ≤ i/(1000*(K+1))) (hn : n = 319*i/400)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, fuel (phaseCarry z t j (pc w)) n ≤ K) :
    (S.card:ℝ) ≤ ((K+1:ℕ):ℝ)*expense i K (i/(1000*(K+1))) (span i) * 4^n := by
  refine word_estimate (K := K) hi hg hL hn S
    (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
    (fun _ _ _ he => red_history z t j he)
    (fun w _ => red_chain z hij (pc w) ht)
    (fun w _ => red_centered z hij t (pc w) n) ?_ hs
  · intro w hmem u hu
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w hmem) hu

#print axioms few_carries

end CollatzDeltaOne.Positive.Sharp.Energy
end
