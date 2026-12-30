import CollatzDeltaOne.Positive.TowardOne.Product
import CollatzDeltaOne.Positive.TowardOne.Separation

/-! Average over the four possible lifts of a fixed residue of the
starting phase. For each lift we charge the largest actual damping
factor in that fibre. Distinct lifts have separated representatives.
The leaf estimate applies to a single residue modulo 4^g. -/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem regroup {α β : Type} [DecidableEq β] (S : Finset α) (I : Finset β)
    (f : α → β) (h : ∀ w ∈ S, f w ∈ I) (F : α → ℝ) :
    (∑ w ∈ S, F w) = ∑ a ∈ I, ∑ w ∈ S.filter (fun w => f w = a), F w := by
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun w hw => by simp [h w hw]

private theorem split_cost {α : Type} {r g k : ℕ} {c : ℕ → ℕ}
    (hc : ∀ i < g, c i ≤ 2) (hk : k < g)
    (S : Finset α) (b m : α → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) c (b w) (m w) g)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) g)
    (ht : ∀ w ∈ S, 40000 * 3^(2*g) * |b w 0| ≤ (3:ℤ)^(r+1))
    (hp : ∀ w ∈ S, ∀ v ∈ S, key k (b w) = key k (b v))
    (F : α → ℝ) (hF : ∀ w ∈ S, 0 ≤ F w) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ T ⊆ S, (∀ w ∈ T, ∀ v ∈ T, key (k+1) (b w) = key (k+1) (b v)) →
      (∑ w ∈ T, F w) ≤ B) :
    (∑ w ∈ S, F w * factor (3^(r+1)) (c (k+1)) (b w (k+1))) ≤ B * cost (c (k+1)) := by
  let f := fun w => key (k+1) (b w)
  let I := S.image f
  let T := fun a => S.filter (fun w => f w = a)
  let D := (3:ℤ)^(r+1)
  let A := factor D (c (k+1))
  have pick : ∀ a ∈ I, ∃ x : ℤ, (∃ w ∈ T a, b w (k+1) = x) ∧
      ∀ w ∈ T a, A (b w (k+1)) ≤ A x := by
    intro a ha
    obtain ⟨w,hw,he⟩ := mem_image.mp ha
    have hn : (T a).Nonempty := ⟨w,mem_filter.mpr ⟨hw,he⟩⟩
    obtain ⟨v,hv,hm⟩ := exists_max_image (T a) (fun u => A (b u (k+1))) hn
    exact ⟨_,⟨v,hv,rfl⟩,hm⟩
  choose! x hx hm using pick
  have bound : (∑ a ∈ I, A (x a)) ≤ cost (c (k+1)) := by
    by_cases he : c (k+1) = 1
    · simp only [A, factor, cost, if_pos he]
      refine (fan_bound (by unfold D; positivity : 0 < D) I x ?_ ?_).2
      · intro a ha
        obtain ⟨w,hw,hxw⟩ := hx a ha
        rw [← hxw]
        exact hb w (mem_filter.mp hw).1 (k+1) hk
      · intro a ha a' ha' hne
        obtain ⟨w,hw,hxw⟩ := hx a ha
        obtain ⟨v,hv,hxv⟩ := hx a' ha'
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        obtain ⟨hv,hv'⟩ := mem_filter.mp hv
        rw [← hxw,← hxv]
        exact separate hc hk (h w hw) (h v hv) (ht w hw) (ht v hv) (hp w hw v hv)
          (fun e => hne (hw'.symm.trans (e.trans hv')))
    · have hcard : I.card ≤ 4 := by
        apply children (k := k)
        · intro a ha a' ha'
          obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
          obtain ⟨v,hv,rfl⟩ := mem_image.mp ha'
          have hd : (4:ℤ)^k ∣ 4^(k+1) := pow_dvd_pow _ (Nat.le_succ k)
          unfold f key
          rw [Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd]
          exact hp w hw v hv
        · intro a ha
          obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
          exact ⟨Int.emod_nonneg _ (by positivity : (4:ℤ)^(k+1) ≠ 0),
            Int.emod_lt_of_pos _ (by positivity)⟩
      simp only [A, factor, cost, if_neg he, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
  rw [regroup S I f (fun w hw => mem_image_of_mem f hw)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound hB)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro a ha
  have hsub : T a ⊆ S := filter_subset _ _
  have hh := hs (T a) hsub (fun w hw v hv =>
    (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (factor_nonneg D (c (k+1)) (x a)))
  rw [sum_mul]
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hm a ha w hw) (hF w (hsub hw))

private theorem tree {α : Type} {r g : ℕ} {c : ℕ → ℕ}
    (hc : ∀ i < g, c i ≤ 2) (S : Finset α) (b m : α → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) c (b w) (m w) g)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) g)
    (ht : ∀ w ∈ S, 40000 * 3^(2*g) * |b w 0| ≤ (3:ℤ)^(r+1))
    {B : ℝ} (hB : 0 ≤ B)
    (leaf : ∀ T ⊆ S, (∀ w ∈ T, ∀ v ∈ T, key g (b w) = key g (b v)) →
      (T.card : ℝ) ≤ B) (d k : ℕ) (hd : k+d = g)
    (T : Finset α) (hT : T ⊆ S)
    (hp : ∀ w ∈ T, ∀ v ∈ T, key k (b w) = key k (b v)) :
    (∑ w ∈ T, ∏ i ∈ range d, factor (3^(r+1)) (c (k+i+1)) (b w (k+i+1))) ≤
      B * ∏ i ∈ range d, cost (c (k+i+1)) := by
  induction d generalizing k T with
  | zero =>
    rw [Nat.add_zero] at hd
    subst k
    simpa only [range_zero, prod_empty, sum_const, nsmul_eq_mul, mul_one] using leaf T hT hp
  | succ d ih =>
    simp only [prod_range_succ', Nat.add_zero]
    rw [← mul_assoc]
    refine split_cost hc (show k < g by omega) T b m
      (fun w hw => h w (hT hw)) (fun w hw => hb w (hT hw)) (fun w hw => ht w (hT hw))
      hp (fun w => ∏ i ∈ range d, factor (3^(r+1)) (c (k+(i+1)+1)) (b w (k+(i+1)+1)))
      (fun w _ => Finset.prod_nonneg ?_) ?_ ?_
    · exact fun _ _ => factor_nonneg _ _ _
    · apply mul_nonneg hB
      apply Finset.prod_nonneg
      intro i _
      unfold cost
      split <;> norm_num
    · intro U hU hkey
      simpa only [Nat.succ_add,Nat.add_succ,Nat.add_zero] using
        ih (k+1) (by omega) U (hU.trans hT) hkey

private theorem sparse_card {α : Type} {l W : ℕ} (hw : 0 < W) (hl : W^2 ≤ l)
    (T : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑T)
    (hs : ∀ w ∈ T, ∀ v ∈ T, wt (u v) < wt (u w) → W ≤ wt (u w) - wt (u v)) :
    (T.card:ℝ) ≤ (4:ℝ)^l * (4 / (W:ℝ)) := by
  let Q := T.image (fun w => wt (u w))
  have hsp : Spaced W Q := by
    intro p hp q hq hlt
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact hs w hw v hv hlt
  have hmass := spaced_mass hw hl Q hsp (by
    intro p hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp
    exact wt_le (u w))
  have hsub : T.image u ⊆ Q.biUnion (CollatzUniformPrefixBound.slice (2*l)) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨wt (u w),mem_image_of_mem _ hw,(mem_slice (u w)).mpr rfl⟩
  have hc' : T.card ≤ ∑ j ∈ Q, (CollatzUniformPrefixBound.slice (2*l) j).card := by
    rw [← card_image_of_injOn hin]
    exact (card_le_card hsub).trans (by apply card_biUnion_le)
  simp only [slice_card] at hc'
  have hd : (0:ℝ) < W := by exact_mod_cast hw
  rw [← mul_div_assoc,le_div_iff₀ hd,mul_comm ((4:ℝ)^l)]
  exact_mod_cast (Nat.mul_le_mul_right W hc').trans hmass

theorem middle {α : Type} {r g l : ℕ} {star : ℤ} {c : ℕ → ℕ}
    (hc : ∀ i < g, c i ≤ 2) (hg : 2 ≤ g) (hs : ¬ (4:ℤ) ∣ star) (hl : (2^(2*g-3))^2 ≤ l)
    (S : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑S) (b m : α → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) c (b w) (m w) g)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) g)
    (h0 : ∀ w ∈ S, b w 0 = star * 3^(wt (u w)))
    (F : α → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hw : ∀ w ∈ S, F w ≤ ∏ i ∈ range g, factor (3^(r+1)) (c (i+1)) (b w (i+1))) :
    (∑ w ∈ S, F w) ≤ (4:ℝ)^l * (4 / ((2^(2*g-3):ℕ):ℝ)) *
      ((∏ i ∈ range g, cost (c (i+1))) + ((2*g+10:ℕ):ℝ)) := by
  let D := (3:ℤ)^(r+1)
  let W := (2:ℕ)^(2*g-3)
  let B := (4:ℝ)^l * (4 / (W:ℝ))
  have hW : 0 < W := by unfold W; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let P := fun w => tiny D star (2*g) (wt (u w))
  let U := S.filter P
  let V := S.filter (fun w => ¬ P w)
  have hu : U ⊆ S := filter_subset _ _
  have hv : V ⊆ S := filter_subset _ _
  have leaf : ∀ T ⊆ U, (∀ w ∈ T, ∀ v ∈ T, key g (b w) = key g (b v)) →
      (T.card : ℝ) ≤ B := by
    intro T ht he
    refine sparse_card hW hl T u (hin.mono (show (↑T : Set α) ⊆ ↑S from ht.trans hu)) ?_
    intro w hw v hv hlt
    apply spacing hg hs hlt
    rw [← h0 w (hu (ht hw)), ← h0 v (hu (ht hv))]
    exact Int.modEq_iff_dvd.mp (show b v 0 ≡ b w 0 [ZMOD (4:ℤ)^g] from he v hv w hw)
  have ht : ∀ w ∈ U, 40000 * 3^(2*g) * |b w 0| ≤ (3:ℤ)^(r+1) := by
    intro w hw
    rw [h0 w (hu hw)]
    exact (mem_filter.mp hw).2
  have h1 : (∑ w ∈ U, F w) ≤ B * ∏ i ∈ range g, cost (c (i+1)) := by
    have hh := tree hc U b m (fun w hw => h w (hu hw)) (fun w hw => hb w (hu hw)) ht hB
      leaf g 0 (Nat.zero_add g) U (Subset.refl _) (by intros; simp [key])
    simp only [Nat.zero_add] at hh
    exact le_trans (sum_le_sum (fun w hw' => hw w (hu hw'))) hh
  have h2 : (V.card:ℝ) ≤ ((2*g+10:ℕ):ℝ) * B := by
    let J := 2*g+10
    let Q := fun a w => wt (u w) % J = a
    have hcov : ∀ w ∈ V, ∃ a ∈ range J, Q a w := fun w _ =>
      ⟨_,mem_range.mpr (Nat.mod_lt (wt (u w)) (show 0 < J by unfold J; omega)),rfl⟩
    change (V.card:ℝ) ≤ (J:ℝ) * B
    rw [← card_range J]
    refine cover_card V (range J) Q hB hcov ?_
    intro a _ T ht' he _ _
    refine sparse_card hW hl T u (hin.mono (show (↑T : Set α) ⊆ ↑S from ht'.trans hv)) ?_
    intro w hw v hv' hlt
    have hc' := hb w (hv (ht' hw)) 0 (Nat.zero_le _)
    rw [h0 w (hv (ht' hw))] at hc'
    exact (close_top (g := 2*g) hc' (mem_filter.mp (ht' hv')).2 hlt
      ((he w hw).trans (he v hv').symm)).elim
  rw [← sum_filter_add_sum_filter_not S P F, mul_add]
  refine add_le_add h1 ?_
  calc
    _ ≤ ∑ _w ∈ V, (1:ℝ) := sum_le_sum (fun w hw => hf w (hv hw))
    _ = (V.card:ℝ) := by simp
    _ ≤ _ := h2.trans_eq (mul_comm _ _)

end CollatzDeltaOne.Positive.TowardOne.Fan
end
