import CollatzDeltaOne.Positive.TowardOne.Tree
import CollatzDeltaOne.Positive.TowardOne.Origins

/-!
For a fixed prefix, the predicted exit determines the middle and suffix
lengths. Summing the middle estimate over all suffixes averages the product
of their costs. Prefixes containing an early exit use the count estimate.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def fanCost (g : ℕ) : ℝ := (4 / ((2^(2*g-3):ℕ):ℝ)) * (4*(663/200)^(g-2) + ((2*g+10:ℕ):ℝ))

private theorem words_card (d : ℕ) :
    ((univ : Finset (Word (2*d))).card : ℝ) = 4^d := by
  simp [Word,Fintype.card_fun,pow_mul] <;> norm_num

private theorem regroup_words {α : Type} {d : ℕ} (S : Finset α)
    (f : α → Word (2*d)) (F : α → ℝ) :
    (∑ w ∈ S, F w) = ∑ a : Word (2*d), ∑ w ∈ S.filter (fun w => f w = a), F w := by
  refine (regroup S univ f (fun _ _ => mem_univ _) F).trans ?_
  refine sum_congr rfl ?_
  intro a _
  refine sum_congr ?_ (fun _ _ => rfl)
  ext w <;> simp only [mem_filter]

/-- A charge for one suffix, with its exact mean over uniform pairs. -/
structure Charge (g : ℕ) where
  value : (ℕ → ℕ) → ℝ
  mean : ℝ
  nonneg : 0 ≤ mean
  average : ∀ {d : ℕ}, g+1 ≤ d → 2 ≤ g →
    (∑ w : Word (2*d), value (pc w)) = (4:ℝ)^d * mean

def plainCharge (g : ℕ) : Charge g where
  value c := ∏ i ∈ range (g-2), cost (c (2+i+1))
  mean := (663/200)^(g-2)
  nonneg := by positivity
  average := by intro d h hg; exact later_sum h hg

/-- Sufficient middle-word estimate, uniform in the suffix and the coefficient. -/
def Estimate {g : ℕ} (P : Charge g) (L : ℕ) (A B : ℝ) : Prop :=
  ∀ {α : Type} {r l : ℕ} {star : ℤ} {c : ℕ → ℕ}
    (hc : ∀ i < g, c i ≤ 2) (hs : ¬ (4:ℤ) ∣ star) (hl : L ≤ l)
    (S : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑S) (b m : α → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) c (b w) (m w) g)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) g)
    (h0 : ∀ w ∈ S, b w 0 = star * 3^(wt (u w)))
    (F : α → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hw : ∀ w ∈ S, F w ≤ ∏ i ∈ range g, factor (3^(r+1)) (c (i+1)) (b w (i+1))),
    (∑ w ∈ S, F w) ≤ (4:ℝ)^l * A *
      ((B * P.value c) + ((2*g+10:ℕ):ℝ))

def meanCost {g : ℕ} (P : Charge g) (A B : ℝ) : ℝ := A * (B * P.mean + ((2*g+10:ℕ):ℝ))

def MiddleEstimate (g L : ℕ) (A B : ℝ) : Prop :=
  ∀ {α : Type} {r l : ℕ} {star : ℤ} {c : ℕ → ℕ}
    (hc : ∀ i < g, c i ≤ 2) (hs : ¬ (4:ℤ) ∣ star) (hl : L ≤ l)
    (S : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑S) (b m : α → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) c (b w) (m w) g)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) g)
    (h0 : ∀ w ∈ S, b w 0 = star * 3^(wt (u w)))
    (F : α → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hw : ∀ w ∈ S, F w ≤ ∏ i ∈ range g, factor (3^(r+1)) (c (i+1)) (b w (i+1))),
    (∑ w ∈ S, F w) ≤ (4:ℝ)^l * A *
      ((B * ∏ i ∈ range (g-2), cost (c (2+i+1))) + ((2*g+10:ℕ):ℝ))

def averageCost (g : ℕ) (A B : ℝ) : ℝ := A * (B * (663/200)^(g-2) + ((2*g+10:ℕ):ℝ))

private theorem suffix_bound {n r u l g : ℕ} {star : ℤ}
    {L : ℕ} {A B : ℝ} (hg : 2 ≤ g) {P : Charge g} (est : Estimate P L A B) (hl : L ≤ l)
    (hs : ¬ (4:ℤ) ∣ star) (hroom : u+l+(g+1) ≤ n)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hpre : ∀ w ∈ S, ∀ x ∈ S, Carry.cut 0 u w = Carry.cut 0 u x)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (h0 : ∀ w ∈ S, b w (u+l) = star * 3^(wt (Carry.cut u l w)))
    (F : Word (2*n) → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hp : ∀ w ∈ S, F w ≤ ∏ k ∈ range g,
      factor ((3:ℤ)^(r+1)) (pc w (u+l+(k+1))) (b w (u+l+(k+1)))) :
    (∑ w ∈ S, F w) ≤ (4:ℝ)^(n-u) * meanCost P A B := by
  let v := u+l
  let d := n-v
  have hd : g+1 ≤ d := by unfold d v; omega
  have hv : v+g ≤ n := by unfold v; omega
  have hlen : d+l = n-u := by unfold d v; omega
  rw [regroup_words S (Carry.cut v d) F]
  calc
    _ ≤ ∑ y : Word (2*d), (4:ℝ)^l * A *
        ((B * P.value (pc y)) + ((2*g+10:ℕ):ℝ)) := by
      refine sum_le_sum ?_
      intro y _
      let T := S.filter fun w => Carry.cut v d w = y
      have hT : T ⊆ S := filter_subset _ _
      have hy (w : Word (2*n)) (hw : w ∈ T) : Carry.cut v d w = y := (mem_filter.mp hw).2
      have hin : Set.InjOn (Carry.cut u l) (↑T : Set (Word (2*n))) := by
        intro w hw x hx he
        exact cut_inj (hpre w (hT hw) x (hT hx)) he ((hy w hw).trans (hy x hx).symm)
      have hc (w : Word (2*n)) (hw : w ∈ T) (i : ℕ) (hi : i < d) :
          pc y i = pc w (v+i) := by
        rw [← hy w hw, cut_pair w v d i hi]
      refine est (r := r) (c := pc y) (fun i _ => pc_le_two y i) hs hl
        T (Carry.cut u l) hin (fun w i => b w (v+i)) (fun w i => m w (v+i)) ?_ ?_
        (fun w hw => h0 w (hT hw)) F (fun w hw => hf w (hT hw)) ?_
      · intro w hw i hi
        rw [hc w hw i (by omega)]
        exact (h w (hT hw)).window hv i hi
      · intro w hw
        exact (hb w (hT hw)).window hv
      · intro w hw
        refine (hp w (hT hw)).trans_eq (prod_congr rfl ?_)
        intro i hi
        have hi' := mem_range.mp hi
        rw [hc w hw (i+1) (by omega)]
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, P.average hd hg, sum_const, nsmul_eq_mul, words_card,
        ← hlen, pow_add (4:ℝ) d l, meanCost]
      ring

private theorem prefix_bound {n r u L g : ℕ} {z : ℤ}
    {A B : ℝ} (hg : 2 ≤ g) {P : Charge g} (est : Estimate P L A B)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (hl : L ≤ depth z) (hroom : u+depth z+(g+1) ≤ n)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hpre : ∀ w ∈ S, ∀ x ∈ S, Carry.cut 0 u w = Carry.cut 0 u x)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (he : ∀ w ∈ S, Branch r g n u L z w b)
    (F : Word (2*n) → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hp : ∀ w ∈ S, ∀ v : ℕ, v+(g+1) ≤ n → F w ≤ ∏ k ∈ range g,
      factor ((3:ℤ)^(r+1)) (pc w (v+(k+1))) (b w (v+(k+1)))) :
    (∑ w ∈ S, F w) ≤ (4:ℝ)^(n-u) * (earlyCost r L + meanCost P A B) := by
  let E := fun w : Word (2*n) => ∃ l : ℕ, L ≤ l ∧ l < depth z ∧
       4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, pc w (u+i))
  have hd : depth z ≤ r := by
    have := (depth_spec hnz hz).2.2.1
    omega
  have hcard := early_bound (u := u) (L := L) (by omega : u+depth z ≤ n) hd (S.filter E)
    (fun w hw x hx => hpre w (mem_filter.mp hw).1 x (mem_filter.mp hx).1)
    (fun w hw => (mem_filter.mp hw).2)
  have hearly : (∑ w ∈ S.filter E, F w) ≤ (4:ℝ)^(n-u) * earlyCost r L := by
    calc
      _ ≤ ∑ _w ∈ S.filter E, (1:ℝ) := sum_le_sum fun w hw => hf w (mem_filter.mp hw).1
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_one]; exact hcard
  rw [← sum_filter_add_sum_filter_not S E F, mul_add]
  refine add_le_add hearly ?_
  exact suffix_bound (r := r) hg est hl (depth_spec hnz hz).2.1 hroom
    (S.filter fun w => ¬ E w) b m
    (fun w hw x hx => hpre w (mem_filter.mp hw).1 x (mem_filter.mp hx).1)
    (fun w hw => h w (mem_filter.mp hw).1)
    (fun w hw => hb w (mem_filter.mp hw).1)
    (fun w hw => Or.resolve_left (he w (mem_filter.mp hw).1).2.2 (mem_filter.mp hw).2)
    F (fun w hw => hf w (mem_filter.mp hw).1)
    (fun w hw => hp w (mem_filter.mp hw).1 _ hroom)

theorem charged_origin {n r u L g : ℕ} {A B : ℝ} (hg : 2 ≤ g)
    {P : Charge g} (est : Estimate P L A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hu : u ≤ n) (he : ∀ w ∈ S, Branch r g n u L (b w u) w b)
    (F : Word (2*n) → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hp : ∀ w ∈ S, ∀ v : ℕ, v+(g+1) ≤ n → F w ≤ ∏ k ∈ range g,
      factor ((3:ℤ)^(r+1)) (pc w (v+(k+1))) (b w (v+(k+1)))) :
    (∑ w ∈ S, F w) ≤ (earlyCost r L + meanCost P A B) * 4^n := by
  rw [regroup_words S (Carry.cut 0 u) F]
  calc
    _ ≤ ∑ _y : Word (2*u), (4:ℝ)^(n-u) * (earlyCost r L + meanCost P A B) := by
      refine sum_le_sum ?_
      intro y _
      let T := S.filter fun w => Carry.cut 0 u w = y
      have hT : T ⊆ S := filter_subset _ _
      have hpre (w : Word (2*n)) (hw : w ∈ T) (x : Word (2*n)) (hx : x ∈ T) :
          Carry.cut 0 u w = Carry.cut 0 u x :=
        (mem_filter.mp hw).2.trans (mem_filter.mp hx).2.symm
      by_cases ht : T.Nonempty
      · obtain ⟨x,hx⟩ := ht
        obtain ⟨hl,hrm,_⟩ := he x (hT hx)
        refine prefix_bound (z := b x u) hg est (hne x (hT hx) u hu) (hb x (hT hx) u hu)
          hl hrm T b m hpre (fun w hw => h w (hT hw)) (fun w hw => hb w (hT hw)) ?_
          F (fun w hw => hf w (hT hw)) (fun w hw => hp w (hT hw))
        intro w hw
        have hhist : b w u = b x u := by
          apply hh
          intro i hi
          have h1 := cut_pair w 0 u i hi
          rw [hpre w hw x hx, cut_pair x 0 u i hi, Nat.zero_add] at h1
          exact h1.symm
        rw [← hhist]
        exact he w (hT hw)
      · change (∑ w ∈ T, F w) ≤ _
        rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
        have := P.nonneg
        unfold earlyCost meanCost
        positivity
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, words_card, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hu, mul_comm]

theorem origin_from {n r u L g : ℕ} {A B : ℝ} (hg : 2 ≤ g)
    (est : MiddleEstimate g L A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hu : u ≤ n) (he : ∀ w ∈ S, Branch r g n u L (b w u) w b)
    (F : Word (2*n) → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hp : ∀ w ∈ S, ∀ v : ℕ, v+(g+1) ≤ n → F w ≤ ∏ k ∈ range g,
      factor ((3:ℤ)^(r+1)) (pc w (v+(k+1))) (b w (v+(k+1)))) :
    (∑ w ∈ S, F w) ≤ (earlyCost r L + averageCost g A B) * 4^n := by
  exact charged_origin (P := plainCharge g) hg est hA hB S b m hh h hb hne hu he F hf hp

theorem origin {n r u L g : ℕ} (hg : 2 ≤ g) (hw : (2^(2*g-3))^2 ≤ L)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hu : u ≤ n) (he : ∀ w ∈ S, Branch r g n u L (b w u) w b)
    (F : Word (2*n) → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hp : ∀ w ∈ S, ∀ v : ℕ, v+(g+1) ≤ n → F w ≤ ∏ k ∈ range g,
      factor ((3:ℤ)^(r+1)) (pc w (v+(k+1))) (b w (v+(k+1)))) :
    (∑ w ∈ S, F w) ≤ (earlyCost r L + fanCost g) * 4^n := by
  refine origin_from (A := 4 / ((2^(2*g-3):ℕ):ℝ)) (B := 4) hg ?_ (by positivity)
    (by norm_num) S b m hh h hb hne hu he F hf hp
  intro α r l star c hc hs hl T u hin x y ht ht' h0 G hG hprod
  exact middle hc hg hs (hw.trans hl) T u hin x y ht ht' h0 G hG hprod

end CollatzDeltaOne.Positive.TowardOne.Fan
end
