import CollatzDeltaOne.Positive.TowardOne.Window

/-! A carry-free block fixes a predicted time. We test only g following
transitions, keeping one extra phase for the last symbol. The first
exceptional event still uses the original early-exit estimate. -/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Window
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def PhaseEvent (r g M u L : ℕ) (z : ℤ) (c : ℕ → ℕ) : Prop :=
  (∃ l : ℕ, L ≤ l ∧ l < depth z ∧
      4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, c (u+i))) ∨
    FitsPhase (3^(r+1)) (reduced z) (fun i => c (u+depth z+i)) g M
      (∑ i ∈ range (depth z), c (u+i))

private theorem phase_origin {r n g M u L : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (h : Chain (3^(r+1)) c b m n) (hc : ∀ i < n, c i ≤ 2)
    (hb : Centered (3^(r+1)) b n) (hne : b u ≠ 0)
    (hk : marked (3^(r+1)) b n ≤ M) (hu : u+L ≤ n)
    (hroom : u+depth (b u)+(g+1) ≤ n) (hzero : ∀ i < L, m (u+i) = 0) :
    L ≤ depth (b u) ∧ PhaseEvent r g M u L (b u) c := by
  obtain ⟨hs,_,_,hv⟩ := depth_spec hne (hb u (by omega))
  have hl := (hv L).mp (by simpa only [Nat.add_zero] using
    (zero_run (h.window hu) hzero).1)
  refine ⟨hl,?_⟩
  by_cases he : ∃ i : ℕ, i < depth (b u) ∧ m (u+i) ≠ 0
  · let l := Nat.find he
    have hlt : l < depth (b u) := (Nat.find_spec he).1
    have hm : m (u+l) ≠ 0 := (Nat.find_spec he).2
    have hLl : L ≤ l := le_of_not_gt (fun h' => hm (hzero l h'))
    have hz : ∀ i < l, m (u+i) = 0 := by
      intro i hi
      by_contra hm'
      exact Nat.find_min he hi ⟨by omega,hm'⟩
    have hwin : u+(l+1) ≤ n := by omega
    have hdv : (4:ℤ)^(l+1) ∣ b (u+0) := (hv (l+1)).mpr hlt
    have h' := early_exit (l := l) (c := fun i => c (u+i))
      (b := fun i => b (u+i)) (m := fun i => m (u+i))
      (by positivity : 0 < (3:ℤ)^(r+1)) (odd_three (r+1))
      (hc (u+l) (by omega)) (h.window hwin) (hb.window hwin) hz hm hdv
    exact Or.inl ⟨l,hLl,hlt,h'.2.2⟩
  · have hz : ∀ i < depth (b u), m (u+i) = 0 :=
      fun i hi => by by_contra hm; exact he ⟨i,hi,hm⟩
    have hwin : u+depth (b u) ≤ n := by omega
    have hx := run_end (h.window hwin) hz hs
    have hroom' : u+depth (b u)+g ≤ n := by omega
    refine Or.inr ⟨_,_,h.window hroom',by simpa only [Nat.add_zero] using hx,
      hb.window hroom',le_trans ?_ hk⟩
    exact marked_window hroom

theorem depth_room {b : ℤ} {r : ℕ} (hb : b ≠ 0) (hd : 2*|b| ≤ (3:ℤ)^(r+1)) :
    depth b ≤ 23*(r+1)/29 := by
  have hdv := ((depth_spec hb hd).2.2.2 (depth b)).mpr le_rfl
  have he : (4:ℤ)^depth b ≤ 3^(r+1) := by have := power_bound hb hdv; omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 29)).mpr
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 4)).mp
  rw [pow_mul,pow_mul (4:ℤ) 23]
  refine (pow_le_pow_left₀ (by positivity) he 29).trans ?_
  rw [← pow_mul (3:ℤ),Nat.mul_comm (r+1) 29,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by decide) _

private theorem select_phase {r g K M n L : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (hfit : (K+1)*L + 23*(r+1)/29 + (g+1) ≤ n)
    (h : Chain (3^(r+1)) c b m n) (hc : ∀ i < n, c i ≤ 2)
    (hb : Centered (3^(r+1)) b n) (hne : ∀ i ≤ n, b i ≠ 0)
    (hk : (nz m n).card ≤ K)
    (hm : marked (3^(r+1)) b n ≤ M)
    (hL : 1 ≤ L) :
    ∃ a ≤ K, let u := a*L;
             L ≤ depth (b u) ∧ u+depth (b u)+g ≤ n ∧
               PhaseEvent r g M u L (b u) c := by
  obtain ⟨a,ha,hz⟩ := disjoint_block hL (by omega : (K+1)*L ≤ n) hk
  let u := a*L
  have hu : u+L ≤ (K+1)*L := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) le_rfl
  have hne' := hne u (by omega)
  have hlen := depth_room hne' (hb u (by omega))
  have hroom : u+depth (b u)+(g+1) ≤ n := by omega
  have hh := phase_origin (g := g) h hc hb hne' hm (by omega : u+L ≤ n) hroom hz
  have hroom0 : u+depth (b u)+g ≤ n := by omega
  exact ⟨a,ha,hh.1,hroom0,hh.2⟩

theorem FitsPhase.congr {D z : ℤ} {c d : ℕ → ℕ} {g K p : ℕ}
    (h : FitsPhase D z c g K p) (he : ∀ i < g, c i = d i) :
    FitsPhase D z d g K p := by
  obtain ⟨b,m,hh,h0,hb,hk⟩ := h
  refine ⟨b,m,?_,h0,hb,hk⟩
  intro i hi
  rw [← he i hi]
  exact hh i hi

private theorem forced_phase {n r u L g M : ℕ} {z : ℤ} (hg : 2 ≤ g) (hw : (2^(2*g-3))^2 ≤ L)
    (hroom : u+depth z+g ≤ n) (hl : L ≤ depth z)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (S : Finset (Word (2*n))) (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, FitsPhase (3^(r+1)) (reduced z)
      (fun i => pc w (u+depth z+i)) g M
      (∑ i ∈ range (depth z), pc w (u+i))) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * fraction g M := by
  refine middle_bound (u := u) (l := depth z) (by omega) S hp
    (by unfold fraction; positivity) ?_
  intro T ht x _ hs
  let c := pc (cut (u+depth z) (n-(u+depth z)) x)
  have htest : ∀ v ∈ T.image (cut u (depth z)),
      FitsPhase (3^(r+1)) (reduced z) c g M (wt v) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [cut_wt]
    apply (he w (ht hw)).congr
    intro i hi
    unfold c
    rw [← hs w hw,cut_pair w (u+depth z) (n-(u+depth z)) i (by omega)]
  exact phase_fraction (c := c) (by positivity)
    (fun i _ => pc_le_two (cut (u+depth z) (n-(u+depth z)) x) i) hg (depth_spec hnz hz).2.1 (hw.trans hl) _ htest

private theorem phase_prefix {n r u L g M : ℕ} {z : ℤ} (hg : 2 ≤ g) (hw : (2^(2*g-3))^2 ≤ L)
    (hroom : u+depth z+g ≤ n) (hl : L ≤ depth z)
    (hnz : z ≠ 0) (hz : 2*|z| ≤ (3:ℤ)^(r+1))
    (S : Finset (Word (2*n))) (hp : ∀ w ∈ S, ∀ v ∈ S, cut 0 u w = cut 0 u v)
    (he : ∀ w ∈ S, PhaseEvent r g M u L z (pc w)) :
    (S.card : ℝ) ≤ (4:ℝ)^(n-u) * (earlyCost r L + fraction g M) := by
  let E := fun w : Word (2*n) => ∃ l : ℕ, L ≤ l ∧ l < depth z ∧
       4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, pc w (u+i))
  have hd : depth z ≤ r := by
    have := (depth_spec hnz hz).2.2.1
    omega
  have h1 := early_bound (u := u) (L := L) (by omega : u+depth z ≤ n) hd (S.filter E)
    (fun w hw v hv => hp w (mem_filter.mp hw).1 v (mem_filter.mp hv).1)
    (fun w hw => (mem_filter.mp hw).2)
  have h2 := forced_phase (M := M) hg hw hroom hl hnz hz (S.filter (fun w => ¬ E w))
    (fun w hw v hv => hp w (mem_filter.mp hw).1 v (mem_filter.mp hv).1)
    (fun w hw => Or.resolve_left (he w (mem_filter.mp hw).1) (mem_filter.mp hw).2)
  have hcards : ((S.filter E).card : ℝ) + (S.filter (fun w => ¬ E w)).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) E
  rw [mul_add,← hcards]
  exact add_le_add h1 h2

/-- Uniform estimate at a prescribed deterministic origin. We expose the
history only on fibres containing at least one member of the event. -/
private theorem origin_phase {n r u L g M : ℕ} (hg : 2 ≤ g) (hw : (2^(2*g-3))^2 ≤ L)
    (S : Finset (Word (2*n))) (b : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hu : u ≤ n)
    (he : ∀ w ∈ S, L ≤ depth (b w u) ∧ u+depth (b w u)+g ≤ n ∧
      PhaseEvent r g M u L (b w u) (pc w)) :
    (S.card : ℝ) ≤ (earlyCost r L + fraction g M) * (4:ℝ)^n := by
  have hmul : (earlyCost r L + fraction g M) * (4:ℝ)^n =
      4^u * (4^(n-u) * (earlyCost r L + fraction g M)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hu,mul_comm]
  rw [hmul]
  refine fibre_card S (cut 0 u) (by unfold earlyCost fraction; positivity) ?_
  intro T ht x hx hp
  have hxt := ht hx
  obtain ⟨hl,hrm,_⟩ := he x hxt
  refine phase_prefix hg hw hrm hl (hne x hxt u hu) (hb x hxt u hu) T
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

theorem phase_words_at {r M n g J L : ℕ}
    (hfit : (2*M+1+1)*L + 23*(r+1)/29 + (g+1) ≤ n)
    (hg' : 2 ≤ g) (hL : (2^(2*g-3))^2 ≤ L)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M)
    (hj : ∀ w ∈ S, marked (3^(r+1)) (b w) n ≤ J) :
    let K := 2*M+1
    (S.card:ℝ) ≤ ((K+1:ℕ):ℝ) * (earlyCost r L + fraction g J) * 4^n := by
  let K := 2*M+1
  let P := fun (a : ℕ) (w : Word (2*n)) =>
    L ≤ depth (b w (a*L)) ∧ a*L+depth (b w (a*L))+g ≤ n ∧
      PhaseEvent r g J (a*L) L (b w (a*L)) (pc w)
  have hcov : ∀ w ∈ S, ∃ a ∈ range (K+1), P a w := by
    intro w hw
    have hnz := sparse_of_few_large (by positivity : 0 < (3:ℤ)^(r+1))
      (fun i _ => pc_le_two w i) (h w hw)
    have hK : (nz (m w) n).card ≤ K := by
      unfold K
      have := hm w hw
      omega
    obtain ⟨a,ha,ha'⟩ := select_phase (K := K) (L := L) hfit (h w hw) (fun i _ => pc_le_two w i)
      (hb w hw) (hne w hw) hK (hj w hw) ((show 1 ≤ (2^(2*g-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hL)
    exact ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),ha'⟩
  change (S.card : ℝ) ≤ ((K+1:ℕ):ℝ) * (earlyCost r L + fraction g J) * 4^n
  rw [mul_assoc, ← card_range (K+1)]
  refine cover_card S (range (K+1)) P (by unfold earlyCost fraction; positivity) hcov ?_
  intro a _ T ht hP x hx
  have hu : a*L ≤ n := by have := (hP x hx).2.1; omega
  exact origin_phase (r := r) hg' hL T b hh (fun w hw => hb w (ht hw))
    (fun w hw => hne w (ht hw)) hu hP

theorem phase_words {r M n g J : ℕ} (hr : 1000 ≤ r) (hg : 100*(g+1) ≤ r)
    (hg' : 2 ≤ g) (hL : (2^(2*g-3))^2 ≤ r/(100*(2*M+1+1))) (hn : n = 9*r/10)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M)
    (hj : ∀ w ∈ S, marked (3^(r+1)) (b w) n ≤ J) :
    let K := 2*M+1
    let L := r/(100*(K+1))
    (S.card:ℝ) ≤ ((K+1:ℕ):ℝ) * (earlyCost r L + fraction g J) * 4^n := by
  let L := r/(100*(2*M+1+1))
  have hfit : 100*((2*M+1+1)*L) ≤ r := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have hx : (2*M+1+1)*L + 23*(r+1)/29 + (g+1) ≤ n := by omega
  exact phase_words_at (r := r) (M := M) (g := g) (L := L) hx hg' hL S b m hh h hb hne hm hj

/-- Each word belongs to at least half the fibres. Sum the incidence
indicators in both orders to use a factor of two. -/
private theorem half_cover_average {α : Type} (S : Finset α) (q : ℕ)
    (P : ℕ → α → Prop) {B : ℝ} (hq : 0 < q)
    (hc : ∀ w ∈ S, q ≤ ((range (2*q)).filter (fun a => P a w)).card)
    (hf : ∀ a ∈ range (2*q), ((S.filter (P a)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ 2 * B := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q from Nat.cast_pos.mpr hq)
  calc
    (q:ℝ) * (S.card:ℝ) = ∑ _w ∈ S, (q:ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ S, ∑ a ∈ range (2*q), if P a w then (1:ℝ) else 0 := by
      refine sum_le_sum ?_
      intro w hw
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (hc w hw)
    _ = ∑ a ∈ range (2*q), ∑ w ∈ S, if P a w then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _a ∈ range (2*q), B := by
      refine sum_le_sum ?_
      intro a ha
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hf a ha
    _ = (q:ℝ) * (2 * B) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- At most K length-L blocks meet a nonzero carry. Test twice K+1
disjoint blocks and count all their carry-free origins. -/
theorem phase_words_average {r M n g J L : ℕ}
    (hfit : 2*(2*M+1+1)*L + 23*(r+1)/29 + (g+1) ≤ n)
    (hg' : 2 ≤ g) (hL : (2^(2*g-3))^2 ≤ L)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M)
    (hj : ∀ w ∈ S, marked (3^(r+1)) (b w) n ≤ J) :
    (S.card : ℝ) ≤ 2 * (earlyCost r L + fraction g J) * 4^n := by
  let K := 2*M+1
  -- Use the same decision procedure when counting either fibre.
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Word (2*n) → Prop,
      ∀ a w, P a w ↔ ∀ i < L, m w (a*L+i) = 0 :=
    ⟨fun a w => ∀ i < L, m w (a*L+i) = 0, fun _ _ => Iff.rfl⟩
  have hpos : 1 ≤ L :=
    (show 1 ≤ (2^(2*g-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hL
  have hroom (a : ℕ) (ha : a ∈ range (2*(K+1))) :
      a*L+L + 23*(r+1)/29 + (g+1) ≤ n := by
    have hu := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (mem_range.mp ha))
    rw [Nat.succ_mul] at hu
    exact (Nat.add_le_add (Nat.add_le_add hu le_rfl) le_rfl).trans hfit
  rw [mul_assoc (2:ℝ) (earlyCost r L + fraction g J)]
  refine half_cover_average S (K+1) P (Nat.succ_pos _) ?_ ?_
  · intro w hw
    have hnz := sparse_of_few_large (by positivity : 0 < (3:ℤ)^(r+1))
      (fun i _ => pc_le_two w i) (h w hw)
    have hK : (nz (m w) n).card ≤ K := by
      unfold K
      have := hm w hw
      omega
    have hs : ((range (2*(K+1))).filter (fun a => ¬ P a w)) ⊆
        (nz (m w) n).image (fun i => i/L) := by
      intro a ha
      obtain ⟨ha,hbad⟩ := mem_filter.mp ha
      have hfit' := hroom a ha
      rw [hP] at hbad
      push Not at hbad
      obtain ⟨i,hi,hm'⟩ := hbad
      have he : (a*L+i)/L = a := by
        rw [mul_comm a L, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, add_zero]
      exact mem_image.mpr ⟨a*L+i,mem_filter.mpr ⟨mem_range.mpr (by omega),hm'⟩,he⟩
    have hbad := (card_le_card hs).trans (card_image_le.trans hK)
    have hsum := card_filter_add_card_filter_not (s := range (2*(K+1))) (fun a => P a w)
    rw [card_range] at hsum
    omega
  · intro a ha
    have hfit' := hroom a ha
    have hu : a*L ≤ n := by omega
    refine origin_phase (r := r) (u := a*L) (M := J) hg' hL (S.filter (P a)) b hh
      (fun w hw => hb w (mem_filter.mp hw).1)
      (fun w hw => hne w (mem_filter.mp hw).1) hu ?_
    intro w hw
    obtain ⟨hw,hzero⟩ := mem_filter.mp hw
    have hnz := hne w hw (a*L) hu
    have hd := depth_room (r := r) hnz (hb w hw (a*L) hu)
    have hspace : a*L+depth (b w (a*L))+(g+1) ≤ n := by omega
    obtain ⟨hl,he⟩ := phase_origin (r := r) (u := a*L) (g := g) (L := L)
      (h w hw) (fun i _ => pc_le_two w i) (hb w hw) hnz (hj w hw)
      (by omega) hspace ((hP a w).mp hzero)
    exact ⟨hl, by omega, he⟩


end CollatzDeltaOne.Positive.TowardOne.Window
end
