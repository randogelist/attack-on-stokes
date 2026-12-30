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
    (hk : (marked (3^(r+1)) b n).card ≤ M) (hu : u+L ≤ n)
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
    apply card_le_card_of_injOn (fun i => u+depth (b u)+i)
    · intro i hi
      obtain ⟨hi,hm⟩ := mem_filter.mp hi
      have hi' : i < g+1 := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (show u+depth (b u)+i < n by omega),hm⟩
    · intro i _ j _ he
      exact Nat.add_left_cancel he

private theorem select_phase {r g K M : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (hr : 1000 ≤ r) (hg : 100*(g+1) ≤ r)
    (h : Chain (3^(r+1)) c b m (9*r/10)) (hc : ∀ i < 9*r/10, c i ≤ 2)
    (hb : Centered (3^(r+1)) b (9*r/10)) (hne : ∀ i ≤ 9*r/10, b i ≠ 0)
    (hk : (nz m (9*r/10)).card ≤ K)
    (hm : (marked (3^(r+1)) b (9*r/10)).card ≤ M)
    (hL : 1 ≤ r / (100*(K+1))) :
    let L := r / (100*(K+1))
    ∃ a ≤ K, let u := a*L;
             L ≤ depth (b u) ∧ u+depth (b u)+g ≤ 9*r/10 ∧
               PhaseEvent r g M u L (b u) c := by
  let L := r / (100*(K+1))
  have hfit : 100*((K+1)*L) ≤ r := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  obtain ⟨a,ha,hz⟩ := disjoint_block hL (by omega : (K+1)*L ≤ 9*r/10) hk
  let u := a*L
  have hu : u+L ≤ (K+1)*L := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) le_rfl
  have hne' := hne u (by omega)
  have hlen := (depth_spec hne' (hb u (by omega))).2.2.1
  have hroom : u+depth (b u)+(g+1) ≤ 9*r/10 := by omega
  have hh := phase_origin (g := g) h hc hb hne' hm (by omega : u+L ≤ 9*r/10) hroom hz
  have hroom0 : u+depth (b u)+g ≤ 9*r/10 := by omega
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

theorem phase_words {r M n g J : ℕ} (hr : 1000 ≤ r) (hg : 100*(g+1) ≤ r)
    (hg' : 2 ≤ g) (hL : (2^(2*g-3))^2 ≤ r/(100*(2*M+1+1))) (hn : n = 9*r/10)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (hh : ∀ w v u, (∀ i < u, pc w i = pc v i) → b w u = b v u)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M)
    (hj : ∀ w ∈ S, (marked (3^(r+1)) (b w) n).card ≤ J) :
    let K := 2*M+1
    let L := r/(100*(K+1))
    (S.card:ℝ) ≤ ((K+1:ℕ):ℝ) * (earlyCost r L + fraction g J) * 4^n := by
  subst n
  let K := 2*M+1
  let L := r/(100*(K+1))
  let P := fun (a : ℕ) (w : Word (2*(9*r/10))) =>
    L ≤ depth (b w (a*L)) ∧ a*L+depth (b w (a*L))+g ≤ 9*r/10 ∧
      PhaseEvent r g J (a*L) L (b w (a*L)) (pc w)
  have hcov : ∀ w ∈ S, ∃ a ∈ range (K+1), P a w := by
    intro w hw
    have hnz := sparse_of_few_large (by positivity : 0 < (3:ℤ)^(r+1))
      (fun i _ => pc_le_two w i) (h w hw)
    have hK : (nz (m w) (9*r/10)).card ≤ K := by
      unfold K
      have := hm w hw
      omega
    obtain ⟨a,ha,ha'⟩ := select_phase hr hg (h w hw) (fun i _ => pc_le_two w i)
      (hb w hw) (hne w hw) hK (hj w hw) ((show 1 ≤ (2^(2*g-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hL)
    exact ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),ha'⟩
  change (S.card : ℝ) ≤ ((K+1:ℕ):ℝ) * (earlyCost r L + fraction g J) * 4^(9*r/10)
  rw [mul_assoc, ← card_range (K+1)]
  refine cover_card S (range (K+1)) P (by unfold earlyCost fraction; positivity) hcov ?_
  intro a _ T ht hP x hx
  have hu : a*L ≤ 9*r/10 := by have := (hP x hx).2.1; omega
  exact origin_phase (r := r) hg' hL T b hh (fun w hw => hb w (ht hw))
    (fun w hw => hne w (ht hw)) hu hP


end CollatzDeltaOne.Positive.TowardOne.Window
end
