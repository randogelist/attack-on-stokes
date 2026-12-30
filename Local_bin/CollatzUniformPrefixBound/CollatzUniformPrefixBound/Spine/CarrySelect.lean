import CollatzUniformPrefixBound.Spine.CarryAtom

/-! Deterministic disjoint subblocks suffice. The selected origin is handled
by a union over all candidates. At any fixed origin both the predicted
length and the reduced coefficient are functions of the starting value alone. -/

namespace CollatzUniformPrefixBound.Carry
open Finset
open scoped Classical
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Among K+1 disjoint blocks of length L one has no nonzero carries. -/
theorem disjoint_block {m : ℕ → ℤ} {n K L : ℕ} (hL : 1 ≤ L)
    (hfit : (K+1)*L ≤ n) (hk : (nz m n).card ≤ K) :
    ∃ a ≤ K, ∀ i < L, m (a*L+i) = 0 := by
  by_contra h
  push Not at h
  have hs : range (K+1) ⊆ (nz m n).image (fun i => i/L) := by
    intro a ha
    have ha' := mem_range.mp ha
    obtain ⟨i,hi,hm⟩ := h a (by omega)
    have h1 := (Nat.mul_le_mul_right L (show a+1 ≤ K+1 by omega)).trans hfit
    rw [Nat.succ_mul] at h1
    have he : (a*L+i)/L = a := by
      rw [mul_comm a L, Nat.mul_add_div hL, Nat.div_eq_of_lt hi, add_zero]
    exact mem_image.mpr ⟨a*L+i,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,he⟩
  have hh := (card_le_card hs).trans (card_image_le.trans hk)
  rw [card_range] at hh
  omega

theorem nz_window {m : ℕ → ℤ} {n u g : ℕ} (h : u+g ≤ n) :
    (nz (fun i => m (u+i)) g).card ≤ (nz m n).card := by
  apply card_le_card_of_injOn (fun i => u+i)
  · intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    have hi' : i < g := mem_range.mp hi
    have hindex : u + i < n := by omega
    exact mem_filter.mpr ⟨mem_range.mpr hindex,hm⟩
  · intro i _ j _ he
    exact Nat.add_left_cancel he

/-- Number of factors 4 removed from a nonzero centered representative.
The fallback branch at b=0 is unused. -/
def depth (b : ℤ) : ℕ :=
  if h : ∃ j : ℕ, ¬ (4:ℤ)^(j+1) ∣ b then Nat.find h else 0

def reduced (b : ℤ) : ℤ := b / 4^depth b

theorem power_bound {b : ℤ} {l : ℕ} (hb : b ≠ 0) (h : (4:ℤ)^l ∣ b) :
    (4:ℤ)^l ≤ |b| := by
  obtain ⟨w,hw⟩ := h
  have hw' : w ≠ 0 := by intro h0; rw [h0,mul_zero] at hw; exact hb hw
  have h1 : (1:ℤ) ≤ |w| := by have := abs_pos.mpr hw'; omega
  rw [hw,abs_mul,abs_of_pos (by positivity : 0 < (4:ℤ)^l)]
  simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℤ) ≤ 4^l)

/-- The comparison 3^5 < 4^4 gives a uniform room estimate for g more pairs. -/
theorem depth_budget {b : ℤ} {r l : ℕ} (hb : b ≠ 0)
    (hd : 2*|b| ≤ (3:ℤ)^(r+1)) (h : (4:ℤ)^l ∣ b) :
    5*l < 4*(r+1) := by
  have he : (4:ℤ)^l ≤ 3^(r+1) := by have := power_bound hb h; omega
  by_contra hx
  have hh : ((4:ℤ)^4)^(r+1) ≤ ((3:ℤ)^5)^(r+1) := by
    calc
      _ = (4:ℤ)^(4*(r+1)) := (pow_mul _ _ _).symm
      _ ≤ (4:ℤ)^(5*l) := pow_le_pow_right₀ (by decide) (by omega)
      _ = ((4:ℤ)^l)^5 := by rw [mul_comm 5 l,pow_mul]
      _ ≤ ((3:ℤ)^(r+1))^5 := pow_le_pow_left₀ (by positivity) he 5
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm (r+1) 5]
  have hlt : ((3:ℤ)^5)^(r+1) < ((4:ℤ)^4)^(r+1) :=
    by exact_mod_cast (Nat.pow_lt_pow_left (by decide : (3:ℕ)^5 < 4^4) (by omega : r+1 ≠ 0))
  exact (not_lt_of_ge hh) hlt

theorem depth_spec {b : ℤ} {r : ℕ} (hb : b ≠ 0)
    (hd : 2*|b| ≤ (3:ℤ)^(r+1)) :
    b = 4^depth b * reduced b ∧ ¬ (4:ℤ) ∣ reduced b ∧
    5*depth b < 4*(r+1) ∧
    ∀ l : ℕ, (4:ℤ)^l ∣ b ↔ l ≤ depth b := by
  have e : ∃ j : ℕ, ¬ (4:ℤ)^(j+1) ∣ b := by
    refine ⟨r,fun h => ?_⟩
    have := depth_budget hb hd h
    omega
  have hd0 : depth b = Nat.find e := by rw [depth,dif_pos e]
  have hn : ¬ (4:ℤ)^(depth b+1) ∣ b := by rw [hd0]; exact Nat.find_spec e
  have hdv : (4:ℤ)^depth b ∣ b := by
    cases hj : depth b with
    | zero => simp
    | succ j =>
      by_contra hc
      have := Nat.find_min' e hc
      omega
  have hrep : b = 4^depth b * reduced b := by
    rw [reduced,mul_comm,Int.ediv_mul_cancel hdv]
  refine ⟨hrep,?_,depth_budget hb hd hdv,?_⟩
  · intro h4
    apply hn
    obtain ⟨v,hv⟩ := h4
    exact ⟨v, by rw [pow_succ,mul_assoc,← hv]; exact hrep⟩
  · intro l
    constructor
    · intro hl
      by_contra hc
      exact hn (dvd_trans (pow_dvd_pow _ (show depth b+1 ≤ l by omega)) hl)
    · exact fun hl => dvd_trans (pow_dvd_pow _ hl) hdv

/-- The two events only involve the counts on the indicated windows.
The history up to u fixes z = b u, including the depth used for the second
test. The early test has no dependence on the subsequent pair counts. -/
def Alternative (r g K u L : ℕ) (z : ℤ) (c : ℕ → ℕ) : Prop :=
  (∃ l : ℕ, L ≤ l ∧ l < depth z ∧
      4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, c (u+i))) ∨
    Admits (3^(r+1)) (reduced z) (fun i => c (u+depth z+i)) g K
      (∑ i ∈ range (depth z), c (u+i))

theorem fixed_origin {r n g K u L : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (h : Chain (3^(r+1)) c b m n) (hc : ∀ i < n, c i ≤ 2)
    (hb : Centered (3^(r+1)) b n) (hne : b u ≠ 0)
    (hk : (nz m n).card ≤ K) (hu : u+L ≤ n)
    (hroom : u+depth (b u)+g ≤ n) (hzero : ∀ i < L, m (u+i) = 0) :
    L ≤ depth (b u) ∧ Alternative r g K u L (b u) c := by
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
    exact Or.inr ⟨_,_,h.window hroom,by simpa only [Nat.add_zero] using hx,
      hb.window hroom,(nz_window (m := m) hroom).trans hk⟩

/-- Deterministic covering of sparse histories. Take g=Nat.log 2 r+1
for the count bound. This covering only needs the upper bound on g. -/
theorem cover {r g K : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (hr : 1000 ≤ r) (hg : 100*g ≤ r)
    (h : Chain (3^(r+1)) c b m (9*r/10)) (hc : ∀ i < 9*r/10, c i ≤ 2)
    (hb : Centered (3^(r+1)) b (9*r/10)) (hne : ∀ i ≤ 9*r/10, b i ≠ 0)
    (hk : (nz m (9*r/10)).card ≤ K)
    (hL : 1 ≤ r / (100*(K+1))) :
    let L := r / (100*(K+1))
    ∃ a ≤ K, let u := a*L;
             L ≤ depth (b u) ∧ u+depth (b u)+g ≤ 9*r/10 ∧
               Alternative r g K u L (b u) c := by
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
  have hroom : u+depth (b u)+g ≤ 9*r/10 := by omega
  have hh := fixed_origin h hc hb hne' hk (by omega : u+L ≤ 9*r/10) hroom hz
  exact ⟨a,ha,hh.1,hroom,hh.2⟩

/-- Only the next g pair counts need to agree. -/
theorem Admits.congr {D z : ℤ} {c d : ℕ → ℕ} {g K p : ℕ}
    (h : Admits D z c g K p) (he : ∀ i < g, c i = d i) :
    Admits D z d g K p := by
  obtain ⟨b,m,hh,h0,hb,hk⟩ := h
  refine ⟨b,m,?_,h0,hb,hk⟩
  intro i hi
  rw [← he i hi]
  exact hh i hi

/-- Covering specialized to the logarithmic window and at most M large
phases. It reuses the same K+1 deterministic candidate origins for every
path, so no stopping-time property is needed. -/
theorem cover_log {r M : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (hr : 1000 ≤ r) (hg : 100*(Nat.log 2 r+1) ≤ r)
    (h : Chain (3^(r+1)) c b m (9*r/10)) (hc : ∀ i < 9*r/10, c i ≤ 2)
    (hb : Centered (3^(r+1)) b (9*r/10)) (hne : ∀ i ≤ 9*r/10, b i ≠ 0)
    (hm : (large (3^(r+1)) b (9*r/10)).card ≤ M)
    (hL : 1 ≤ r / (100*(2*M+1+1))) :
    let K := 2*M+1
    let L := r / (100*(K+1))
    let g := Nat.log 2 r+1
    ∃ a ≤ K, let u := a*L;
             L ≤ depth (b u) ∧ u+depth (b u)+g ≤ 9*r/10 ∧
               Alternative r g K u L (b u) c := by
  have hn := sparse_of_few_large (by positivity : 0 < (3:ℤ)^(r+1)) hc h
  exact cover hr hg h hc hb hne (by omega : (nz m (9*r/10)).card ≤ 2*M+1) hL

/-- On the forced branch the fraction of intervening words is bounded
uniformly in the later counts and the initial representative. -/
theorem forced_fraction {z : ℤ} {r K L : ℕ} {c : ℕ → ℕ}
    (hr : 17 ≤ r) (hne : z ≠ 0) (hb : 2*|z| ≤ (3:ℤ)^(r+1))
    (hL : L ≤ depth z) (hc : ∀ i < Nat.log 2 r+1, c i ≤ 2)
    (S : Finset (Word (2*depth z)))
    (hs : ∀ w ∈ S, Admits (3^(r+1)) (reduced z) c (Nat.log 2 r+1) K (wt w)) :
    (S.card : ℝ) / 4^depth z ≤
      (13*((Nat.log 2 r+1 : ℕ) : ℝ)+1)^K / Real.sqrt ((L:ℝ)+1) := by
  obtain ⟨_,hz,hlen,_⟩ := depth_spec hne hb
  have hg := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have h := sparse_paths hr hg hz (by positivity : 0 < (3:ℤ)^(r+1)) hc
    (by omega : depth z ≤ r) S hs
  have hm : Real.sqrt ((L:ℝ)+1) ≤ Real.sqrt ((depth z:ℝ)+1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hL 1)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4^depth z)).mpr
  refine h.trans ?_
  push_cast
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm

end
end CollatzUniformPrefixBound.Carry
