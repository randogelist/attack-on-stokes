import CollatzDeltaOne.Positive.EnergySparse

/-! The disjoint block argument with the weighted budget and a shorter
analysis window. Based on CarrySelect in the pinned project. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem tight_depth {b : ℤ} {r l : ℕ} (hb : b ≠ 0)
    (hd : 2*|b| ≤ (3:ℤ)^(r+1)) (h : (4:ℤ)^l ∣ b) :
    200*l < 159*(r+1) := by
  have he : (4:ℤ)^l ≤ 3^(r+1) := by have := power_bound hb h; omega
  by_contra hx
  have hh : ((4:ℤ)^159)^(r+1) ≤ ((3:ℤ)^200)^(r+1) := by
    calc
      _ = (4:ℤ)^(159*(r+1)) := (pow_mul _ _ _).symm
      _ ≤ (4:ℤ)^(200*l) := pow_le_pow_right₀ (by decide) (by omega)
      _ = ((4:ℤ)^l)^200 := by rw [mul_comm 200 l,pow_mul]
      _ ≤ ((3:ℤ)^(r+1))^200 := pow_le_pow_left₀ (by positivity) he 200
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm (r+1) 200]
  have hlt : ((3:ℤ)^200)^(r+1) < ((4:ℤ)^159)^(r+1) :=
    by exact_mod_cast (Nat.pow_lt_pow_left (by decide : (3:ℕ)^200 < 4^159) (by omega : r+1 ≠ 0))
  exact (not_lt_of_ge hh) hlt

/-- The two events only involve the counts on the indicated windows.
The history up to u fixes z = b u, including the depth used for the second
test. The early test has no dependence on the subsequent pair counts. -/
def Options (r g K u L : ℕ) (z : ℤ) (c : ℕ → ℕ) : Prop :=
  (∃ l : ℕ, L ≤ l ∧ l < depth z ∧
      4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, c (u+i))) ∨
    Budget (3^(r+1)) (reduced z) (fun i => c (u+depth z+i)) g K
      (∑ i ∈ range (depth z), c (u+i))

theorem budget_origin {r n g K u L : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (h : Chain (3^(r+1)) c b m n) (hc : ∀ i < n, c i ≤ 2)
    (hb : Centered (3^(r+1)) b n) (hne : b u ≠ 0)
    (hk : fuel m n ≤ K) (hu : u+L ≤ n)
    (hroom : u+depth (b u)+g ≤ n) (hzero : ∀ i < L, m (u+i) = 0) :
    L ≤ depth (b u) ∧ Options r g K u L (b u) c := by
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
      hb.window hroom,(fuel_window (m := m) hroom).trans hk⟩

theorem coverage {r g K : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (hr : 10000 ≤ r) (hg : 1000*g ≤ r)
    (h : Chain (3^(r+1)) c b m (319*r/400)) (hc : ∀ i < 319*r/400, c i ≤ 2)
    (hb : Centered (3^(r+1)) b (319*r/400)) (hne : ∀ i ≤ 319*r/400, b i ≠ 0)
    (hk : fuel m (319*r/400) ≤ K)
    (hL : 1 ≤ r / (1000*(K+1))) :
    let L := r / (1000*(K+1))
    ∃ a ≤ K, let u := a*L;
             L ≤ depth (b u) ∧ u+depth (b u)+g ≤ 319*r/400 ∧
               Options r g K u L (b u) c := by
  let L := r / (1000*(K+1))
  have hfit : 1000*((K+1)*L) ≤ r := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  obtain ⟨a,ha,hz⟩ := disjoint_block hL (by omega : (K+1)*L ≤ 319*r/400) ((nz_le m _).trans hk)
  let u := a*L
  have hu : u+L ≤ (K+1)*L := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) le_rfl
  have hne' := hne u (by omega)
  have hh0 := hb u (by omega)
  have hlen := tight_depth hne' hh0 (((depth_spec hne' hh0).2.2.2 (depth (b u))).mpr (le_refl _))
  have hroom : u+depth (b u)+g ≤ 319*r/400 := by omega
  have hh := budget_origin h hc hb hne' hk (by omega : u+L ≤ 319*r/400) hroom hz
  exact ⟨a,ha,hh.1,hroom,hh.2⟩

/-- Only the next g pair counts need to agree. -/
theorem Budget.congr {D z : ℤ} {c d : ℕ → ℕ} {g K p : ℕ}
    (h : Budget D z c g K p) (he : ∀ i < g, c i = d i) :
    Budget D z d g K p := by
  obtain ⟨b,m,hh,h0,hb,hk⟩ := h
  refine ⟨b,m,?_,h0,hb,hk⟩
  intro i hi
  rw [← he i hi]
  exact hh i hi

theorem budget_fraction {z : ℤ} {r K L : ℕ} {c : ℕ → ℕ}
    (hr : 17 ≤ r) (hne : z ≠ 0) (hb : 2*|z| ≤ (3:ℤ)^(r+1))
    (hL : L ≤ depth z) (hc : ∀ i < span r, c i ≤ 2)
    (S : Finset (Word (2*depth z)))
    (hs : ∀ w ∈ S, Budget (3^(r+1)) (reduced z) c (span r) K (wt w)) :
    (S.card : ℝ) / 4^depth z ≤
      ((16:ℝ)^K*(8/7:ℝ)^(span r)) / Real.sqrt ((L:ℝ)+1) + 1/2^60 := by
  obtain ⟨_,hz,hlen,_⟩ := depth_spec hne hb
  have h := weighted_paths (r := r) rfl hz (by positivity : 0 < (3:ℤ)^(r+1)) hc
    (by omega : depth z ≤ r) S hs
  have hm : Real.sqrt ((L:ℝ)+1) ≤ Real.sqrt ((depth z:ℝ)+1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hL 1)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4^depth z)).mpr
  rw [add_mul]
  refine h.trans (add_le_add ?_ le_rfl)
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm


end CollatzDeltaOne.Positive.Sharp.Energy
end
