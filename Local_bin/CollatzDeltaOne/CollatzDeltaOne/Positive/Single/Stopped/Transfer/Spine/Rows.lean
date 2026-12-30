import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Digits

/-!
Each block occupies a disjoint interval of exponents. The top part
of that interval is reserved for a freely chosen power of two. It is
enough to vary the remaining positions independently in each block.
-/
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

def bottom (N J H i : ℕ) := (N-1-i)*(J*H)
def reserved (N J H i : ℕ) := bottom N J H i + (J-1)*H

def contribution (J i : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range (J-1), 3^(i*J+(k+1)) * 2^(g k)

/-- One row uses positions 1 through J−1. Its changes preserve every
lower digit and cover the indicated b digits. There is no dependence
on the choice of a residue to be reached or on any other row. -/
def Row (N J b H i : ℕ) (g : ℕ → ℕ → ℕ) : Prop :=
  (∀ u k : ℕ, k < J-1 → bottom N J H i ≤ g u k ∧ g u k < reserved N J H i) ∧
  (∀ u k l : ℕ, k < l → l < J-1 → g u l < g u k) ∧
  ∀ z : ℕ, ∃ u : ℕ,
    contribution J i (g u) ≡ contribution J i (g 0) + 3^(N*J+i*b)*z
      [MOD 3^(N*J+(i+1)*b)]

def IndependentRows (N J b H : ℕ) : Prop :=
  ∀ i < N, ∃ g, Row N J b H i g

private def position (N J H : ℕ) (e c : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ)
    (i k : ℕ) : ℕ :=
  if k = 0 then reserved N J H i + e i else g i (c i) (k-1)

private theorem flatten {J : ℕ} (hj : 0 < J) (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (n*J), f k) =
      ∑ i ∈ range n, ∑ k ∈ range J, f (i*J+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem pack {N J b H : ℕ} (hj : 0 < J) (hh : 2*3^J+2 ≤ H)
    (g : ℕ → ℕ → ℕ → ℕ) (hg : ∀ i < N, Row N J b H i (g i))
    (e c : ℕ → ℕ) (he : ∀ i, e i < 2*3^J+2) :
    ∃ h : Fin (N*J) → ℕ, (∀ i, h i < N*J*H) ∧ StrictAnti h ∧
      polynomial h = low J (reserved N J H) e N +
        total (fun i u => contribution J i (g i u)) c N := by
  let p := position N J H e c g
  let f := fun j : ℕ => p (j/J) (j%J)
  have heq (i k : ℕ) (hk : k < J) : f (i*J+k) = p i k := by
    have hu : (i*J+k)/J = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj, Nat.div_eq_of_lt hk, Nat.zero_add]
    have hv : (i*J+k)%J = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    unfold f
    rw [hu,hv]
  have span (i k : ℕ) (hi : i < N) (hk : k < J) :
      bottom N J H i ≤ p i k ∧ p i k < (N-i)*(J*H) := by
    have he' : e i < H := (he i).trans_le hh
    have heq' : (N-i)*(J*H) = reserved N J H i + H := by
      unfold reserved bottom
      rw [show N-i = N-1-i+1 by omega, Nat.succ_mul, Nat.add_assoc,
        ← Nat.succ_mul (J-1) H, Nat.sub_add_cancel hj]
    rw [heq']
    by_cases hz : k = 0
    · simp only [p,position,hz,if_true]
      unfold reserved
      constructor <;> omega
    · have h := (hg i hi).1 (c i) (k-1) (by omega)
      simp only [p,position,if_neg hz]
      exact ⟨h.1,h.2.trans_le (Nat.le_add_right _ _)⟩
  have dec (i k l : ℕ) (hi : i < N) (hkl : k < l) (hl : l < J) : p i l < p i k := by
    have hz : l ≠ 0 := by omega
    by_cases h : k = 0
    · simp only [p,position,if_neg hz,h,if_true]
      exact ((hg i hi).1 (c i) (l-1) (by omega)).2.trans_le (Nat.le_add_right _ _)
    · simp only [p,position,if_neg hz,if_neg h]
      exact (hg i hi).2.1 (c i) (k-1) (l-1) (by omega) (by omega)

  have inside (j : Fin (N*J)) : j.val/J < N :=
    (Nat.div_lt_iff_lt_mul hj).mpr j.isLt
  refine ⟨fun j => f j.val,?_,?_,?_⟩
  · intro j
    rw [Nat.mul_assoc]
    exact (span _ _ (inside j) (Nat.mod_lt j.val hj)).2.trans_le
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · intro j k hjk
    have hij : j.val < k.val := hjk
    have hdiv : j.val/J ≤ k.val/J := Nat.div_le_div_right hij.le
    rcases hdiv.eq_or_lt with h | h
    · have hlt : j.val % J < k.val % J := by
        have h₁ := Nat.mod_add_div j.val J
        have h₂ := Nat.mod_add_div k.val J
        rw [h] at h₁
        omega
      change f k.val < f j.val
      unfold f
      rw [← h]
      exact dec _ _ _ (inside j) hlt (Nat.mod_lt k.val hj)
    · have hb : (N - k.val/J) * (J*H) ≤ bottom N J H (j.val/J) := by
        unfold bottom
        exact Nat.mul_le_mul_right _ (by omega)
      exact (span _ _ (inside k) (Nat.mod_lt k.val hj)).2.trans_le
        (hb.trans (span _ _ (inside j) (Nat.mod_lt j.val hj)).1)
  · change (∑ j : Fin (N*J), 3^j.val * 2^(f j.val)) = _
    rw [← Finset.sum_range (n := N*J) (fun j => (3:ℕ)^j * 2^(f j)), flatten hj]
    unfold low total
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    have hex : (∑ k ∈ range J, 3^(i*J+k) * 2^(f (i*J+k))) =
        ∑ k ∈ range J, 3^(i*J+k) * 2^(p i k) := by
      exact sum_congr rfl fun k hk => by rw [heq i k (mem_range.mp hk)]
    rw [hex,show range J = range (J-1+1) by rw [Nat.sub_add_cancel hj],
      sum_range_succ',add_comm]
    simp only [p,position,Nat.add_zero, if_true, Nat.succ_ne_zero, if_false,
      Nat.add_sub_cancel,contribution]

private theorem layout_of_rows {N J b H : ℕ} (hj : 0 < J) (hh : 2*3^J+2 ≤ H)
    (h : IndependentRows N J b H) : Layout N J b (N*J*H) := by
  have hex (i : ℕ) : ∃ g, i < N → Row N J b H i g := by
    by_cases hi : i < N
    · obtain ⟨g,hg⟩ := h i hi
      exact ⟨g,fun _ => hg⟩
    · exact ⟨fun _ _ => 0,fun h' => (hi h').elim⟩
  choose g hg using hex
  refine ⟨reserved N J H,fun i u => contribution J i (g i u),?_,?_,pack hj hh g hg⟩
  · apply Nat.modEq_zero_iff_dvd.mpr
    unfold total contribution
    refine dvd_sum (fun i _ => dvd_sum fun k _ => ?_)
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : i*J+(k+1) ≠ 0)) _
  · exact fun i hi => (hg i hi).2.2

private theorem reserve_room {j l : ℕ} (h : j < l) :
    2*3^j+2 ≤ 2*3^l := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show j+1 ≤ l from h)
  rw [pow_succ] at hp
  have hz : 0 < (3:ℕ)^j := by positivity
  omega

def Rows : Prop := IndependentRows groups width digits (2*L)

theorem layout (h : Rows) : ShortLayout := by
  have hl : 2*3^width+2 ≤ 2*L := reserve_room (j := width) (l := 2^34) (by unfold width; decide)
  have he : groups*width*(2*L) = Q*L := by
    rw [← Nat.mul_assoc]
    exact congrArg (fun z : ℕ => z * L) (show groups*width*2 = Q by unfold groups width Q; decide)
  have hx := layout_of_rows (N := groups) (b := digits) (by unfold width; decide : 0 < width) hl h
  rw [he] at hx
  exact hx

#print axioms layout

end CollatzDeltaOne.Positive.Single.Steering
