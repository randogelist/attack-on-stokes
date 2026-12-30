import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Powers
import CollatzDeltaOne.Positive.Spine.Orbit
import CollatzDeltaOne.Spine.Statement

/-!
Digit assembly for the shortened schedule. Each group has a reserved
position for the low digits and an independent change in its high digits.
All arguments are in the natural numbers. In particular no ordered
subtraction of the two target residues is needed.
-/
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem next_digits {a x k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (h : x ≡ a [MOD k]) :
    ∃ z : ℕ, x ≡ a + k*z [MOD k*m] := by
  let y := x + k*m*a
  have he : y ≡ x [MOD k*m] := by
    unfold y
    rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
  have ha : a ≤ y := by
    have hh := Nat.mul_le_mul_right a (show 1 ≤ k*m from Nat.mul_pos hk hm)
    unfold y
    omega
  have hy : a ≡ y [MOD k] := ((he.of_dvd (dvd_mul_right k m)).trans h).symm
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add ha).mp hy
  exact ⟨z,he.symm.trans (by rw [hz] <;> exact Nat.ModEq.rfl)⟩

private theorem unit_digit {a x k J : ℕ} (hk : 0 < k) (hj : 0 < J)
    (h : x ≡ a + k [MOD k*3]) :
    ∃ v : ℕ, v % 3 ≠ 0 ∧ x ≡ a + k*(v + 3^J) [MOD k*3^(J+1)] := by
  have h₀ : x ≡ a [MOD k] := by
    have hu := h.of_dvd (dvd_mul_right k 3)
    rwa [Nat.modEq_add_modulus_iff] at hu
  obtain ⟨z,hz⟩ := next_digits hk (by positivity : 0 < (3:ℕ)^(J+1)) h₀
  let v := z + 2*3^J
  have hd : 3 ∣ (3:ℕ)^J := by simpa using pow_dvd_pow (3:ℕ) (show 1 ≤ J from hj)
  have he : a + k*z ≡ a + k [MOD k*3] :=
    (hz.of_dvd (Nat.mul_dvd_mul_left k (dvd_pow_self 3 (Nat.succ_ne_zero J)))).symm.trans h
  have ht : k*z ≡ k*1 [MOD k*3] := by
    rw [Nat.mul_one]
    exact Nat.ModEq.add_left_cancel' a he
  have hv : z ≡ 1 [MOD 3] := Nat.ModEq.mul_left_cancel' hk.ne' ht
  refine ⟨v,?_,hz.trans ?_⟩
  · have hh : 2*3^J ≡ 0 [MOD 3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have hu := hv.add hh
    exact ne_of_eq_of_ne (show v % 3 = 1 from hu) (by decide : (1:ℕ) ≠ 0)
  · rw [show a + k*(v+3^J) = a + k*z + k*3^(J+1)*1 by unfold v; rw [pow_succ]; ring,
        Nat.modEq_add_modulus_mul_iff] <;> exact Nat.ModEq.rfl

/-- Each window contains a representative of every unit.
The two extra steps in the budget absorb the factor 4 in reach_bounded. -/
private theorem power_in_window {v J : ℕ} (hv : v % 3 ≠ 0) (f : ℕ) :
    ∃ e : ℕ, e < 2*3^J+2 ∧ 2^(f+e) ≡ v [MOD 3^(J+1)] := by
  let M := 3^(J+1)
  let p := fun x : ℕ => 2^f*x % M
  have hm : 0 < M := by unfold M; positivity
  have hi : Set.InjOn p ↑(range M) := by
    intro x hx y hy he
    have hc : Nat.Coprime M (2^f) :=
      ((show Nat.Coprime 3 2 by decide).pow_left (J+1)).pow_right f
    have hh : 2^f*x ≡ 2^f*y [MOD M] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hall : (range M).image p = range M := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).symm.le
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have hz : v % M ∈ (range M).image p := by
    rw [hall]
    exact mem_range.mpr (Nat.mod_lt v hm)
  obtain ⟨x,_,hx⟩ := mem_image.mp hz
  have he : 2^f*x ≡ v [MOD 3^(J+1)] := hx
  have hu : x % 3 ≠ 0 := by
    intro hd
    have hh : 2^f*x ≡ 0 [MOD 3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) _)
    exact hv ((he.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero J))).symm.trans hh)
  obtain ⟨k,hk,hc⟩ := reach_bounded hu (J+1)
  rw [Nat.add_sub_cancel] at hk
  refine ⟨k+2,by omega,?_⟩
  rw [pow_add (2:ℕ) f, pow_add (2:ℕ) k, Nat.mul_comm (2^k) (2^2)]
  exact (hc.mul_left (2^f)).trans he

def low (J : ℕ) (f e : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, 3^(i*J) * 2^(f i + e i)

private theorem low_digits {x a J : ℕ} (hj : 0 < J) (h : x ≡ a + 1 [MOD 3])
    (f : ℕ → ℕ) (n : ℕ) :
    ∃ e : ℕ → ℕ, (∀ i, e i < 2*3^J+2) ∧
      x ≡ a + low J f e n + 3^(n*J) [MOD 3^(n*J)*3] := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun _ => (show 0 < 2*3^J+2 by positivity),?_⟩
    simpa [low] using h
  | succ n ih =>
    obtain ⟨e,he,hr⟩ := ih
    obtain ⟨v,hv,hd⟩ := unit_digit (by positivity : 0 < (3:ℕ)^(n*J)) hj hr
    obtain ⟨u,hu,hp⟩ := power_in_window hv (f n)
    let e' := Function.update e n u
    have hh : low J f e' (n+1) = low J f e n + 3^(n*J) * 2^(f n + u) := by
      unfold low
      rw [sum_range_succ]
      refine congrArg₂ Nat.add (sum_congr rfl ?_) ?_
      · intro i hi
        simp only [e',Function.update_of_ne (mem_range.mp hi).ne]
      · simp [e']
    refine ⟨e',?_,?_⟩
    · intro i
      by_cases hi : i = n
      · simpa [hi,e'] using hu
      · simpa [e',hi] using he i
    · have hstep := (((hp.symm.add_right (3^J)).mul_left' (3^(n*J))).add_left
        (a + low J f e n))
      rw [hh,Nat.succ_mul, pow_add (3:ℕ) (n*J) J, Nat.mul_assoc (3^(n*J)) (3^J) 3,
        ← pow_succ (3:ℕ) J, ← Nat.add_assoc]
      have hsum := hd.trans hstep
      rw [Nat.mul_add (3^(n*J)), ← Nat.add_assoc] at hsum
      exact hsum

def total (A : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, A i (c i)

/-- The next block may change its own b digits freely and has no effect on
any earlier digit. All later blocks still have their original values. -/
def Blocks (A : ℕ → ℕ → ℕ) (N r b : ℕ) : Prop :=
  ∀ i < N, ∀ z : ℕ, ∃ u : ℕ,
    A i u ≡ A i 0 + 3^(r+i*b)*z [MOD 3^(r+(i+1)*b)]

private theorem high_digits {A : ℕ → ℕ → ℕ} {N r b x a : ℕ}
    (hb : Blocks A N r b) (h : x ≡ a + total A (fun _ => 0) N [MOD 3^r])
    (n : ℕ) (hn : n ≤ N) : ∃ c : ℕ → ℕ, (∀ i ≥ n, c i = 0) ∧
      x ≡ a + total A c N [MOD 3^(r+n*b)] := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ _ => rfl, by simpa using h⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    obtain ⟨z,hz⟩ := next_digits (by positivity : 0 < (3:ℕ)^(r+n*b))
      (by positivity : 0 < (3:ℕ)^b) he
    rw [← pow_add, Nat.add_assoc r, ← Nat.succ_mul n b] at hz
    obtain ⟨u,hu⟩ := hb n hn z
    let c' := Function.update c n u
    refine ⟨c',?_,hz.trans ?_⟩
    · intro i hi
      simp only [c',Function.update_of_ne (show i ≠ n by omega), hc i (by omega)]
    · let S := (range N).erase n
      let g := fun i => A i (c i)
      have hd : total A c N = A n 0 + ∑ i ∈ S, g i := by
        unfold total
        rw [← add_sum_erase _ _ (mem_range.mpr (show n < N by omega)), hc n le_rfl]
      have hd' : total A c' N = A n u + ∑ i ∈ S, g i := by
        unfold total
        rw [← add_sum_erase _ _ (mem_range.mpr (show n < N by omega))]
        refine congrArg₂ Nat.add ?_ (sum_congr rfl ?_)
        · simp [c']
        · intro i hi
          simp only [c',g,Function.update_of_ne (mem_erase.mp hi).1]
      rw [hd,hd',Nat.add_assoc a, Nat.add_right_comm (A n 0)]
      exact (hu.symm.add_right _).add_left _

/-- The arithmetic data still required from the moment construction.
The two inputs to the exponent list are independent. In each block
one index is reserved for e, while c controls its higher digits. -/
def Layout (N J b d : ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (A : ℕ → ℕ → ℕ),
    total A (fun _ => 0) N ≡ 0 [MOD 3] ∧
    Blocks A N (N*J) b ∧
    ∀ e c : ℕ → ℕ, (∀ i, e i < 2*3^J+2) →
      ∃ h : Fin (N*J) → ℕ, (∀ i, h i < d) ∧ StrictAnti h ∧
        polynomial h = low J f e N + total A c N

theorem cover_of_layout {N J b d : ℕ} (hj : 0 < J) (hr : 0 < N*J)
    (hd : 2^d * 4 ≡ 1 [MOD 3]) (hl : Layout N J b d) :
    GoodPaths.Schedule.WordCover (N*b) d := by
  obtain ⟨f,A,ha,hb,hp⟩ := hl
  intro w
  have hw : 3^(N*J)*w.val ≡ 0 [MOD 3] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 3 hr.ne') _)
  have he := hd.trans (((hw.add ha).add_right 1).symm)
  obtain ⟨e,he',h₀⟩ := low_digits hj he f N
  have hx : 2^d * 4 ≡ 3^(N*J)*w.val + low J f e N + total A (fun _ => 0) N
      [MOD 3^(N*J)] := by
    have hh := h₀.of_dvd (dvd_mul_right _ 3)
    rw [Nat.modEq_add_modulus_iff,Nat.add_right_comm (3^(N*J)*w.val)] at hh
    exact hh
  obtain ⟨c,_,hc⟩ := high_digits hb hx N le_rfl
  obtain ⟨h,hh,hs,hpoly⟩ := hp e c he'
  obtain ⟨v,hv,ho,ht⟩ := encode h hh hs
  refine ⟨v,hv,?_⟩
  unfold GoodPaths.Schedule.Matches
  rw [hv,ho,ht,hpoly,← Nat.add_assoc]
  exact hc

def groups : ℕ := 2^14
def width : ℕ := 2^25
def digits : ℕ := 2^26

def ShortLayout : Prop := Layout groups width digits (Q*L)

private theorem even_pow (k : ℕ) : 2^(2*k) * 4 ≡ 1 [MOD 3] := by
  have h : (4:ℕ) ≡ 1 [MOD 3] := by decide
  rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
  simpa only [one_pow, Nat.mul_one] using (h.pow k).mul h

theorem short_cover (h : ShortLayout) : GoodPaths.Schedule.WordCover Q (Q*L) := by
  have hd : 2^(Q*L) * 4 ≡ 1 [MOD 3] := by
    have hq : Q = 2 * 2^39 := by unfold Q; norm_num
    rw [hq, Nat.mul_assoc 2 (2^39) L]
    exact even_pow (2^39*L)
  unfold ShortLayout at h
  have hx := cover_of_layout (N := groups) (J := width) (b := digits) (d := Q*L)
    (by unfold width; positivity : 0 < width)
    (by unfold groups width; positivity : 0 < groups*width) hd h
  have hq : groups*digits = Q := by unfold groups digits Q; norm_num
  rw [hq] at hx
  exact hx

#print axioms short_cover

end CollatzDeltaOne.Positive.Single.Steering
