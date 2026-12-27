import OldroydBConcentration.Spine.Grid
import OldroydBConcentration.Spine.NatCone

/-!
Right-closed ratio cells. A row is constant from K onwards.
At the boundary i = n, both grid indices are M-1. Beyond K the right
ray is horizontal, so the final check covers arbitrarily large ratios.
-/

namespace OldroydBConcentration

def cellQ (M K : ℕ) (Q : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  Q (j % M) (min (j / M) K)

def coneCheck (M K : ℕ) (Q : ℕ → ℕ → ℕ) (c U V : ℕ → ℕ) (j : ℕ) : Bool :=
  let d := if j = K*M then 1 else j+1
  let e := if j = K*M then 0 else M
  ((List.range M).all (fun r => decide (M*M ≤ j*r ∨ c j ≤ Q r 0))) &&
    natCone j M d e (cellQ M K Q j) (c j) (U j) (V j) (U (j+1)) (V (j+1))

/-- Small independent blocks keep kernel reduction local. -/
def chunk (f : ℕ → Bool) (a l : ℕ) : Bool :=
  (List.range l).all (fun k => f (a+k))

theorem chunk_spec {f : ℕ → Bool} {a l : ℕ} (h : chunk f a l = true)
    (j : ℕ) (ha : a ≤ j) (hl : j < a+l) : f j = true := by
  unfold chunk at h
  have hh : f (a + (j-a)) = true :=
    List.all_eq_true.mp h (j-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le ha] at hh

private theorem grid_reciprocal {M i n : ℕ} (hm : 0 < M) (hn : 0 < n) (hni : n ≤ i) :
    M-1 ≤ grid M n i ∧ grid M i n < M ∧ grid M n i * grid M i n < M*M := by
  have hi := hn.trans_le hni
  obtain ⟨hl,hu⟩ := grid_spec hm hn hi
  have hr := (grid_spec hm hi hn).1
  have hmn := Nat.mul_le_mul_left M hni
  have mid : M ≤ grid M n i + 1 := by
    by_contra! h
    exact (not_lt_of_ge (hmn.trans hu)) (Nat.mul_lt_mul_of_pos_right h hn)
  have hlo : grid M i n < M := by
    by_contra! h
    exact (not_le_of_gt hr) (hmn.trans (Nat.mul_le_mul_right i h))
  refine ⟨by omega, hlo, ?_⟩
  have ha := Nat.mul_le_mul_right (grid M i n * i) hl.le
  have hb := Nat.mul_lt_mul_of_pos_left hr (Nat.mul_pos hm hi)
  have hab := lt_of_le_of_lt ha hb
  by_contra! h
  have hx := Nat.mul_le_mul_right (n*i) h
  nlinarith only [hab,hx]

private theorem clip_eq {M K : ℕ} {Q : ℕ → ℕ → ℕ}
    (hm : 0 < M) (tail : ∀ r < M, Q r K = Q 0 K) (g : ℕ) :
    cellQ M K Q (min g (K*M)) = cellQ M K Q g := by
  rcases le_total g (K*M) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hk : K ≤ g / M := (Nat.le_div_iff_mul_le hm).mpr h
    have hk' : K ≤ (K*M) / M := (Nat.le_div_iff_mul_le hm).mpr le_rfl
    unfold cellQ
    rw [min_eq_right hk', min_eq_right hk, tail ((K*M) % M) (Nat.mod_lt _ hm),
      tail (g % M) (Nat.mod_lt _ hm)]

theorem allocation_of_cells {M K : ℕ} {Q : ℕ → ℕ → ℕ} {c U V : ℕ → ℕ}
    (hm : 0 < M) (hk : 0 < K) (tail : ∀ r < M, Q r K = Q 0 K)
    (checks : ∀ j, M-1 ≤ j → j ≤ K*M → coneCheck M K Q c U V j = true) :
    Allocation (rate M K Q) := by
  apply allocation_of_pair
  intro i n hn hni
  have hi := hn.trans_le hni
  let g := grid M n i
  let r := grid M i n
  let j := min g (K*M)
  have hKM : M ≤ K*M := by
    simpa using Nat.mul_le_mul_right M (show 1 ≤ K from hk)
  obtain ⟨hl,hr,hprod⟩ := grid_reciprocal hm hn hni
  have hj : M-1 ≤ j := le_min hl ((Nat.sub_le _ _).trans hKM)
  have htop : j ≤ K*M := min_le_right _ _
  have hgj : j ≤ g := min_le_left _ _
  have hlt : j*r < M*M := lt_of_le_of_lt (Nat.mul_le_mul_right r hgj) hprod
  have hv := checks j hj htop
  simp only [coneCheck, Bool.and_eq_true] at hv
  obtain ⟨hc, hcone⟩ := hv
  have hcr : c j ≤ Q r 0 := by
    have hc' : decide (M*M ≤ j*r ∨ c j ≤ Q r 0) = true :=
      List.all_eq_true.mp hc r (List.mem_range.mpr hr)
    exact (of_decide_eq_true hc').resolve_left (not_le_of_gt hlt)
  have hlo : j*n ≤ M*i := (Nat.mul_le_mul_right n hgj).trans (grid_spec hm hn hi).1.le
  have hhi : (if j = K*M then 0 else M)*i ≤ (if j = K*M then 1 else j+1)*n := by
    by_cases h : j = K*M
    · simp [h]
    · have heq : j = g := by
        rcases le_total g (K*M) with ht | ht
        · exact min_eq_left ht
        · exact (h (min_eq_right ht)).elim
      rw [if_neg h, if_neg h, heq]
      exact (grid_spec hm hn hi).2
  have h := natCone_sound hcone hlo hhi
  have hq : cellQ M K Q j = cellQ M K Q g := clip_eq hm tail g
  rw [hq] at h
  have hsmall : rate M K Q i n = (Q r 0 : ℝ) / 1000000000 := by
    change (Q (r % M) (min (r / M) K) : ℝ) / 1000000000 = _
    rw [Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, min_eq_left (Nat.zero_le K)]
  rw [hsmall]
  refine le_trans h (add_le_add le_rfl ?_)
  have hcast : (c j : ℝ) ≤ (Q r 0 : ℝ) := by exact_mod_cast hcr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num))
      (Nat.cast_nonneg n)) (Real.sqrt_nonneg _)

end OldroydBConcentration
