import URHConditional.Spine.S01.SignStarts.Spine.Rational

/-!
For a word with first entry A and all prefix sums between 0 and 4A,
finite summation by parts bounds its polynomial between A(1-x) and 4A.
Comparing two elementary polynomial squares gives a fifth moment ratio
of at most 2288, independently of the number of sign changes.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace URHConditional.S01Core.SignStarts

variable {m : ℕ}

def entryZ (w : Fin m → ℤ) (i : ℕ) : ℤ :=
  if hi : i < m then w ⟨i, hi⟩ else 0

def prefixSum (w : Fin m → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, entryZ w i

/-- All prefix sums of a nonempty word lie in [0,4A], where A is its first entry. -/
def Prefix (w : Fin m → ℤ) : Prop :=
  1 ≤ m ∧ 0 ≤ entryZ w 0 ∧
    ∀ n : ℕ, n ≤ m → 0 ≤ prefixSum w n ∧ prefixSum w n ≤ 4 * entryZ w 0

private theorem prefix_succ (w : Fin m → ℤ) (n : ℕ) :
    prefixSum w (n+1) = prefixSum w n + entryZ w n := by
  unfold prefixSum
  rw [Finset.sum_range_succ]

private def partialPoly (w : Fin m → ℤ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (entryZ w i : ℝ) * x^i

/-- Retain the last prefix times x^n in both inequalities during induction. -/
theorem prefix_envelope {w : Fin m → ℤ} (hw : Prefix w) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (entryZ w 0 : ℝ) * (1 - x) ≤ ∑ i : Fin m, (w i : ℝ) * x^i.val ∧
    (∑ i : Fin m, (w i : ℝ) * x^i.val) ≤ 4 * (entryZ w 0 : ℝ) := by
  let A : ℝ := entryZ w 0
  let s (n : ℕ) : ℝ := prefixSum w n
  have ha : 0 ≤ A := by
    dsimp only [A]
    exact_mod_cast hw.2.1
  have hs (n : ℕ) (hn : n ≤ m) : 0 ≤ s n ∧ s n ≤ 4 * A := by
    dsimp only [s, A]
    exact ⟨by exact_mod_cast (hw.2.2 n hn).1, by exact_mod_cast (hw.2.2 n hn).2⟩
  have ds (n : ℕ) : s (n+1) = s n + (entryZ w n : ℝ) := by
    simp only [s, prefix_succ, Int.cast_add]
  have dp (n : ℕ) : partialPoly w x (n+1) =
      partialPoly w x n + (entryZ w n : ℝ) * x^n := by
    unfold partialPoly
    rw [Finset.sum_range_succ]
  have bounds (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ m) :
      A * (1-x) + s n * x^n ≤ partialPoly w x n ∧
      partialPoly w x n ≤ 4 * A * (1-x^n) + s n * x^n := by
    induction n, hn using Nat.le_induction with
    | base =>
        have hs1 : s 1 = A := by simp [s, A, prefixSum]
        have hp1 : partialPoly w x 1 = A := by simp [partialPoly, A]
        rw [hp1, hs1, pow_one]
        constructor
        · exact le_of_eq (by ring)
        · linarith only [mul_nonneg ha (sub_nonneg.mpr hx.2)]
    | succ n hn ih =>
        obtain ⟨il, iu⟩ := ih (by omega)
        have hd : 0 ≤ x^n - x^(n+1) := by
          rw [pow_succ]
          exact sub_nonneg.mpr (mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2)
        have hl := mul_nonneg (hs _ hn').1 hd
        have hu := mul_nonneg (sub_nonneg.mpr (hs _ hn').2) hd
        rw [ds n] at hl hu
        rw [dp n, ds n]
        constructor <;> linarith only [il, iu, hl, hu]
  have he : partialPoly w x m = ∑ i : Fin m, (w i : ℝ) * x^i.val := by
    unfold partialPoly
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [entryZ, i.isLt]
  rw [← he]
  obtain ⟨hl, hu⟩ := bounds m hw.1 le_rfl
  have hp := pow_nonneg hx.1 m
  have hsm := hs m le_rfl
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hsm.1 hp)).trans hl
  · change partialPoly w x m ≤ 4 * A
    linarith only [hu, mul_le_mul_of_nonneg_right hsm.2 hp]

private theorem compare_poly {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ)
    (k : ℕ) (hk : k ≤ 10)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (∑ i, u i * x^i.val) ∧
      (∑ i, u i * x^i.val) ≤ ∑ j, v j * x^j.val) :
    qForm u k ≤ qForm v k := by
  rw [← integral_one u k hk, ← integral_one v k hk]
  refine intervalIntegral.integral_mono_on (by norm_num) (density_int u k 0 1)
    (density_int v k 0 1) ?_
  intro x hx
  obtain ⟨hn, he⟩ := h x hx
  unfold density
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2)
    (mul_nonneg (by norm_num) (pow_nonneg hx.1 _))

theorem prefix_fifth {w : Fin m → ℤ} (hw : Prefix w) :
    moment w 5 ≤ 2288 * mass w := by
  let A : ℝ := entryZ w 0
  let v : Fin m → ℝ := fun i => (w i : ℝ)
  let lo : Fin 2 → ℝ := ![A, -A]
  let hi : Fin 1 → ℝ := ![4*A]
  have ha : 0 ≤ A := by
    dsimp only [A]
    exact_mod_cast hw.2.1
  have hl : qForm lo 0 ≤ qForm v 0 := by
    refine compare_poly lo v 0 (by decide) ?_
    intro x hx
    have he : (∑ i, lo i * x^i.val) = A * (1-x) := by
      norm_num [lo, Fin.sum_univ_succ] <;> ring
    rw [he]
    exact ⟨mul_nonneg ha (sub_nonneg.mpr hx.2), (prefix_envelope hw x hx).1⟩
  have hu : qForm v 5 ≤ qForm hi 5 := by
    refine compare_poly v hi 5 (by decide) ?_
    intro x hx
    have he : (∑ i, hi i * x^i.val) = 4*A := by
      norm_num [hi, Fin.sum_univ_succ]
    rw [he]
    have hb := prefix_envelope hw x hx
    exact ⟨(mul_nonneg ha (sub_nonneg.mpr hx.2)).trans hb.1, hb.2⟩
  have h0 : qForm lo 0 = A^2 / 429 := by
    norm_num [qForm, lo, Fin.sum_univ_succ] <;> ring
  have h5 : qForm hi 5 = 16 * A^2 / 3 := by
    norm_num [qForm, hi, Fin.sum_univ_succ] <;> ring
  rw [h0] at hl
  rw [h5] at hu
  rw [← moment_zero]
  change qForm v 5 ≤ 2288 * qForm v 0
  linarith only [hl, hu]

theorem certified_of_prefix {e : EulerData} {N : ℕ} {w : Fin m → ℤ}
    (hb : e.Bounded) (hs : Sized e) (hw : Prefix w) :
    Certified e N w := by
  refine certified_fifth (le_trans (prefix_fifth hw) ?_) hb hs
  exact mul_le_mul_of_nonneg_right (by norm_num) (mass_nonneg w)

theorem block_of_prefix {e : EulerData} {N : ℕ} {w : Fin m → ℤ}
    (hN : 2 ≤ N) (hm : m ≤ N)
    (hb : e.Bounded) (hs : Sized e) (hw : Prefix w) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) :=
  block_of_certified hN hm (certified_of_prefix hb hs hw)

/-- A family with a sign change at every adjacent pair. -/
def alternating (m : ℕ) (i : Fin m) : ℤ := if i.val % 2 = 0 then 1 else -1

theorem prefix_alternating (hm : 1 ≤ m) : Prefix (alternating m) := by
  have ha : entryZ (alternating m) 0 = 1 := by
    simp [entryZ, alternating, show 0 < m by omega]
  have hsum (n : ℕ) (hn : n ≤ m) : prefixSum (alternating m) n = ((n % 2 : ℕ) : ℤ) := by
    induction n with
    | zero => simp [prefixSum]
    | succ n ih =>
        have hnm : n < m := hn
        rw [prefix_succ, ih hnm.le]
        simp only [entryZ, dif_pos hnm, alternating]
        split <;> omega
  refine ⟨hm, by rw [ha]; decide, ?_⟩
  intro n hn
  rw [hsum n hn, ha]
  omega

theorem block_alternating {e : EulerData} {N : ℕ}
    (hN : 2 ≤ N) (hm : m ≤ N) (hm' : 1 ≤ m) (hb : e.Bounded) (hs : Sized e) :
    0 ≤ block e.toCode N (fun i => (alternating m i : ℚ)) :=
  block_of_prefix hN hm hb hs (prefix_alternating hm')

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.prefix_fifth
#print axioms URHConditional.S01Core.SignStarts.block_of_prefix
#print axioms URHConditional.S01Core.SignStarts.block_alternating
