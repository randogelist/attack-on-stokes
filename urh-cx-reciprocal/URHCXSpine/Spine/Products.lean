import Mathlib

/-!
Integer splitting tests for the arithmetic URH spine.

The tower data are external. In particular the first-level identification
is a hypothesis about the actual splitting fields. The equivalence below
uses the full range of slack parameters to remove the degree-two power.
-/

namespace URHCXSpine

open Filter

/-- Natural subtraction gives the positive part of each summand. -/
def w (M p : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 M, (m ^ 4 - p)

/-- The upper cutoff is strict. Arbitrary splitting predicates need no
computable decision procedure in the abstract statement. -/
noncomputable def splitPrimeProduct (S : ℕ → Prop) (M : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ (Finset.range (M ^ 4)).filter (fun p => Nat.Prime p ∧ S p), p ^ w M p

noncomputable def degreeProduct (S : ℕ → Prop) (degree M : ℕ) : ℕ :=
  splitPrimeProduct S M ^ degree

theorem splitPrimeProduct_pos (S : ℕ → Prop) (M : ℕ) :
    0 < splitPrimeProduct S M := by
  classical
  unfold splitPrimeProduct
  apply Finset.prod_pos
  intro p hp
  have prime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  exact pow_pos prime.pos _

theorem degreeProduct_pos (S : ℕ → Prop) (degree M : ℕ) :
    0 < degreeProduct S degree M :=
  pow_pos (splitPrimeProduct_pos S M) _

theorem splitPrimeProduct_congr {S R : ℕ → Prop}
    (h : ∀ p : ℕ, Nat.Prime p → (S p ↔ R p)) (M : ℕ) :
    splitPrimeProduct S M = splitPrimeProduct R M := by
  classical
  unfold splitPrimeProduct
  apply Finset.prod_congr
  · ext p
    by_cases hp : Nat.Prime p
    · simp only [Finset.mem_filter, h p hp]
    · simp [hp]
  · intro p _
    rfl

private def rootCandidates (h M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun r => r ^ h ≤ M)

private theorem root_nonempty {h : ℕ} (hh : 0 < h) (M : ℕ) :
    (rootCandidates h M).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), ?_⟩⟩
  rw [zero_pow hh.ne']
  exact Nat.zero_le _

/-- Exact integer h-th root for h positive. The test never uses h = 0. -/
def floorRoot (h M : ℕ) : ℕ :=
  if hh : 0 < h then (rootCandidates h M).max' (root_nonempty hh M) else 0

theorem floorRoot_pow_le {h : ℕ} (hh : 0 < h) (M : ℕ) :
    floorRoot h M ^ h ≤ M := by
  rw [floorRoot, dif_pos hh]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem (rootCandidates h M) (root_nonempty hh M))).2

private theorem le_own_pow (r : ℕ) {h : ℕ} (hh : 0 < h) : r ≤ r ^ h := by
  cases h with
  | zero => omega
  | succ k =>
    by_cases hr : r = 0
    · subst r
      exact Nat.zero_le _
    · have hp : 1 ≤ r ^ k := pow_pos (Nat.pos_of_ne_zero hr) _
      rw [pow_succ]
      simpa only [one_mul] using Nat.mul_le_mul_right r hp

theorem le_floorRoot {h M r : ℕ} (hh : 0 < h) (hr : r ^ h ≤ M) :
    r ≤ floorRoot h M := by
  rw [floorRoot, dif_pos hh]
  have hm : r ≤ M := (le_own_pow r hh).trans hr
  have hmem : r ∈ rootCandidates h M :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hr⟩
  exact Finset.le_max' (rootCandidates h M) r hmem

def threshold (h M : ℕ) : ℕ := 2 ^ (M ^ 7 * floorRoot h M)

theorem threshold_pos (h M : ℕ) : 0 < threshold h M :=
  pow_pos (by decide : (0 : ℕ) < 2) _

/-- Increasing the slack index from h to 2h absorbs a square. -/
theorem threshold_square {h : ℕ} (hh : 0 < h) :
    ∀ᶠ M : ℕ in atTop, threshold (2 * h) M ^ 2 ≤ threshold h M := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (2 * h))] with M hM
  have hh' : 0 < 2 * h := by omega
  have hr : 2 ≤ floorRoot (2 * h) M := le_floorRoot hh' hM
  have hroot : 2 * floorRoot (2 * h) M ≤ floorRoot h M := by
    apply le_floorRoot hh
    calc
      (2 * floorRoot (2 * h) M) ^ h ≤
          (floorRoot (2 * h) M * floorRoot (2 * h) M) ^ h :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hr) _
      _ = floorRoot (2 * h) M ^ (2 * h) := by rw [pow_mul, sq]
      _ ≤ M := floorRoot_pow_le hh' M
  unfold threshold
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
  rw [mul_assoc, mul_comm (floorRoot (2 * h) M) 2]
  exact Nat.mul_le_mul_left _ hroot

def IntegerTest (L R : ℕ → ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ᶠ M : ℕ in atTop, L M ≤ threshold h M * R M

theorem integerTest_cancel (D L R : ℕ → ℕ) (hd : ∀ M, 0 < D M) :
    IntegerTest (fun M => D M * L M) (fun M => R M * D M) ↔ IntegerTest L R := by
  constructor
  · intro c h hh
    filter_upwards [c h hh] with M hm
    rw [← mul_assoc, mul_comm (threshold h M * R M) (D M)] at hm
    exact Nat.le_of_mul_le_mul_left hm (hd M)
  · intro c h hh
    filter_upwards [c h hh] with M hm
    rw [← mul_assoc, mul_comm (threshold h M * R M) (D M)]
    exact Nat.mul_le_mul_left _ hm

theorem integerTest_square_iff (L R : ℕ → ℕ) :
    IntegerTest (fun M => L M ^ 2) (fun M => R M ^ 2) ↔ IntegerTest L R := by
  constructor
  · intro c h hh
    filter_upwards [c h hh] with M hm
    have hs : L M ^ 2 ≤ (threshold h M * R M) ^ 2 := by
      rw [mul_pow]
      exact hm.trans (Nat.mul_le_mul_right _ (le_own_pow _ (by decide : 0 < 2)))
    by_contra hn
    have lt : threshold h M * R M < L M := lt_of_not_ge hn
    have hp : 0 < L M := lt_of_le_of_lt (Nat.zero_le _) lt
    apply (not_lt_of_ge hs)
    rw [sq, sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lt.le)
      (Nat.mul_lt_mul_of_pos_left lt hp)
  · intro c h hh
    filter_upwards [c (2 * h) (by omega), threshold_square hh] with M hm ht
    have hs := Nat.pow_le_pow_left hm 2
    rw [mul_pow] at hs
    exact hs.trans (Nat.mul_le_mul_right _ ht)

structure TowerData where
  abSplit : ℕ → ℕ → Prop
  fieldSplit : ℕ → ℕ → Prop
  abDegree : ℕ → ℕ
  fieldDegree : ℕ → ℕ

noncomputable def TowerData.left (T : TowerData) (j M : ℕ) : ℕ :=
  degreeProduct (T.fieldSplit j) (T.fieldDegree j) M *
  degreeProduct (T.abSplit (j + 1)) (T.abDegree (j + 1)) M

noncomputable def TowerData.right (T : TowerData) (j M : ℕ) : ℕ :=
  degreeProduct (T.fieldSplit (j + 1)) (T.fieldDegree (j + 1)) M *
  degreeProduct (T.abSplit j) (T.abDegree j) M

def CX_2 (T : TowerData) : Prop := ∀ j : ℕ, IntegerTest (T.left j) (T.right j)

def cubicAbelian (p : ℕ) : Prop := p % 3 = 1

def cubicSplit (p : ℕ) : Prop :=
  cubicAbelian p ∧ (2 ^ ((p - 1) / 3)) % p = 1

def Cubic : Prop :=
  IntegerTest (splitPrimeProduct cubicAbelian) (fun M => splitPrimeProduct cubicSplit M ^ 3)

/-- The initial pair is Q/Q. The next degrees are 2 and 6.
Only the values of the splitting predicates at primes matter. -/
structure FirstLevel (T : TowerData) : Prop where
  zeroDegree : T.fieldDegree 0 = T.abDegree 0
  zeroSplit : ∀ p : ℕ, Nat.Prime p → (T.fieldSplit 0 p ↔ T.abSplit 0 p)
  abDegree : T.abDegree 1 = 2
  fieldDegree : T.fieldDegree 1 = 6
  abSplit : ∀ p : ℕ, Nat.Prime p → (T.abSplit 1 p ↔ cubicAbelian p)
  fieldSplit : ∀ p : ℕ, Nat.Prime p → (T.fieldSplit 1 p ↔ cubicSplit p)

theorem first_iff_cubic {T : TowerData} (a : FirstLevel T) :
    IntegerTest (T.left 0) (T.right 0) ↔ Cubic := by
  let D := degreeProduct (T.abSplit 0) (T.abDegree 0)
  let L := splitPrimeProduct cubicAbelian
  let R := fun M => splitPrimeProduct cubicSplit M ^ 3
  have hl : T.left 0 = (fun M => D M * L M ^ 2) := by
    funext M
    change degreeProduct (T.fieldSplit 0) (T.fieldDegree 0) M *
      degreeProduct (T.abSplit 1) (T.abDegree 1) M = _
    simp only [D, L, degreeProduct, a.zeroDegree, a.abDegree,
      splitPrimeProduct_congr a.zeroSplit M, splitPrimeProduct_congr a.abSplit M]
  have hr : T.right 0 = (fun M => R M ^ 2 * D M) := by
    funext M
    change degreeProduct (T.fieldSplit 1) (T.fieldDegree 1) M *
      degreeProduct (T.abSplit 0) (T.abDegree 0) M = _
    simp only [D, R, degreeProduct, a.fieldDegree,
      splitPrimeProduct_congr a.fieldSplit M, ← pow_mul, show (3 : ℕ) * 2 = 6 by decide]
  rw [hl, hr]
  exact (integerTest_cancel D (fun M => L M ^ 2) (fun M => R M ^ 2)
    (fun M => degreeProduct_pos _ _ M)).trans (integerTest_square_iff L R)

theorem cubic_of_CX_2 {T : TowerData} (a : FirstLevel T) (c : CX_2 T) :
    Cubic :=
  (first_iff_cubic a).mp (c 0)

end URHCXSpine
