import HLChan.Spine.ChanDischarge

/-!
Arithmetic of the dyadic deletion region (171) and its last divisor (191).
The analytic estimate for the discarded sums is a separate assertion.
-/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood.Composite194

def Deleted (X L T : ℕ) : Prop :=
  (L * T) ^ 2 ≤ X ∨ (L ^ 2 * T ≤ X ∧ L ^ 3 * T ^ 6 ≤ X ^ 2)

instance instDecidableDeleted (X L T : ℕ) : Decidable (Deleted X L T) := by
  unfold Deleted
  infer_instance

theorem Deleted.mono {X Y L L' T T' : ℕ} (h : Deleted X L T)
    (hX : X ≤ Y) (hL : L' ≤ L) (hT : T' ≤ T) : Deleted Y L' T' := by
  rcases h with h | ⟨h₁, h₂⟩
  · exact Or.inl ((Nat.pow_le_pow_left (Nat.mul_le_mul hL hT) 2).trans (h.trans hX))
  · exact Or.inr
      ⟨(Nat.mul_le_mul (Nat.pow_le_pow_left hL 2) hT).trans (h₁.trans hX),
       (Nat.mul_le_mul (Nat.pow_le_pow_left hL 3) (Nat.pow_le_pow_left hT 6)).trans
         (h₂.trans (Nat.pow_le_pow_left hX 2))⟩

/-- Every deleted block satisfies this necessary product bound. -/
theorem Deleted.product_ninth {X L T : ℕ} (h : Deleted X L T) :
    (L * T) ^ 9 ≤ X ^ 5 := by
  rcases h with h | ⟨h₁, h₂⟩
  · have hself : L * T ≤ (L * T) ^ 2 := by
      by_cases hz : L * T = 0
      · simp [hz]
      · simpa only [pow_two, mul_one] using
          Nat.mul_le_mul_left (L * T) (show 1 ≤ L * T by omega)
    calc
      (L * T) ^ 9 = ((L * T) ^ 2) ^ 4 * (L * T) := by ring
      _ ≤ X ^ 4 * X := Nat.mul_le_mul (Nat.pow_le_pow_left h 4) (hself.trans h)
      _ = X ^ 5 := by ring
  · calc
      (L * T) ^ 9 = (L ^ 2 * T) ^ 3 * (L ^ 3 * T ^ 6) := by ring
      _ ≤ X ^ 3 * X ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 3) h₂
      _ = X ^ 5 := by ring

/-- Taking s a power of two gives the dyadic equality examples in §46. -/
theorem deleted_corner (s : ℕ) :
    Deleted (s ^ 18) (s ^ 8) (s ^ 2) ∧ (s ^ 8 * s ^ 2) ^ 9 = (s ^ 18) ^ 5 := by
  unfold Deleted
  exact ⟨Or.inr ⟨le_of_eq (by ring), le_of_eq (by ring)⟩, by ring⟩

/-- For X = t² and T positive, truncating the enumeration at t loses no L. -/
theorem Deleted.le_side {t L T : ℕ} (h : Deleted (t ^ 2) L T) (hT : 1 ≤ T) :
    L ≤ t := by
  have hs : L ^ 2 ≤ t ^ 2 := by
    rcases h with h | ⟨h₁, _⟩
    · have hL : L ≤ L * T := by simpa only [mul_one] using Nat.mul_le_mul_left L hT
      exact (Nat.pow_le_pow_left hL 2).trans h
    · have hL : L ^ 2 ≤ L ^ 2 * T := by
        simpa only [mul_one] using Nat.mul_le_mul_left (L ^ 2) hT
      exact hL.trans h₁
  by_contra hn
  have hlt := Nat.pow_le_pow_left (show t + 1 ≤ L by omega) 2
  have he : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
  omega

private theorem cutoffIndex (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    omega

/-- Enumerate powers of two constructively. The extra exponent cutoff is
redundant since i + 1 ≤ 2^i. -/
def cutoffBlocks (t T : ℕ) : Finset ℕ :=
  ((Finset.range (t + 1)).image (fun i => (2 : ℕ) ^ i)).filter
    (fun L => L ≤ t ∧ Deleted (t ^ 2) L T)

theorem mem_cutoffBlocks {L t T : ℕ} :
    L ∈ cutoffBlocks t T ↔
      L ≤ t ∧ (∃ i : ℕ, L = 2 ^ i) ∧ Deleted (t ^ 2) L T := by
  rw [cutoffBlocks, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, _, hi⟩, hL, hD⟩
    exact ⟨hL, ⟨i, hi.symm⟩, hD⟩
  · rintro ⟨hL, ⟨i, hi⟩, hD⟩
    have hindex := cutoffIndex i
    exact ⟨⟨i, Finset.mem_range.mpr (by omega), hi.symm⟩, hL, hD⟩

/-- The last divisor in the initial segment of deleted dyadic blocks.
The empty supremum in ℕ is zero. -/
def headCut (t T : ℕ) : ℕ :=
  (cutoffBlocks t T).sup (fun L => 2 * L - 1)

theorem headCut_le_iff {t T n : ℕ} :
    headCut t T ≤ n ↔ ∀ L : ℕ, L ≤ t → (∃ i : ℕ, L = 2 ^ i) →
      Deleted (t ^ 2) L T → 2 * L - 1 ≤ n := by
  rw [headCut, Finset.sup_le_iff]
  constructor
  · intro h L hL hp hD
    exact h L (mem_cutoffBlocks.mpr ⟨hL, hp, hD⟩)
  · intro h L hL
    obtain ⟨hle, hp, hD⟩ := mem_cutoffBlocks.mp hL
    exact h L hle hp hD

theorem headCut_mono {t t' T T' : ℕ} (ht : t ≤ t') (hT : T' ≤ T) :
    headCut t T ≤ headCut t' T' := by
  apply headCut_le_iff.mpr
  intro L hL hp hD
  exact (headCut_le_iff.mp (le_refl (headCut t' T'))) L (hL.trans ht) hp
    (hD.mono (Nat.pow_le_pow_left ht 2) le_rfl hT)

theorem headCut_le_twice (t T : ℕ) : headCut t T ≤ 2 * t - 1 := by
  apply headCut_le_iff.mpr
  intro L hL _ _
  omega

theorem Deleted.end_le_headCut {t T L : ℕ} (h : Deleted (t ^ 2) L T)
    (hT : 1 ≤ T) (hp : ∃ i : ℕ, L = 2 ^ i) : 2 * L - 1 ≤ headCut t T :=
  (headCut_le_iff.mp (le_refl (headCut t T))) L (h.le_side hT) hp h

/-- In particular, d = 1 cannot be left in the terminal part in (191). -/
theorem one_le_headCut {t T : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) :
    1 ≤ headCut t T := by
  have h : Deleted (t ^ 2) 1 T :=
    Or.inl (by simpa only [one_mul] using Nat.pow_le_pow_left ht 2)
  exact h.end_le_headCut hT ⟨0, by simp⟩

private theorem cutoffGap {J L : ℕ} (hp : ∃ i : ℕ, J = 2 ^ i)
    (hq : ∃ i : ℕ, L = 2 ^ i) (h : J < L) : 2 * J ≤ L := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨i, rfl⟩ := hq
  have hji : j < i := by
    by_contra hn
    exact (not_le_of_gt h) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show i ≤ j by omega))
  calc
    2 * 2 ^ j = (2 : ℕ) ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hji)

/-- No gaps occur in the union of the deleted half-open blocks. -/
theorem le_headCut_iff_deleted {t T d L : ℕ} (hT : 1 ≤ T)
    (hp : ∃ i : ℕ, L = 2 ^ i) (hlo : L ≤ d) (hhi : d < 2 * L) :
    d ≤ headCut t T ↔ Deleted (t ^ 2) L T := by
  constructor
  · intro h
    by_contra hn
    have hsmall : headCut t T ≤ d - 1 := by
      apply headCut_le_iff.mpr
      intro J _ hJ hD
      have hlt : J < L := by
        by_contra hneg
        exact hn (hD.mono le_rfl (show L ≤ J by omega) le_rfl)
      have hgap := cutoffGap hJ hp hlt
      omega
    omega
  · intro h
    have hend := h.end_le_headCut hT hp
    omega

private theorem cutoffBlockExists (d : ℕ) (hd : 1 ≤ d) :
    ∃ L : ℕ, (∃ i : ℕ, L = 2 ^ i) ∧ L ≤ d ∧ d < 2 * L := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · exact ⟨1, ⟨0, by simp⟩, by omega, by omega⟩
    obtain ⟨L, hp, hlo, hhi⟩ := ih (by omega)
    by_cases h : d + 1 < 2 * L
    · exact ⟨L, hp, by omega, h⟩
    obtain ⟨i, hi⟩ := hp
    refine ⟨2 * L, ⟨i + 1, ?_⟩, by omega, by omega⟩
    rw [hi, pow_succ, Nat.mul_comm]

theorem le_headCut_iff_block {t T d : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d) :
    d ≤ headCut t T ↔ ∃ L : ℕ, (∃ i : ℕ, L = 2 ^ i) ∧
      L ≤ d ∧ d < 2 * L ∧ Deleted (t ^ 2) L T := by
  constructor
  · intro h
    obtain ⟨L, hp, hlo, hhi⟩ := cutoffBlockExists d hd
    exact ⟨L, hp, hlo, hhi, (le_headCut_iff_deleted hT hp hlo hhi).mp h⟩
  · rintro ⟨L, hp, hlo, hhi, hD⟩
    exact (le_headCut_iff_deleted hT hp hlo hhi).mpr hD

theorem headCut_attained {t T : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) :
    ∃ L : ℕ, L ∈ cutoffBlocks t T ∧ headCut t T = 2 * L - 1 := by
  obtain ⟨L, hp, hlo, hhi, hD⟩ :=
    (le_headCut_iff_block hT (one_le_headCut hT ht)).mp le_rfl
  have hend := hD.end_le_headCut hT hp
  exact ⟨L, mem_cutoffBlocks.mpr ⟨hD.le_side hT, hp, hD⟩, by omega⟩

end MasterPackage.HardyLittlewood.Composite194
