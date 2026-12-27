import LihWang.WX02.ReplayRoot
import LihWang.WX02.Spine.SmallNumbers
import LihWang.WX02.Spine.SmallOrbit
import LihWang.WX02.Spine.SmallCatalog

/-!
The matrix-free cost of SmallInputs. A row is an identity of linear
forms in word values. Powers, shifted factors and squares on the
generator side have already been accounted for by SixReplay.expanded.
No sign, invertibility or dimension statement is included in Identities.
-/

noncomputable section
namespace LihWang.WX02.SmallReplay
open SixReplay Finset

def dot (B : Fin 60 → ℝ) (v : ℕ → ℤ) : ℝ :=
  ∑ i : Fin 60, (v i.val : ℝ) * B i

theorem weighted (B : Fin 60 → ℝ) (l : Terms)
    (hc : ∀ a ∈ l, 0 ≤ dot B (entry a.1)) :
    0 ≤ dot B (fun i => combine l (fun j => entry j i)) := by
  induction l with
  | nil => simp [dot, combine]
  | cons a l ih =>
      have h := hc a (by simp)
      have ht := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
      have he : dot B (fun i => combine (a :: l) (fun j => entry j i)) =
          (a.2 : ℝ) * dot B (entry a.1) +
            dot B (fun i => combine l (fun j => entry j i)) := by
        unfold dot
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [combine, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc]
      rw [he]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h) ht

/-- All 12 signs follow by the integer rows once their generators have
nonnegative evaluation. This step works for arbitrary basis values. -/
theorem dot_nonneg (B : Fin 60 → ℝ) (p : ℕ) (hp : p < 12)
    (hg : ∀ a ∈ witness p, 0 ≤ dot B (entry a.1)) :
    0 ≤ dot B (rhs p) := by
  have hh := weighted B (witness p) hg
  have he : dot B (fun i => combine (witness p) (fun j => entry j i)) =
      ((denMinusOne p + 1 : ℕ) : ℝ) * dot B (rhs p) := by
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change (combine (witness p) (fun j => entry j i.val) : ℝ) * B i = _
    rw [SmallReplay.coordinate p hp i, Int.cast_mul, Int.cast_natCast, mul_assoc]
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (Nat.cast_pos.mpr (Nat.succ_pos _))

def atoms (n : ℕ) : ℕ → List ℕ :=
  if n = 4 then atoms4 else if n = 5 then atoms5 else atoms6

def base (n : ℕ) (L : WordValues) (i : Fin 60) : ℝ :=
  L (atoms n i.val) / (n.factorial : ℝ)^2

def multiplier (n j : ℕ) : ℝ :=
  (if n = 6 then 9 else 1) * ((max 1 (coordinateScale j) : ℕ) : ℝ)

theorem multiplier_pos (n j : ℕ) : 0 < multiplier n j := by
  unfold multiplier
  have hp : (0 : ℕ) < max 1 (coordinateScale j) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact mul_pos (by split_ifs <;> norm_num) (Nat.cast_pos.mpr hp)

def diag (n : ℕ) (L : WordValues) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * L (diagEdges k)

/-- All quantities depend only on the monomial functional and fixed
integers. The equation for a zero column has empty generator. -/
structure Row (n : ℕ) (L : WordValues) (p : ℕ) (y : ℝ) : Prop where
  control : y = dot (base n L) (rhs p)
  columns : ∀ a ∈ witness p,
    multiplier n a.1 * dot (base n L) (entry a.1) = assess L (expanded (item a.1))

structure Identities : Prop where
  four : ∀ L : WordValues, Laws 4 L → ∀ z : ℕ, z < 3 →
    Row 4 L z (fourControl (diag 4 L) z)
  five : ∀ L : WordValues, Laws 5 L → ∀ z : ℕ, z < 4 →
    Row 5 L (3+z) (fiveControl (diag 5 L) z)
  six : ∀ L : WordValues, Laws 6 L → ∀ z : ℕ, z < 5 →
    Row 6 L (7+z) (orderSixControl (diag 6 L) z)

theorem Row.nonneg {n p : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {y : ℝ} (h : Row n (orbit A) p y) (hA : DS A) (hp : p < 12) : 0 ≤ y := by
  rw [h.control]
  apply dot_nonneg _ p hp
  intro a ha
  refine nonneg_of_mul_nonneg_right ?_ (multiplier_pos n a.1)
  rw [h.columns a ha]
  exact orbit_generator hA _

theorem signs_four (H : Identities) {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : DS A) :
    SmallSigns A := by
  have he (z : ℕ) (hz : z < 3) : 0 ≤ fourControl (coeff A) z := by
    have hc (k : ℕ) (hk : k ≤ 4) : coeff A k = diag 4 (orbit A) k :=
      orbit_coeff (by decide) A hk
    have h := (H.four _ (laws_orbit (by decide) hA) z hz).nonneg hA (by omega)
    unfold fourControl at h ⊢
    rw [hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)]
    exact h
  refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using he 0 (by decide)
  · simpa only [Nat.cast_one] using he 1 (by decide)
  · simpa only [Nat.cast_ofNat] using he 2 (by decide)

theorem signs_five (H : Identities) {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : DS A) :
    SmallSigns A := by
  have he (z : ℕ) (hz : z < 4) : 0 ≤ fiveControl (coeff A) z := by
    have hc (k : ℕ) (hk : k ≤ 5) : coeff A k = diag 5 (orbit A) k :=
      orbit_coeff (by decide) A hk
    have h := (H.five _ (laws_orbit (by decide) hA) z hz).nonneg hA (by omega)
    unfold fiveControl at h ⊢
    rw [hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide)]
    exact h
  refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩)
  · simpa only [Nat.cast_zero] using he 0 (by decide)
  · simpa only [Nat.cast_one] using he 1 (by decide)
  · simpa only [Nat.cast_ofNat] using he 2 (by decide)
  · simpa only [Nat.cast_ofNat] using he 3 (by decide)

theorem signs_six (H : Identities) {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : DS A) :
    SmallSigns A := by
  have he (z : ℕ) (hz : z < 5) : 0 ≤ orderSixControl (coeff A) z := by
    have hc (k : ℕ) (hk : k ≤ 6) : coeff A k = diag 6 (orbit A) k :=
      orbit_coeff (by decide) A hk
    have h := (H.six _ (laws_orbit (by decide) hA) z hz).nonneg hA (by omega)
    unfold orderSixControl at h ⊢
    rw [hc 2 (by decide), hc 3 (by decide), hc 4 (by decide),
      hc 5 (by decide), hc 6 (by decide)]
    exact h
  refine Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩)
  · simpa only [Nat.cast_zero] using he 0 (by decide)
  · simpa only [Nat.cast_one] using he 1 (by decide)
  · simpa only [Nat.cast_ofNat] using he 2 (by decide)
  · simpa only [Nat.cast_ofNat] using he 3 (by decide)
  · simpa only [Nat.cast_ofNat] using he 4 (by decide)

/-- The reduction applies even at boundary matrices, with no restriction
on active rows or columns. -/
theorem signs (H : Identities) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 4 ≤ n) (hu : n < 7) (hA : DS A) : SmallSigns A := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl
  · exact signs_four H hA
  · exact signs_five H hA
  · exact signs_six H hA

theorem inputs (H : Identities) : SmallInputs := by
  intro n A hn hu hA _ _
  exact signs H hn hu hA

end LihWang.WX02.SmallReplay
end
