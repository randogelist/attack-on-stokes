import OldroydBConcentration.Spine.Paths

/-!
Verification of one row at integer scale 10^9. The quotient proposes
a pivot. Its polynomial inequality is checked independently, so no
correctness assumption on the rounding algorithm enters the theorem.
-/

namespace OldroydBConcentration

private def nextPivot (w b L : ℕ) : ℕ :=
  L - (w ^ 2 + b - 1) / b

/-- Check m successive edges from k, with incoming pivot b. -/
private def checkPivots (q : ℕ → ℕ) (a L last : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, b => decide (0 < b ∧ b ≤ L ∧ last ≤ b)
  | m + 1, k, b =>
    let w := q k - a
    let c := nextPivot w b L
    decide (0 < b ∧ b ≤ L ∧ a ≤ q k ∧ w ^ 2 + b * c ≤ b * L) &&
      checkPivots q a L last m (k + 1) c

private def Budget (q : ℕ → ℕ) (a L start m : ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ i ≤ m, 0 < b i ∧ b i ≤ L) ∧
  ∀ i < m, a ≤ q (start + i) ∧
    (q (start + i) - a) ^ 2 + b i * b (i + 1) ≤ b i * L

private def prependPivot (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => f i

private theorem checkPivots_sound {q : ℕ → ℕ} {a L last m k b : ℕ}
    (h : checkPivots q a L last m k b = true) :
    ∃ f : ℕ → ℕ, f 0 = b ∧ last ≤ f m ∧ Budget q a L k m f := by
  induction m generalizing k b with
  | zero =>
    rw [checkPivots, decide_eq_true_eq] at h
    exact ⟨fun _ => b, rfl, h.2.2, fun _ _ => ⟨h.1, h.2.1⟩, fun i hi => by omega⟩
  | succ m ih =>
    rw [checkPivots] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hL, ha, hw⟩, ht⟩ := h
    obtain ⟨f, hf, he, hv, hs⟩ :=
      ih (k := k + 1) (b := nextPivot (q k - a) b L) ht
    refine ⟨prependPivot b f, rfl, he, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hp, hL⟩
      | succ i => exact hv i (by omega)
    · intro i hi
      cases i with
      | zero =>
        change a ≤ q k ∧ (q k - a) ^ 2 + b * f 0 ≤ b * L
        rw [hf]
        exact ⟨ha, hw⟩
      | succ i =>
        change a ≤ q (k + i.succ) ∧
          (q (k + i.succ) - a) ^ 2 + f i * f (i + 1) ≤ f i * L
        have hi' : k + i.succ = k + 1 + i := by omega
        rw [hi']
        exact hs i (by omega)

private theorem scaled_edge {w a b c L : ℕ} (ha : a ≤ w)
    (h : (w - a) ^ 2 + b * c ≤ b * L) :
    ((w : ℝ) / 1000000000 - (a : ℝ) / 1000000000) ^ 2 ≤
      ((b : ℝ) / 1000000000) * ((L : ℝ) / 1000000000 - (c : ℝ) / 1000000000) := by
  have ht : ((↑(w - a) : ℝ) ^ 2 + (b : ℝ) * c) ≤ (b : ℝ) * L := by
    exact_mod_cast h
  rw [Nat.cast_sub ha] at ht
  rw [← sub_div, ← sub_div, div_pow, div_mul_div_comm, pow_two (1000000000 : ℝ)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [ht]

private theorem budget_cert {q b : ℕ → ℕ} {a L start m : ℕ}
    (h : Budget q a L start m b) :
    PathCert (fun i => (q (start + i) : ℝ) / 1000000000)
      ((a : ℝ) / 1000000000) ((L : ℝ) / 1000000000) m := by
  refine ⟨fun i => (b i : ℝ) / 1000000000, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (h.1 0 (Nat.zero_le m)).2
  · intro i hi
    have hp : (0 : ℝ) < b i := by exact_mod_cast (h.1 i hi.le).1
    exact div_pos hp (by norm_num)
  · positivity
  · intro i hi
    exact scaled_edge (h.2 i hi).1 (h.2 i hi).2

/-- At the interface keep the verified terminal pivot. Every subsequent
pivot equals c, and the interface edge uses only c ≤ f K. -/
private theorem extendPivots {q f : ℕ → ℕ} {a c K : ℕ}
    (hc : 0 < c) (ht : ∀ i, K ≤ i → q i = a + c)
    (he : c ≤ f K) (h : Budget q a (2 * c) 0 K f) (start m : ℕ) :
    ∃ g, Budget q a (2 * c) start m g := by
  let b (i : ℕ) := if i ≤ K then f i else c
  have valid (i : ℕ) : 0 < b i ∧ b i ≤ 2 * c := by
    by_cases hi : i ≤ K
    · simpa only [b, if_pos hi] using h.1 i hi
    · simp only [b, if_neg hi]
      omega
  have edge (i : ℕ) : a ≤ q i ∧ (q i - a) ^ 2 + b i * b (i + 1) ≤ b i * (2 * c) := by
    by_cases hi : i + 1 ≤ K
    · have hle : i ≤ K := by omega
      simpa only [b, if_pos hi, if_pos hle, Nat.zero_add] using h.2 i (by omega)
    · have hi' : K ≤ i := by omega
      have low : c ≤ b i := by
        rcases hi'.eq_or_lt with hEq | hlt
        · subst i
          simpa only [b, if_pos (le_refl K)] using he
        · simp only [b, if_neg (not_le.mpr hlt), le_refl]
      have hnext : b (i + 1) = c := if_neg hi
      rw [ht i hi', hnext, Nat.add_sub_cancel_left, pow_two]
      refine ⟨by omega, ?_⟩
      calc
        c * c + b i * c ≤ b i * c + b i * c :=
          Nat.add_le_add (Nat.mul_le_mul_right c low) (le_refl _)
        _ = b i * (2 * c) := by ring
  refine ⟨fun i => b (start + i), fun i _ => valid (start + i), ?_⟩
  intro i _
  simpa only [Nat.add_assoc] using edge (start + i)

/-- The first pass checks the infinite path up to the constant tail.
The second pass checks only the longest required finite path at each
start. The arguments A, E and B are scaled α, ε and δ respectively. -/
def pivots (q : ℕ → ℕ) (K A E D H B : ℕ) : Bool :=
  let c := 1000000000 - A + E
  let L := 2 * (1000000000 - B)
  let r := fun k => q (min k K)
  decide (H ≤ K ∧ A ≤ 1000000000 ∧ B ≤ 1000000000 ∧
    q K = 1000000000 + E ∧ 0 < c) &&
    (checkPivots r A (2 * c) c K 0 (2 * c) &&
      (List.range (K + 1)).all (fun s =>
        checkPivots r 0 L 0 (max (D - 2) (H - 1 - s)) s L))

set_option maxHeartbeats 1500000 in
theorem pivots_sound {q : ℕ → ℕ} {K A E D H B : ℕ}
    (h : pivots q K A E D H B = true) (start m : ℕ) :
    PathCert (fun d => (q (min (start + d) K) : ℝ) / 1000000000)
      ((A : ℝ) / 1000000000) (2 * (1 - (A : ℝ) / 1000000000 + (E : ℝ) / 1000000000)) m ∧
    ((m + 1 < D ∨ start + m < H) →
      PathCert (fun d => (q (min (start + d) K) : ℝ) / 1000000000)
        0 (2 * (1 - (B : ℝ) / 1000000000)) m) := by
  simp only [pivots, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hA, hB, hq, hc⟩, hfull, hshort⟩ := h
  let r (i : ℕ) := q (min i K)
  let c := 1000000000 - A + E
  constructor
  · have ht (i : ℕ) (hi : K ≤ i) : r i = A + c := by
      unfold r c
      rw [min_eq_right hi, hq]
      omega
    obtain ⟨f, _, he, hf⟩ := checkPivots_sound hfull
    obtain ⟨g, hg⟩ := extendPivots hc ht he hf start m
    have hs : ((↑(2 * c) : ℝ) / 1000000000) =
        2 * (1 - (A : ℝ) / 1000000000 + (E : ℝ) / 1000000000) := by
      unfold c
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hA]
      norm_num <;> ring
    have hpath := budget_cert (q := r) (b := g) (start := start)
      (m := m) (a := A) (L := 2*c) hg
    rw [hs] at hpath
    exact hpath
  · intro hlen
    let s := min start K
    have hs : s ∈ List.range (K + 1) := List.mem_range.mpr (by unfold s; omega)
    have hcheck := (List.all_eq_true.mp hshort) s hs
    obtain ⟨f, _, _, hf⟩ := checkPivots_sound hcheck
    have hm : m ≤ max (D - 2) (H - 1 - s) := by
      unfold s
      omega
    have hcert := (budget_cert (q := r) (a := 0) (L := 2 * (1000000000 - B))
      (b := f) (start := s) hf).truncate hm
    have hrow : (fun d => (r (s + d) : ℝ) / 1000000000) =
        (fun d => (q (min (start + d) K) : ℝ) / 1000000000) := by
      funext d
      have he : min (s + d) K = min (start + d) K := by unfold s; omega
      unfold r
      rw [he]
    have hscale : ((↑(2 * (1000000000 - B)) : ℝ) / 1000000000) =
        2 * (1 - (B : ℝ) / 1000000000) := by
      rw [Nat.cast_mul, Nat.cast_sub hB]
      norm_num <;> ring
    rw [hrow, hscale] at hcert
    simpa only [Nat.cast_zero, zero_div] using hcert

end OldroydBConcentration
