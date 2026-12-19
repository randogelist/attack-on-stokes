import OZDI_FIXED_PAIR_RECOVERY.Spine.Fields

/-! Coefficientwise logarithmic derivatives. Both directions use finite sums. -/

noncomputable section
namespace OZDI.FixedPair

def LogRec (F D : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ((n : ℂ) + 1) * F (n+1) =
    (∑ i ∈ Finset.range n, D i * F (n-i)) + D n * F 0

theorem log_mem (K : Subfield ℂ) (F D : ℕ → ℂ) (h : LogRec F D)
    (hf : ∀ i, F i ∈ K) (hne : F 0 ≠ 0) : ∀ i, D i ∈ K := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e : D i = (((i : ℂ) + 1) * F (i+1) -
        ∑ j ∈ Finset.range i, D j * F (i-j)) / F 0 := by
      apply (eq_div_iff hne).2
      rw [h i, add_sub_cancel_left]
    rw [e]
    refine K.div_mem (K.sub_mem (K.mul_mem
      (K.add_mem (natCast_mem K i) K.one_mem) (hf _)) ?_) (hf 0)
    exact sum_mem fun j hj => K.mul_mem (ih j (Finset.mem_range.mp hj)) (hf _)

theorem series_mem (K : Subfield ℂ) (F D : ℕ → ℂ) (h : LogRec F D)
    (hd : ∀ i, D i ∈ K) (h0 : F 0 ∈ K) : ∀ i, F i ∈ K := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact h0
    | succ n =>
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have e : F (n+1) = ((∑ j ∈ Finset.range n, D j * F (n-j)) +
          D n * F 0) / ((n : ℂ) + 1) := by
        apply (eq_div_iff hn).2
        rw [mul_comm, h n]
      rw [e]
      refine K.div_mem (K.add_mem ?_ (K.mul_mem (hd n) h0))
        (K.add_mem (natCast_mem K n) K.one_mem)
      exact sum_mem fun j _ => K.mul_mem (hd j) (ih (n-j) (by omega))

def harmonic (k r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (2*k), (((j : ℂ) + 1)^r)⁻¹

theorem harmonic_mem (K : Subfield ℂ) (k r : ℕ) : harmonic k r ∈ K :=
  sum_mem fun j _ => K.inv_mem (pow_mem (K.add_mem (natCast_mem K j) K.one_mem) r)

/-- Classical coefficient input, in split form so both directions of the
field computation are visible. The even orders above two use Euler's
rational multiples of powers of π². -/
def TaylorInput (k : ℕ) : Prop :=
  ∃ D E : ℕ → ℂ, LogRec (A k) D ∧ LogRec (B k) E ∧
    E 0 - D 0 + harmonic k 1 = linearConstant ∧
    E 1 - D 1 + harmonic k 2 = theta / 12 ∧
    (∀ j : ℕ, 0 < j → E (2*j) - D (2*j) + harmonic k (2*j+1) =
      riemannZeta (2 * (j : ℂ) + 1)) ∧
    (∀ j : ℕ, 0 < j → ∃ q : ℚ, E (2*j+1) - D (2*j+1) + harmonic k (2*j+2)
      = (q : ℂ) * theta^(j+1))

theorem full_field (k : ℕ) (hk : 0 < k) (ht : TaylorInput k) :
    tailField k 0 1 = referenceField k := by
  obtain ⟨D,E,ha,hb,hc,hp,ho,he⟩ := ht
  have hn : A k 0 ≠ 0 := by rw [A_zero]; exact zeta_value_ne_zero k hk
  have hm : B k 0 ≠ 0 := by rw [B_zero]; exact zeta_slope_ne_zero k hk
  apply le_antisymm
  · let K := referenceField k
    have hπ : theta ∈ K := by
      apply Subfield.subset_closure
      exact Or.inl rfl
    have hγ : linearConstant ∈ K := by
      apply Subfield.subset_closure
      exact Or.inr (Or.inl rfl)
    have hpos (i : ℕ) : pos k i ∈ K := by
      apply Subfield.subset_closure
      exact Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))
    have hA (i : ℕ) := A_mem K k i (hpos i)
    have hD := log_mem K _ _ ha hA hn
    have hE (i : ℕ) : E i ∈ K := by
      have hW : E i - D i + harmonic k (i+1) ∈ K := by
        by_cases hi : i = 0
        · subst i; rw [hc]; exact hγ
        by_cases hi1 : i = 1
        · subst i; rw [hp]
          exact K.div_mem hπ (by simpa using (natCast_mem K 12))
        let j := i / 2
        have hj : 0 < j := by dsimp [j]; omega
        rcases (show i = 2*j ∨ i = 2*j+1 by dsimp [j]; omega) with hi2 | hi2
        · rw [hi2, ho j hj]
          apply Subfield.subset_closure
          exact Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩))
        · rw [hi2, (he j hj).choose_spec]
          exact K.mul_mem (SubfieldClass.ratCast_mem K _) (pow_mem hπ _)
      have hh := K.add_mem (K.sub_mem hW (harmonic_mem K k (i+1))) (hD i)
      simpa only [add_sub_cancel_right, sub_add_cancel] using hh
    have hB := series_mem K _ _ hb hE (B_zero_mem K k hk hπ (hA 0))
    apply Subfield.closure_le.mpr
    rintro z (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact hpos i
    · exact neg_of_B K k i (hB i)
  · let K := tailField k 0 1
    have hD := log_mem K _ _ ha (fun i => A_mem K k i (pos_mem k 0 1 i (by omega))) hn
    have hE := log_mem K _ _ hb (fun i => B_mem K k i (neg_mem k 0 1 i (by omega))) hm
    have hw (i r : ℕ) := K.add_mem (K.sub_mem (hE i) (hD i)) (harmonic_mem K k r)
    apply Subfield.closure_le.mpr
    rintro z (rfl | rfl | ⟨j,hj,rfl⟩ | ⟨i,rfl⟩)
    · have h12 : (12 : ℂ) ∈ K := by simpa using (natCast_mem K 12)
      have hh := K.mul_mem (hw 1 2) h12
      rw [hp, div_mul_cancel₀ _ (by norm_num : (12 : ℂ) ≠ 0)] at hh
      exact hh
    · exact hc ▸ hw 0 1
    · rw [← ho j hj]
      exact hw (2*j) (2*j+1)
    · exact pos_mem k 0 1 i (Nat.zero_le _)

end OZDI.FixedPair
