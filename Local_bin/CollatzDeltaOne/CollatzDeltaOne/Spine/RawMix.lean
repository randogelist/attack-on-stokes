import CollatzDeltaOne.Spine.Raw
import CollatzPrefixCount.Spine.Mix

/-!
The one-sided residue estimate on prefixes suffices for arbitrary marks
on half-open shells. Complementing the mark costs at most one unit per
cutoff, since the total signed discrepancy is periodic in the cutoff.
-/

namespace CollatzDeltaOne.Inverse
open ConditionalClosure.Reciprocal20
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def bump (z : ℕ) : ℝ :=
  if z % 3 = 0 then 0 else if z % 3 = 1 then -1 else 1

private theorem residue_total (z : ℕ) :
    (∑ n ∈ Finset.Icc 1 z, coeff n) = bump z := by
  induction z with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), Finset.sum_empty] <;> norm_num [bump]
  | succ z ih =>
    have he : Finset.Icc 1 (z+1) = insert (z+1) (Finset.Icc 1 z) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn : z+1 ∉ Finset.Icc 1 z := by rw [Finset.mem_Icc]; omega
    rw [he, Finset.sum_insert hn, ih]
    rcases (show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega) with h | h | h
    · norm_num [coeff,bump,h,show (z+1)%3 = 1 by omega]
    · norm_num [coeff,bump,h,show (z+1)%3 = 2 by omega]
    · norm_num [coeff,bump,h,show (z+1)%3 = 0 by omega]

private def block (t z : ℕ) (g : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 z).filter (marked t g)

private def score (t z : ℕ) (g : ℕ → Prop) : ℝ :=
  ∑ n ∈ block t z g, coeff n

private theorem score_count (t z : ℕ) (g : ℕ → Prop) :
    score t z g =
      3 * (prefixCount (fun n => marked t g n ∧ n % 3 = 2) z : ℝ) -
        (prefixCount (marked t g) z : ℝ) := by
  classical
  have hr : ((block t z g).filter (fun n => n % 3 = 2)).card =
      prefixCount (fun n => marked t g n ∧ n % 3 = 2) z := by
    unfold prefixCount
    apply congrArg Finset.card
    ext n
    simp only [block, Finset.mem_filter, and_assoc]
  have hc : (block t z g).card = prefixCount (marked t g) z := rfl
  unfold score coeff
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hr, hc]
  rw [mul_comm _ (3 : ℝ)]

private theorem score_complement (t z : ℕ) (g : ℕ → Prop) :
    score t z g + score t z (fun y => ¬ g y) = bump z := by
  classical
  have he : block t z g ∪ block t z (fun y => ¬ g y) = Finset.Icc 1 z := by
    ext n
    simp only [Finset.mem_union, block, Finset.mem_filter, marked]
    tauto
  have hd : Disjoint (block t z g) (block t z (fun y => ¬ g y)) := by
    apply Finset.disjoint_left.mpr
    intro n h h'
    simp only [block, Finset.mem_filter, marked] at h h'
    exact h'.2 h.2
  unfold score
  rw [← Finset.sum_union hd, he, residue_total]

private theorem prefix_abs {D : ℝ} (hmix : TernaryMix 3 D)
    {t z : ℕ} (hl : 4^t ≤ z) (hu : z ≤ 2*9^(t+1)) (g : ℕ → Prop) :
    |score t z g| ≤ D*z/((t : ℝ)+1)^3 + 1 := by
  have upper (f : ℕ → Prop) : score t z f ≤ D*z/((t : ℝ)+1)^3 := by
    rw [score_count]
    linarith only [hmix t z hl hu f]
  have hb : -1 ≤ bump z := by unfold bump; split_ifs <;> norm_num
  apply abs_le.mpr
  constructor
  · linarith only [hb, score_complement t z g, upper (fun y => ¬ g y)]
  · linarith only [upper g]

private theorem sample_score {b c : ℕ} (hbc : b ≤ c) (m : ℕ) (g : ℕ → Prop) :
    (∑ n ∈ sample m b c g, coeff n) = score (m/2) c g - score (m/2) b g := by
  classical
  have hd : Disjoint (sample m b c g) (block (m/2) b g) := by
    apply Finset.disjoint_left.mpr
    intro n hs hp
    simp only [sample, block, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hs hp
    exact (not_lt_of_ge hp.1.2) hs.1.1
  have he : sample m b c g ∪ block (m/2) b g = block (m/2) c g := by
    ext n
    simp only [sample, block, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc, marked]
    constructor
    · rintro (⟨⟨h₁,h₂⟩,ht⟩ | ⟨⟨h₁,h₂⟩,ht⟩) <;> exact ⟨⟨by omega,by omega⟩,ht⟩
    · rintro ⟨⟨h₁,h₂⟩,ht⟩
      rcases le_or_gt n b with hh | hh
      · exact Or.inr ⟨⟨h₁,hh⟩,ht⟩
      · exact Or.inl ⟨⟨hh,h₂⟩,ht⟩
  unfold score
  rw [eq_sub_iff_add_eq, ← Finset.sum_union hd, he]

private theorem dyadic_score {D : ℝ} (hD : 0 ≤ D) (hmix : TernaryMix 3 D)
    {m z : ℕ} (hm : 4 ≤ m) (hl : 2^m ≤ z) (hu : z ≤ 2^(m+1)) (g : ℕ → Prop) :
    |score (m/2) z g| ≤ (16*D + 8)*2^m / ((m : ℝ)+1)^3 := by
  have h₁ : 4^(m/2) ≤ z := by
    calc
      (4 : ℕ)^(m/2) = 2^(2*(m/2)) := by rw [pow_mul] <;> norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ z := hl
  have h₂ : z ≤ 2*9^(m/2+1) := by
    calc
      z ≤ 2^(m+1) := hu
      _ ≤ 2^(2*(m/2+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^(m/2+1) := by rw [pow_mul] <;> norm_num
      _ ≤ 9^(m/2+1) := Nat.pow_le_pow_left (by decide) _
      _ ≤ 2*9^(m/2+1) := by omega
  have h₃ : (m : ℝ)+1 ≤ 2*(((m/2 : ℕ) : ℝ)+1) := by
    exact_mod_cast (show m+1 ≤ 2*(m/2+1) by omega)
  have hz : (z : ℝ) ≤ 2 * (2 : ℝ)^m := by
    rw [mul_comm, ← pow_succ]
    exact_mod_cast hu
  let v : ℝ := ((m/2 : ℕ) : ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  have ht : D*z/v^3 * ((m : ℝ)+1)^3 ≤ 16*D*2^m := by
    calc
      _ ≤ D*z/v^3 * (2*v)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)
      _ = 8 * (D*z) := by field_simp <;> ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hz hD]
  refine (prefix_abs hmix h₁ h₂ g).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < ((m : ℝ)+1)^3)).mpr
  change (D*z/v^3 + 1) * ((m : ℝ)+1)^3 ≤ _
  linarith only [ht,cube_le m hm]

theorem raw_of_mix {D : ℝ} (hD : 0 ≤ D) (hmix : TernaryMix 3 D) : Raw := by
  refine ⟨32*D + 16, by positivity, ?_⟩
  intro m hm b c hb hbc hc g
  rw [sample_score hbc]
  calc
    _ ≤ |score (m/2) c g| + |score (m/2) b g| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (score (m/2) c g) (-(score (m/2) b g))
    _ ≤ (16*D+8)*2^m/((m : ℝ)+1)^3 + (16*D+8)*2^m/((m : ℝ)+1)^3 :=
      add_le_add (dyadic_score hD hmix hm (hb.trans hbc) hc g)
        (dyadic_score hD hmix hm hb (hbc.trans hc) g)
    _ = _ := by ring

end
end CollatzDeltaOne.Inverse
