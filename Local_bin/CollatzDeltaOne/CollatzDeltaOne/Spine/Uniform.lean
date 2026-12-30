import CollatzDeltaOne.Spine.Telescope

/-!
BX05–BX06 at the target 4. A single finite test after half the
available parity bits suffices for all truncated inverse-tree labels.
The summation over dyadic shells below telescopes with a rational bound.
-/

namespace CollatzDeltaOne.Inverse

open CollatzAP Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Only the endpoint after floor(m/2) steps is supplied to the mark. -/
noncomputable def sample (m b c : ℕ) (g : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.Ioc b c).filter (fun n => g (orbit (m / 2) n))

/-- Weighted arithmetic estimate to be obtained from BXM (28).
    The mark is arbitrary and may change from one test to the next. -/
def ShellMix : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 4 ≤ m → ∀ b c : ℕ,
    2 ^ m ≤ b → b ≤ c → c ≤ 2 ^ (m+1) → ∀ g : ℕ → Prop,
      |∑ n ∈ sample m b c g, d n| ≤ C / ((m : ℝ) + 1)^3

private theorem layer_size {m j n : ℕ} (hj : j+2 ≤ m) (hn : n ∈ layer j) :
    n ≤ 2 ^ m := by
  simp only [layer, Finset.mem_filter, Finset.mem_Icc] at hn
  calc
    n ≤ 4 * 2 ^ j := hn.1.2
    _ = 2 ^ (j+2) := by rw [pow_add]; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hj

/-- Every hit of 4 from this interval occurs after the short sample.
    Natural subtraction also covers t smaller than the sample length. -/
theorem pullback {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ^ m < n) (t : ℕ) :
    n ∈ treePrefix t ↔ orbit (m / 2) n ∈ treePrefix (t - m / 2) := by
  rw [mem_prefix_iff, mem_prefix_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have hu : m / 2 ≤ j := by
      by_contra hlt
      exact (not_le_of_gt hn) (layer_size (by omega) h)
    refine ⟨j - m / 2, by omega, (mem_layer_iff _ _).mpr ?_⟩
    rw [← orbit_add, Nat.sub_add_cancel hu]
    exact (mem_layer_iff _ _).mp h
  · rintro ⟨j,hj,h⟩
    refine ⟨j + m / 2, by omega, (mem_layer_iff _ _).mpr ?_⟩
    rw [orbit_add]
    exact (mem_layer_iff _ _).mp h

theorem shell_eq {m b : ℕ} (hm : 4 ≤ m) (hb : 2 ^ m ≤ b) (c t : ℕ) :
    (treePrefix t).filter (fun n => b < n ∧ n ≤ c) =
      sample m b c (fun y => y ∈ treePrefix (t - m / 2)) := by
  classical
  ext n
  simp only [sample, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨ht,hb',hc⟩
    exact ⟨⟨hb',hc⟩, (pullback hm (lt_of_le_of_lt hb hb') t).mp ht⟩
  · rintro ⟨⟨hb',hc⟩,ht⟩
    exact ⟨(pullback hm (lt_of_le_of_lt hb hb') t).mpr ht, hb', hc⟩

private noncomputable def tailSum (b t : ℕ) : ℝ :=
  ∑ n ∈ (treePrefix t).filter (fun n => b < n), d n

private theorem split_tail {b c : ℕ} (hbc : b ≤ c) (t : ℕ) :
    tailSum b t =
      (∑ n ∈ (treePrefix t).filter (fun n => b < n ∧ n ≤ c), d n) + tailSum c t := by
  let s := (treePrefix t).filter (fun n => b < n ∧ n ≤ c)
  let u := (treePrefix t).filter (fun n => c < n)
  have he : (treePrefix t).filter (fun n => b < n) = s ∪ u := by
    ext n
    simp only [s, u, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ht,hn⟩
      rcases le_or_gt n c with hc | hc
      · exact Or.inl ⟨ht,hn,hc⟩
      · exact Or.inr ⟨ht,hc⟩
    · rintro (⟨ht,hn,_⟩ | ⟨ht,hc⟩)
      · exact ⟨ht,hn⟩
      · exact ⟨ht,lt_of_le_of_lt hbc hc⟩
  have hd : Disjoint s u := by
    apply Finset.disjoint_left.mpr
    intro n hs hu
    exact (not_lt_of_ge (Finset.mem_filter.mp hs).2.2) (Finset.mem_filter.mp hu).2
  unfold tailSum
  rw [he, Finset.sum_union hd]

private noncomputable def budget (C : ℝ) (m : ℕ) : ℝ := C / ((m : ℝ) + 1)

private theorem budget_step {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hm : 4 ≤ m) :
    C / ((m : ℝ) + 1)^3 ≤ budget C m - budget C (m+1) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (m : ℝ) + 2 ≤ ((m : ℝ) + 1)^2 := by nlinarith
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hq : 0 < (m : ℝ) + 2 := by positivity
  calc
    _ ≤ C / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      apply div_le_div_of_nonneg_left hC (mul_pos hp hq)
      exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)
    _ = budget C m - budget C (m+1) := by
      unfold budget
      rw [Nat.cast_succ, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      field_simp
      <;> ring

private theorem tail_step {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ m : ℕ, 4 ≤ m → ∀ b c : ℕ,
      2 ^ m ≤ b → b ≤ c → c ≤ 2 ^ (m+1) → ∀ g : ℕ → Prop,
        |∑ n ∈ sample m b c g, d n| ≤ C / ((m : ℝ) + 1)^3)
    {m : ℕ} (hm : 4 ≤ m) (b t : ℕ) :
    |tailSum (max b (2^m)) t| ≤ budget C m - budget C (m+1) +
      |tailSum (max b (2^(m+1))) t| := by
  have hu := budget_step hC hm
  have hp : 2 ^ m ≤ (2 : ℕ) ^ (m+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases le_total b (2^(m+1)) with hb | hb
  · have hbc : max b (2^m) ≤ 2^(m+1) := max_le hb hp
    have hl := le_max_right b (2^m)
    rw [max_eq_right hb, split_tail hbc, shell_eq hm hl]
    exact (abs_add_le _ _).trans (add_le_add
      ((hs m hm _ _ hl hbc le_rfl _).trans hu) le_rfl)
  · rw [max_eq_left hb, max_eq_left (hp.trans hb)]
    have hn : 0 ≤ C / ((m : ℝ) + 1)^3 := by positivity
    linarith

private theorem tail_zero {b t : ℕ} (h : 2 ^ (t+2) ≤ b) : tailSum b t = 0 := by
  have he : (treePrefix t).filter (fun n => b < n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨ht, hbn⟩ := Finset.mem_filter.mp hn
    obtain ⟨j,hj,hl⟩ := (mem_prefix_iff _ _).mp ht
    exact (not_le_of_gt hbn) ((layer_size (m := t+2) (by omega) hl).trans h)
  simp [tailSum, he]

theorem uniform_of_shell (h : ShellMix) : UniformTail := by
  obtain ⟨C,hC,hs⟩ := h
  intro ε hε
  obtain ⟨J,hJ⟩ := exists_nat_gt (C / ε)
  let M := max J 4
  have hm : 4 ≤ M := le_max_right _ _
  have hsmall : budget C M < ε := by
    have hj : (J : ℝ) ≤ M := by exact_mod_cast (show J ≤ M from le_max_left _ _)
    have hlt : C / ε < (M : ℝ) + 1 := by linarith
    apply (div_lt_iff₀ (show 0 < (M : ℝ) + 1 by positivity)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hlt
  refine ⟨2 ^ M, ?_⟩
  intro b hb t
  have hi : ∀ k : ℕ, |tailSum b t| ≤ budget C M - budget C (M+k) +
      |tailSum (max b (2^(M+k))) t| := by
    intro k
    induction k with
    | zero => simp [max_eq_left hb]
    | succ k ih =>
      have he := tail_step hC hs (m := M+k) (by omega) b t
      rw [Nat.add_succ]
      linarith
  have ht := hi (t+2)
  have hz : 2 ^ (t+2) ≤ max b (2^(M+(t+2))) :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : t+2 ≤ M+(t+2))).trans
      (le_max_right _ _)
  rw [tail_zero hz, abs_zero] at ht
  have hn : 0 ≤ budget C (M+(t+2)) := by unfold budget; positivity
  change |tailSum b t| < ε
  linarith

theorem limits_of_shell (h : ShellMix) :
    ∃ A : ℝ, Tendsto signed atTop (𝓝 A) ∧ Tendsto mass atTop (𝓝 A) :=
  common_limit (uniform_of_shell h)

end CollatzDeltaOne.Inverse
