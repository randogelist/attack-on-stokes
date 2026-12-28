import AlgebraicNormality.Spine.Core

/-! The diagonal heavy-word tail in BX08. Natural cutoffs suffice by rounding up. -/
noncomputable section
namespace AlgebraicNormality.Analytic
open Finset Filter Topology
set_option autoImplicit false

def light {α : Type} [DecidableEq α] (S : Finset ℕ) (f : ℕ → α) (L : ℕ) : Finset ℕ :=
  S.filter (fun i => (S.filter (fun j => f j = f i)).card ≤ L)

theorem light_cap {α : Type} [DecidableEq α] (S : Finset ℕ) (f : ℕ → α) (L : ℕ)
    (w : α) : ((light S f L).filter (fun i => f i = w)).card ≤ L := by
  by_cases h : (S.filter (fun i => f i = w)).card ≤ L
  · refine (card_le_card ?_).trans h
    intro i hi
    obtain ⟨hl, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1, he⟩
  · have hempty : ((light S f L).filter (fun i => f i = w)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi hiw
      have hh := (mem_filter.mp hi).2
      rw [hiw] at hh
      exact h hh
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- At threshold twice the cap, at most twice the discarded mass is heavy. -/
theorem heavy_bound {α : Type} [Fintype α] [DecidableEq α] (S U : Finset ℕ)
    (f : ℕ → α) (L : ℕ) (hc : ∀ w, (U.filter (fun i => f i = w)).card ≤ L) :
    (S \ light S f (2*L)).card ≤ 2 * (S \ U).card := by
  have partition (V : Finset ℕ) : V.card =
      ∑ w : α, (V.filter (fun i => f i = w)).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)
  rw [partition (S \ light S f (2*L)), partition (S \ U), mul_sum]
  apply sum_le_sum
  intro w _
  let F := fun V : Finset ℕ => V.filter (fun i => f i = w)
  by_cases h : (F S).card ≤ 2 * L
  · have hempty : F (S \ light S f (2*L)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi hiw
      obtain ⟨hiS, hn⟩ := mem_sdiff.mp hi
      apply hn
      refine mem_filter.mpr ⟨hiS, ?_⟩
      rw [hiw]
      exact h
    change (F (S \ light S f (2*L))).card ≤ _
    rw [hempty, card_empty]
    exact Nat.zero_le _
  · have h₁ : F (S \ light S f (2*L)) ⊆ F S := by
      intro i hi
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_sdiff.mp hm).1,he⟩
    have h₂ : F S \ F U ⊆ F (S \ U) := by
      intro i hi
      obtain ⟨hf,hu⟩ := mem_sdiff.mp hi
      obtain ⟨hs,he⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, fun hU => hu (mem_filter.mpr ⟨hU,he⟩)⟩,he⟩
    have h₃ : (F U).card ≤ L := hc w
    have h₄ := (Finset.le_card_sdiff (F U) (F S)).trans (card_le_card h₂)
    have h₅ := card_le_card h₁
    change (F (S \ light S f (2*L))).card ≤ 2 * (F (S \ U)).card
    omega

def tailMass {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k L : ℕ) : ℝ :=
  ((range (b^k) \ light (range (b^k)) (digits hb x k) L).card : ℝ) / ↑(b^k)

def Repetition {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (E : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ k in atTop, tailMass hb x k (C * k^E) < ε

theorem repetition_of_trimmed {b : ℕ} {hb : 2 ≤ b} {x : ℝ}
    (h : Trimmed hb x) : ∃ E, Repetition hb x E := by
  obtain ⟨C,E,U,_,hl,hc⟩ := h
  refine ⟨E, ?_⟩
  intro ε he
  refine ⟨2*C, ?_⟩
  filter_upwards [hc, hl.eventually (gt_mem_nhds (half_pos he))] with k hk hsmall
  have bound := heavy_bound (range (b^k)) (U k) (digits hb x k) (C*k^E) hk
  unfold tailMass
  rw [mul_assoc]
  have hdiv := div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr bound) (Nat.cast_nonneg (α := ℝ) (b^k))
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at hdiv
  refine hdiv.trans_lt ?_
  have hsmall' : ((range (b^k) \ U k).card : ℝ) / ↑(b^k) < ε / 2 := hsmall
  linarith

theorem trimmed_of_repetition {b : ℕ} {hb : 2 ≤ b} {x : ℝ} {E : ℕ}
    (h : Repetition hb x E) : Trimmed hb x := by
  let U := fun k : ℕ => light (range (b^k)) (digits hb x k) (k^(E+1))
  refine ⟨1, E+1, U, fun k => filter_subset _ _, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨C,hC⟩ := h ε he
    filter_upwards [hC, eventually_ge_atTop C] with k hk hle
    have hpos : 0 ≤ ((range (b^k) \ U k).card : ℝ) / ↑(b^k) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
    refine lt_of_le_of_lt ?_ hk
    unfold tailMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hiS,hout⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hiS, fun hm => hout ?_⟩
    refine mem_filter.mpr ⟨hiS, (mem_filter.mp hm).2.trans ?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hle
  · exact Eventually.of_forall fun k w => by
      rw [one_mul]
      exact light_cap _ _ _ w

theorem trimmed_iff_repetition {b : ℕ} {hb : 2 ≤ b} {x : ℝ} :
    Trimmed hb x ↔ ∃ E, Repetition hb x E :=
  ⟨repetition_of_trimmed, fun ⟨_,h⟩ => trimmed_of_repetition h⟩

end AlgebraicNormality.Analytic
end
