import AttackOnTPC.RHTPC.ReverseProof.Spine.DiskFractions
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A finite difference filter for the other poles

A nonzero constant survives every operator E - p with p ≠ 1.
Here E shifts the coefficient index by one. The argument is uniform
in the starting index and imposes no ordering on the other pole moduli.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private theorem pole_window_aux (T : Finset ℂ) :
    1 ∉ T → ∀ (v : ℕ → ℂ) (A : ℂ → ℂ) (c : ℂ), c ≠ 0 →
    Tendsto (fun n : ℕ => v n - ∑ p ∈ T, A p * p^n) atTop (𝓝 c) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      ∃ m : ℕ, k ≤ m ∧ m ≤ k + T.card ∧ ε ≤ ‖v m‖ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _ v A c hc h
    have hv : Tendsto v atTop (𝓝 c) := by simpa using h
    have hc' := norm_pos_iff.mpr hc
    refine ⟨‖c‖ / 2, by positivity, ?_⟩
    filter_upwards [(tendsto_order.1 hv.norm).1 _ (half_lt_self hc')] with k hk
    exact ⟨k,le_rfl,Nat.le_add_right _ _,le_of_lt hk⟩
  | @insert p T hp ih =>
    intro hT v A c hc h
    have hn : 1 ≠ p := fun e => hT (Finset.mem_insert.mpr (Or.inl e))
    have ht : 1 ∉ T := fun e => hT (Finset.mem_insert.mpr (Or.inr e))
    let w := fun n : ℕ => v (n+1) - p * v n
    let B := fun q : ℂ => A q * (q-p)
    have hlim : Tendsto (fun n : ℕ => w n - ∑ q ∈ T, B q * q^n)
        atTop (𝓝 ((1-p)*c)) := by
      have h' := (h.comp (tendsto_add_atTop_nat 1)).sub
        ((tendsto_const_nhds (x := p)).mul h)
      rw [show (1-p)*c = c - p*c by ring]
      refine h'.congr fun n => ?_
      simp only [Function.comp_apply, Finset.sum_insert hp, w]
      have hsum : (∑ q ∈ T, B q * q^n) =
          (∑ q ∈ T, A q * q^(n+1)) - p * (∑ q ∈ T, A q * q^n) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold B
        rw [pow_succ]
        ring
      rw [hsum, pow_succ p]
      ring
    obtain ⟨ε,hε,hw⟩ := ih ht w B _ (mul_ne_zero (sub_ne_zero.mpr hn) hc) hlim
    have hd : 0 < 1 + ‖p‖ := by positivity
    refine ⟨ε / (1 + ‖p‖), by positivity, ?_⟩
    filter_upwards [hw] with k hk
    obtain ⟨m,hm,hmax,hbig⟩ := hk
    rw [Finset.card_insert_of_notMem hp]
    rcases le_or_gt (ε / (1 + ‖p‖)) ‖v m‖ with hv | hv
    · exact ⟨m,hm,by omega,hv⟩
    · refine ⟨m+1,by omega,by omega,?_⟩
      by_contra! hsmall
      have hmul := mul_le_mul_of_nonneg_left hv.le (norm_nonneg p)
      have hle := hbig.trans (norm_sub_le (v (m+1)) (p * v m))
      rw [norm_mul] at hle
      have hcancel : (1 + ‖p‖) * (ε / (1 + ‖p‖)) = ε := by field_simp
      linarith only [hle,hmul,hsmall,hcancel]

theorem DiskFractions.window {v : ℕ → ℂ} (h : DiskFractions v) :
    ∃ (d : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      ∃ m : ℕ, k ≤ m ∧ m ≤ k+d ∧ ε ≤ ‖v m‖ := by
  obtain ⟨T,A,c,hT,hc,hl⟩ := h.expansion
  exact ⟨T.card, pole_window_aux T hT v A c hc hl⟩

end AttackOnTPC.RHTPC
