import LihWang.WX02.Spine.Blocks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

/-!
§42.1. In a finite block, columns are sampled without replacement.
Restriction to the first k labels has the uniform law on k-tuples of
distinct columns. This identifies the diagonal monomials directly with
the coefficients of the original, unnormalized permanent polynomial.
-/

noncomputable section
namespace LihWang.WX02.SixReplay
open Finset Blocks

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

def diagEdges (k : ℕ) : List ℕ := (List.range k).map (fun i => 11 * i)

theorem diag_product (x : ℕ → ℝ) (k : ℕ) :
    monomial (diagEdges k) x = ∏ i : Fin k, x (11 * i.val) := by
  induction k with
  | zero => simp [monomial, diagEdges]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    unfold monomial diagEdges at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih]
    simp

theorem diag_entries (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (s : Labels n) {k : ℕ} (hk : k ≤ 6) :
    monomial (diagEdges k) (entries A R s) =
      ∏ i : Fin k, X A (R (s.1 (idx i.val))) (s.2 (idx i.val)) := by
  rw [diag_product]
  refine prod_congr rfl ?_
  intro i _
  have hd : 11 * i.val / 10 = i.val := by omega
  have hm : 11 * i.val % 10 = i.val := by omega
  simp only [entries, hd, hm]

/-- The filtered labels are a product of an embedding and a permutation. -/
theorem finite_sample_sum {q : ℕ} (hq : q ≠ 3) (f : Labels n → ℝ) :
    (∑ s ∈ samples n q, f s) =
      ∑ e : Fin 6 ↪ Fin n, ∑ σ : Equiv.Perm (Fin 6), f (σ, e) := by
  classical
  rw [← Fintype.sum_prod_type
    (fun p : (Fin 6 ↪ Fin n) × Equiv.Perm (Fin 6) => f (p.2, p.1))]
  symm
  unfold samples
  refine sum_bij (fun p _ => ((p.2, p.1) : Labels n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _, Or.inr p.1.injective⟩
  · intro p _ p' _ he
    refine Prod.ext ?_ (congrArg Prod.fst he)
    exact Function.Embedding.ext (fun i => congrArg (fun t : Labels n => t.2 i) he)
  · rintro ⟨σ, c⟩ hm
    have hc : Function.Injective c := ((mem_filter.mp hm).2).resolve_left hq
    exact ⟨(⟨c, hc⟩, σ), mem_univ _, rfl⟩

theorem finite_sample_card (n : ℕ) {q : ℕ} (hq : q ≠ 3) :
    ((samples n q).card : ℝ) = (n.descFactorial 6 : ℝ) * 720 := by
  have h := finite_sample_sum hq (fun _ : Labels n => (1 : ℝ))
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_perm,
    Fintype.card_embedding_eq, Fintype.card_fin, show (6 : ℕ).factorial = 720 by decide,
    Nat.cast_ofNat] using h

/-- Two uses of the same ambient permutation average remove the need
to enumerate completions of a k-tuple individually. -/
theorem projected_columns {k : ℕ} (y : Fin 6 ↪ Fin n) (p : Fin k ↪ Fin 6)
    (F : (Fin k ↪ Fin n) → ℝ) :
    (∑ e : Fin 6 ↪ Fin n, F (p.trans e)) * (n.descFactorial k : ℝ) =
      (∑ e : Fin k ↪ Fin n, F e) * (n.descFactorial 6 : ℝ) := by
  have h6 := Blocks.perm_average y (fun e => F (p.trans e))
  have hk := Blocks.perm_average (p.trans y) F
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin] at h6 hk
  have hn : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  refine mul_left_cancel₀ hn ?_
  rw [← mul_assoc, ← h6, ← mul_assoc (n.factorial : ℝ), ← hk]
  exact mul_right_comm _ _ _

private def firstLabels {k : ℕ} (hk : k ≤ 6) : Fin k ↪ Fin 6 :=
  ⟨fun i => idx i.val, by
    intro i j h
    have he := congrArg Fin.val h
    change i.val % 6 = j.val % 6 at he
    rw [Nat.mod_eq_of_lt (by omega : i.val < 6),
      Nat.mod_eq_of_lt (by omega : j.val < 6)] at he
    exact Fin.ext he⟩

theorem finite_sample_total (hn : 6 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin 6 → Fin n) {k q : ℕ} (hk : k ≤ 6) (hq : q ≠ 3) :
    average A R q (monomial (diagEdges k)) * (n.descFactorial 6 : ℝ) =
      ∑ e : Fin 6 ↪ Fin n, symmTensor A R (fun i : Fin k => e (idx i.val)) := by
  have hp : (n.descFactorial 6 : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)).ne'
  unfold average
  rw [finite_sample_card n hq, finite_sample_sum hq]
  have he (s : Labels n) := diag_entries A R s hk
  simp only [he]
  unfold symmTensor
  rw [← mul_sum]
  field_simp <;> ring

theorem finite_sample_distinct (hn : 6 ≤ n) (hR : Frame A R)
    {k q : ℕ} (hk : k ≤ 6) (hq : q ≠ 3) :
    average A R q (monomial (diagEdges k)) * (n.descFactorial k : ℝ) =
      distinctSum A R (id : Fin k → Fin k) := by
  have hp : (n.descFactorial 6 : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)).ne'
  refine mul_right_cancel₀ hp ?_
  rw [mul_right_comm, finite_sample_total hn A R hk hq]
  exact projected_columns (n := n) ⟨R, hR.1⟩ (firstLabels hk)
    (fun e => symmTensor A R e)

/-- The finite-sample formula also covers k = 0 and k = 1. -/
theorem finite_coeff (hn : 7 ≤ n) (hR : Frame A R) {k q : ℕ}
    (hk : k ≤ 6) (hq : q ≠ 3) :
    coeff A k = ((Nat.choose 6 k : ℕ) : ℝ) * average A R q (monomial (diagEdges k)) := by
  have hn6 : 6 ≤ n := by omega
  have hd := Blocks.diagonal hn6 hR hk
  rw [← finite_sample_distinct hn6 hR hk hq,
    Nat.descFactorial_eq_factorial_mul_choose 6 k, Nat.cast_mul] at hd
  have hk' : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hn' : (n.descFactorial k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hk.trans hn6))).ne'
  refine mul_right_cancel₀ (mul_ne_zero hk' hn') ?_
  rw [hd]
  ring

end LihWang.WX02.SixReplay
end
