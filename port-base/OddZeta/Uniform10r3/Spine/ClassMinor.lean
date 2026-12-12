import OddZeta.Uniform10r3.Spine.LocalMinor

/-! A residue-class minor has distinct row and column indices.
Each side contributes at least the sum of the first k natural numbers. -/
namespace UniformOddZeta

private theorem index_sum_twice (k : ℕ) :
    2 * (∑ i : Fin k, (i.val : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    change 2 * (∑ i : Fin k, (i.val : ℤ)) + 2 * (k : ℤ) =
      (↑(k + 1 : ℕ) : ℤ) * ((↑(k + 1 : ℕ) : ℤ) - 1)
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem ordered_index_lower {k : ℕ} (e : Fin k ↪o ℕ) (i : Fin k) :
    i.val ≤ e i := by
  have aux : ∀ a : ℕ, ∀ h : a < k, a ≤ e ⟨a, h⟩ := by
    intro a
    induction a with
    | zero => intro h; exact Nat.zero_le _
    | succ a ih =>
      intro h
      have ha : a < k := Nat.lt_of_succ_lt h
      have hlt : (⟨a, ha⟩ : Fin k) < ⟨a + 1, h⟩ := Nat.lt_succ_self a
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih ha) (e.strictMono hlt))
  exact aux i.val i.isLt

theorem distinct_index_sum {k : ℕ} (u : Fin k ↪ ℕ) :
    (k : ℤ) * ((k : ℤ) - 1) ≤ 2 * (∑ i, (u i : ℤ)) := by
  let s := Finset.univ.map u
  have hc : s.card = k := by simp [s]
  let e := s.orderEmbOfFin hc
  have hm : Finset.univ.map e.toEmbedding = s := s.map_orderEmbOfFin_univ hc
  have he : (∑ i, (u i : ℤ)) = ∑ i, (e i : ℤ) := by
    calc
      _ = ∑ a ∈ s, (a : ℤ) := (Finset.sum_map Finset.univ u (fun a => (a : ℤ))).symm
      _ = ∑ a ∈ Finset.univ.map e.toEmbedding, (a : ℤ) := by rw [hm]
      _ = _ := Finset.sum_map Finset.univ e.toEmbedding (fun a => (a : ℤ))
  rw [← index_sum_twice, he]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
  intro i _
  exact_mod_cast ordered_index_lower e i

theorem class_minor {k p : ℕ} [Fact p.Prime] (A : Matrix (Fin k) (Fin k) ℚ)
    (u v : Fin k ↪ ℕ) (c : ℤ)
    (h : ∀ i j, A i j ≠ 0 → c + 1 + (u i : ℤ) + (v j : ℤ) ≤ padicValRat p (A i j))
    (ha : A.det ≠ 0) : (k : ℤ) ^ 2 + (k : ℤ) * c ≤ padicValRat p A.det := by
  refine le_trans ?_ (minor_order A (fun i => (u i : ℤ)) (fun j => (v j : ℤ)) (c + 1) h ha)
  have hu := distinct_index_sum u
  have hv := distinct_index_sum v
  ring_nf at hu hv ⊢
  linarith only [hu, hv]

end UniformOddZeta
