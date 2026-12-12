import OddZeta.Uniform10r3.Spine.Tuples

/-! Raise one endpoint at a time. The sum of the endpoint deficits
decreases strictly and the strict lower bound on the endpoint sum is preserved. -/

noncomputable section
namespace UniformOddZeta

theorem raise_all (m q bound : ℕ) (F : Multiset ℕ → Prop)
    (step : ∀ (b : ℕ) (v : Multiset ℕ), b + 1 ≤ m → (∀ j ∈ v, j ≤ m) →
      v.card + 1 = q → bound < b + v.sum →
      (F ((b + 1) ::ₘ v) ↔ F (b ::ₘ v)))
    (v : Multiset ℕ) (hv : ∀ j ∈ v, j ≤ m) (hc : v.card = q) (hb : bound < v.sum) :
    F v ↔ F (Multiset.replicate q m) := by
  let deficit (w : Multiset ℕ) := (w.map (fun j => m - j)).sum
  let goal (n : ℕ) : Prop := ∀ w : Multiset ℕ, deficit w = n →
    (∀ j ∈ w, j ≤ m) → w.card = q → bound < w.sum →
    (F w ↔ F (Multiset.replicate q m))
  have aux : ∀ n, goal n := by
    intro n
    refine Nat.strongRecOn (motive := goal) n ?_
    intro k ih w hw hle hcard hsum
    by_cases he : ∀ j ∈ w, j = m
    · have hrep : w = Multiset.replicate q m := Multiset.eq_replicate.mpr ⟨hcard, he⟩
      rw [hrep]
    push_neg at he
    obtain ⟨b, hmem, hne⟩ := he
    have hbm : b + 1 ≤ m := by
      have := hle b hmem
      omega
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hmem
    have hu : ∀ j ∈ u, j ≤ m := fun j hj => hle j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.card_cons] at hcard
    rw [Multiset.sum_cons] at hsum
    have hlt : deficit ((b + 1) ::ₘ u) < k := by
      rw [← hw]
      simp only [deficit, Multiset.map_cons, Multiset.sum_cons]
      omega
    refine (step b u hbm hu hcard hsum).symm.trans ?_
    refine ih _ hlt ((b + 1) ::ₘ u) rfl ?_ ?_ ?_
    · exact Multiset.forall_mem_cons.mpr ⟨hbm, hu⟩
    · rw [Multiset.card_cons, hcard]
    · rw [Multiset.sum_cons]
      omega
  exact aux (deficit v) v rfl hv hc hb

theorem endpoint_algebra (r m b : ℕ) (v : Multiset ℕ) :
    sqFactor (↑(b + 1 : ℕ) : ℝ) * tupleA r m (b ::ₘ v) =
      tupleA r m ((b + 1) ::ₘ v) *
        ((Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 -
          Polynomial.C (((↑(b + 1 : ℕ) : ℝ) - 1 / 2) ^ 2)) := by
  let c : Poly := Polynomial.C (1 / 2 : ℝ)
  let z : Poly := Polynomial.C (↑(b + 1 : ℕ) : ℝ)
  have hc : c + c = 1 := by
    unfold c
    rw [← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one]
  have hz : z = Polynomial.C (b : ℝ) + 1 := by
    unfold z
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
  have hfac : (Polynomial.X + c) ^ 2 - (z - c) ^ 2 =
      (Polynomial.X - Polynomial.C (b : ℝ)) * (Polynomial.X + z) := by
    calc
      _ = (Polynomial.X - z + (c + c)) * (Polynomial.X + z) := by ring
      _ = _ := by rw [hc, hz]; ring
  rw [tupleA_cons, tupleA_cons, sqFactor, map_pow, map_pow, map_sub]
  change (Polynomial.X ^ 2 - z ^ 2) *
      ((Polynomial.X - Polynomial.C (b : ℝ)) * tupleA r m v) =
    (Polynomial.X - z) * tupleA r m v * ((Polynomial.X + c) ^ 2 - (z - c) ^ 2)
  rw [hfac]
  ring

end UniformOddZeta
