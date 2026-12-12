import OddZeta.Uniform10r3.Spine.ClassMinor

/-! Distinct row and column indices give a quadratic valuation bound
separately on each fiber. Empty fibers contribute zero. -/
namespace UniformOddZeta

private theorem fiber_index_sum {k : ℕ} {ι : Type*} [DecidableEq ι]
    (c : Fin k → ι) (u : Fin k → ℕ)
    (hu : Function.Injective (fun i => (c i, u i))) (a : ι) :
    (Fintype.card {i // c i = a} : ℤ) * ((Fintype.card {i // c i = a} : ℤ) - 1) ≤
      2 * (∑ i : {i // c i = a}, (u i.val : ℤ)) := by
  let e := (Fintype.equivFin {i // c i = a}).symm
  have hf : Function.Injective (fun i : {i // c i = a} => u i.val) := by
    intro i j hij
    apply Subtype.ext
    apply hu
    exact Prod.ext (i.property.trans j.property.symm) hij
  rw [← e.sum_comp (fun i => (u i.val : ℤ))]
  exact distinct_index_sum (k := Fintype.card {i // c i = a})
    ⟨fun j => u (e j).val, hf.comp e.injective⟩

theorem fiber_order {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Fin k → ι) (u v : Fin k → ℕ) (w : ι → ℤ)
    (h1 : Function.Injective (fun i => (c i, u i)))
    (h2 : Function.Injective (fun i => (c i, v i))) :
    ∃ m : ι → ℕ, (∑ a, m a) = k ∧
      (∑ a, ((m a : ℤ) ^ 2 + (m a : ℤ) * w a)) ≤
        ∑ i, (w (c i) + 1 + (u i : ℤ) + (v i : ℤ)) := by
  let m := fun a => Fintype.card {i // c i = a}
  refine ⟨m, ?_, ?_⟩
  · simpa [m] using (Fintype.sum_fiberwise c (fun _ => (1 : ℕ)))
  · rw [← Fintype.sum_fiberwise c (fun i => w (c i) + 1 + (u i : ℤ) + (v i : ℤ))]
    refine Finset.sum_le_sum fun a _ => ?_
    have hw : (∑ i : {i // c i = a}, (w (c i.val) + 1)) = (m a : ℤ) * (w a + 1) := by
      calc
        _ = ∑ _i : {i // c i = a}, (w a + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [i.property]
        _ = _ := by simp only [m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hw]
    have hu := fiber_index_sum c u h1 a
    have hv := fiber_index_sum c v h2 a
    dsimp only [m]
    ring_nf at hu hv ⊢
    linarith only [hu, hv]

end UniformOddZeta
