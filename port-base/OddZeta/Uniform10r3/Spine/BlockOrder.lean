import OddZeta.Uniform10r3.Spine.FiberOrder

/-! Local determinant estimate for a block diagonal rational matrix.
Nonzero permutation products pair indices in the same class. -/
noncomputable section
namespace UniformOddZeta

def ClassLower {ι : Type*} [Fintype ι] (k : ℕ) (w : ι → ℤ) (L : ℤ) : Prop :=
  ∀ m : ι → ℕ, ∑ a, m a = k → L ≤ ∑ a, ((m a:ℤ)^2 + (m a:ℤ)*w a)

theorem block_order {k p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin k) (Fin k) ℚ) (c d : Fin k → ι) (u v : Fin k → ℕ)
    (w : ι → ℤ) (L : ℤ) (hl : ClassLower k w L)
    (hu : Function.Injective (fun i => (c i, u i)))
    (hv : Function.Injective (fun i => (d i, v i)))
    (h : ∀ i j, A i j ≠ 0 → c i = d j ∧
      w (c i) + 1 + (u i:ℤ) + (v j:ℤ) ≤ padicValRat p (A i j))
    (ha : A.det ≠ 0) : L ≤ padicValRat p A.det := by
  classical
  let term (σ : Equiv.Perm (Fin k)) : ℚ :=
    ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, A (σ i) i
  have he : A.det = ∑ σ, term σ := Matrix.det_apply' A
  rw [he] at ha ⊢
  refine val_sum_ge Finset.univ term _ ?_ ha
  intro σ _ hn
  unfold term at hn ⊢
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℚ) ≠ 0 := fun h₀ => hn (by rw [h₀, zero_mul])
  have ht : (∏ i, A (σ i) i) ≠ 0 := fun h₀ => hn (by rw [h₀, mul_zero])
  have hsign : 0 ≤ padicValRat p ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    rw [padicValRat.of_int]
    exact Int.ofNat_nonneg _
  have hx (i : Fin k) := h (σ i) i (Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ _))
  have hleft : Function.Injective (fun i => (c (σ i), u (σ i))) := hu.comp σ.injective
  have hright : Function.Injective (fun i => (c (σ i), v i)) := by
    intro i j hij
    apply hv
    change (d i,v i) = (d j,v j)
    rw [← (hx i).1, ← (hx j).1]
    exact hij
  obtain ⟨m, hm, hb⟩ := fiber_order (fun i => c (σ i)) (fun i => u (σ i)) v w hleft hright
  rw [padicValRat.mul hs ht, val_prod_eq (p := p) Finset.univ (fun i => A (σ i) i) ht]
  exact ((hl m hm).trans hb).trans ((Finset.sum_le_sum (fun i _ => (hx i).2)).trans
    (le_add_of_nonneg_left hsign))

end UniformOddZeta
