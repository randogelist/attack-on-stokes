import OddZeta.Uniform10r3.Spine.BlockOrder
import OddZeta.Uniform10r3.Spine.IntegerBasis
import OddZeta.Uniform10r3.Spine.ClassBounds

/-! A rational matrix that factors through class blocks with integral
left and right matrices inherits the local bound for some allocation
of the k indices among classes. Both basis matrices may be rectangular. -/
noncomputable section
namespace UniformOddZeta

variable {k p n : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

def BlockEntries (p : ℕ) (w : ι → ℤ)
    (H : Matrix (ι × Fin n) (ι × Fin n) ℚ) : Prop :=
  ∀ i j, H i j ≠ 0 → i.1 = j.1 ∧
    w i.1 + 1 + (i.2.val : ℤ) + (j.2.val : ℤ) ≤ padicValRat p (H i j)

def BlockForm (p : ℕ) (w : ι → ℤ) (A : Matrix (Fin k) (Fin k) ℚ) : Prop :=
  ∃ (n : ℕ) (P : Matrix (Fin k) (ι × Fin n) ℤ)
    (H : Matrix (ι × Fin n) (ι × Fin n) ℚ) (Q : Matrix (ι × Fin n) (Fin k) ℤ),
    A = P.map (fun x => (x:ℚ)) * H * Q.map (fun x => (x:ℚ)) ∧ BlockEntries p w H

private theorem index_injective (f : Fin k → ι × Fin n) (hf : Function.Injective f) :
    Function.Injective (fun i => ((f i).1, (f i).2.val)) := by
  intro i j h
  apply hf
  have h₁ := congrArg (fun z : ι × ℕ => z.1) h
  have h₂ := congrArg (fun z : ι × ℕ => z.2) h
  exact Prod.ext h₁ (Fin.ext h₂)

theorem block_allocation (A : Matrix (Fin k) (Fin k) ℚ) (w : ι → ℤ)
    (h : BlockForm p w A) (ha : A.det ≠ 0) :
    ∃ m : ι → ℕ, (∑ a, m a) = k ∧
      (∑ a, ((m a:ℤ)^2 + (m a:ℤ)*w a)) ≤ padicValRat p A.det := by
  obtain ⟨n,P,H,Q,rfl,hw⟩ := h
  let L := padicValRat p (P.map (fun x => (x:ℚ)) * H * Q.map (fun x => (x:ℚ))).det + 1
  by_contra! hbad
  have hl : ClassLower k w L := by
    intro m hm
    exact Int.add_one_le_of_lt (hbad m hm)
  have he : L ≤ padicValRat p (P.map (fun x => (x:ℚ)) * H * Q.map (fun x => (x:ℚ))).det := by
    refine integer_basis_right Q (P.map (fun x => (x:ℚ)) * H) L ?_ ha
    intro g hg hdet
    refine integer_basis_left P (H.submatrix id g) L ?_ hdet
    intro f hf hfdet
    exact block_order (H.submatrix f g) (fun i => (f i).1) (fun j => (g j).1)
      (fun i => (f i).2.val) (fun j => (g j).2.val) w L hl
      (index_injective f hf) (index_injective g hg) (fun i j => hw (f i) (g j)) hfdet
  unfold L at he
  omega

theorem block_variance (A : Matrix (Fin k) (Fin k) ℚ) (w : ι → ℤ)
    (h : BlockForm p w A) (ha : A.det ≠ 0) (μ v : ℝ)
    (hμ : (Fintype.card ι:ℝ) * μ = k)
    (hv : (∑ a, (w a:ℝ)) = (Fintype.card ι:ℝ) * v) :
    (k:ℝ) * μ + (k:ℝ) * v - (1:ℝ)/4 * (∑ a, ((w a:ℝ)-v)^2) ≤
      (padicValRat p A.det:ℝ) := by
  obtain ⟨m,hm,ho⟩ := block_allocation A w h ha
  have ht := class_variance Finset.univ (fun i => (m i:ℝ)) (fun i => (w i:ℝ))
    1 k μ v (by exact_mod_cast hm) (by rwa [Finset.card_univ]) (by rwa [Finset.card_univ])
  simp only [one_mul, one_pow] at ht
  have he : (∑ a, ((m a:ℝ)^2 + (m a:ℝ)*(w a:ℝ))) ≤ (padicValRat p A.det:ℝ) := by
    exact_mod_cast ho
  exact ht.trans (by simpa only [mul_comm] using he)

#print axioms UniformOddZeta.block_allocation
#print axioms UniformOddZeta.block_variance
end UniformOddZeta
