import SO3Transfer.Spine.Compact

/-! Products of matrix entries span a dense complex star algebra. -/
namespace SO3Transfer
set_option autoImplicit false
noncomputable section

def wordMap {d : ℕ} (a : Word d) : C(Rot, ℂ) :=
  ⟨fun g => monomial a (coords g), by
    unfold monomial
    exact continuous_finsetProd _ (fun n _ => coords_continuous (a n).1 (a n).2)⟩

theorem wordMap_apply {d : ℕ} (a : Word d) (g : Rot) :
    wordMap a g = monomial a (coords g) := rfl

theorem wordMap_star {d : ℕ} (a : Word d) : star (wordMap a) = wordMap a := by
  apply ContinuousMap.ext
  intro g
  simp only [ContinuousMap.star_apply, wordMap_apply, monomial, star_prod, coords_star]

def words : Set C(Rot, ℂ) := {F | ∃ d : ℕ, ∃ a : Word d, F = wordMap a}

abbrev wordSpan := Submodule.span ℂ words

theorem wordMap_mem {d : ℕ} (a : Word d) : wordMap a ∈ wordSpan :=
  Submodule.subset_span (show wordMap a ∈ words from ⟨d, a, rfl⟩)

private theorem word_one : (1 : C(Rot, ℂ)) ∈ wordSpan := by
  let a : Word 0 := fun _ => (0, 0)
  have he : wordMap a = 1 := ContinuousMap.ext (fun g => monomial_zero a (coords g))
  rw [← he]
  exact wordMap_mem a

private theorem word_mul {f g : C(Rot, ℂ)} (hf : f ∈ wordSpan) (hg : g ∈ wordSpan) :
    f * g ∈ wordSpan := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨d, a, rfl⟩ := hf
    obtain ⟨e, b, rfl⟩ := hg
    have h : wordMap (Fin.append a b) = wordMap a * wordMap b :=
      ContinuousMap.ext (fun x => monomial_append a b (coords x))
    rw [← h]
    exact wordMap_mem _
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ hx hy => rw [add_mul]; exact wordSpan.add_mem hx hy
  | add_right x y z _ _ _ hy hz => rw [mul_add]; exact wordSpan.add_mem hy hz
  | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact wordSpan.smul_mem r h
  | smul_right r x y _ _ h => rw [mul_smul_comm]; exact wordSpan.smul_mem r h

private theorem word_star {f : C(Rot, ℂ)} (hf : f ∈ wordSpan) : star f ∈ wordSpan := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, a, rfl⟩ := hx
    rw [wordMap_star]
    exact wordMap_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact wordSpan.add_mem hx hy
  | smul r x _ h => rw [star_smul]; exact wordSpan.smul_mem _ h

def wordAlgebra : StarSubalgebra ℂ C(Rot, ℂ) where
  carrier := ↑wordSpan
  one_mem' := word_one
  zero_mem' := wordSpan.zero_mem
  add_mem' := fun hx hy => wordSpan.add_mem hx hy
  mul_mem' := fun hx hy => word_mul hx hy
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact wordSpan.smul_mem r word_one
  star_mem' := fun hx => word_star hx

theorem wordAlgebra_separates : wordAlgebra.SeparatesPoints := by
  intro x y hxy
  have hex : ∃ i j : Axis, coords x i j ≠ coords y i j := by
    by_contra! h
    exact hxy (coords_injective (funext fun i => funext fun j => h i j))
  obtain ⟨i, j, hij⟩ := hex
  let a : Word 1 := fun _ => (i, j)
  refine ⟨_, ⟨wordMap a, wordMap_mem a, rfl⟩, ?_⟩
  change monomial a (coords x) ≠ monomial a (coords y)
  rw [show monomial a (coords x) = coords x i j from monomial_one i j _,
      show monomial a (coords y) = coords y i j from monomial_one i j _]
  exact hij

theorem wordSpan_dense : closure (wordSpan : Set C(Rot, ℂ)) = Set.univ := by
  change closure (wordAlgebra : Set C(Rot, ℂ)) = Set.univ
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    wordAlgebra wordAlgebra_separates
  exact congrArg (fun A : StarSubalgebra ℂ C(Rot, ℂ) => (A : Set C(Rot, ℂ))) h

end
end SO3Transfer
