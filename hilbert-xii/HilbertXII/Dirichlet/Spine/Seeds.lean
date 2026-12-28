import HilbertXII.Dirichlet.Spine.Projection

/-! BX106. Reduce the input span to multiplication of S-unit classes and
a base-field spanning test on the cyclotomic coefficients. -/
noncomputable section
namespace HilbertXII.Dirichlet

section
variable {E P I : Type*} [Field E] [Field P] [Algebra E P]

theorem radical_span (u : I → P) (hgen : Algebra.adjoin E (Set.range u) = ⊤)
    (hone : ∃ i, ∃ c : E, c • u i = 1)
    (hprod : ∀ i j, ∃ k, ∃ c : E, u i * u j = c • u k) :
    Submodule.span E (Set.range u) = ⊤ := by
  let S := Submodule.span E (Set.range u)
  have hmem (i) : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hr (i) (y : P) (hy : y ∈ S) : u i * y ∈ S := by
    change y ∈ Submodule.span E (Set.range u) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        obtain ⟨k, c, he⟩ := hprod i j
        rw [he]
        exact S.smul_mem c (hmem k)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact S.smul_mem c ha
  have hm (x y : P) (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    change x ∈ Submodule.span E (Set.range u) at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hr i y hy
    | zero => rw [zero_mul]; exact S.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact S.smul_mem c ha
  have h1 : (1 : P) ∈ S := by
    obtain ⟨i, c, he⟩ := hone
    exact he ▸ S.smul_mem c (hmem i)
  apply top_unique
  intro x htop
  clear htop
  have hx : x ∈ Algebra.adjoin E (Set.range u) := by rw [hgen]; trivial
  change x ∈ S
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Submodule.subset_span hy
  | algebraMap a =>
      simpa only [Algebra.smul_def, mul_one] using S.smul_mem a h1
  | add a b _ _ ha hb => exact S.add_mem ha hb
  | mul a b _ _ ha hb => exact hm a b ha hb

end

variable {K E P I J : Type*} [Field K] [Field E] [Field P]
  [Algebra K E] [Algebra E P] [Algebra K P] [IsScalarTower K E P]

/-- The order of the finite list, repetitions and additional seeds are immaterial. -/
theorem seed_span {l : ℕ} (a : Fin l → P) (u : I → P) (c : I → J → E)
    (hu : Submodule.span E (Set.range u) = ⊤)
    (hc : ∀ i, Submodule.span K (Set.range (c i)) = ⊤)
    (hlist : ∀ i j, ∃ r, a r = c i j • u i) :
    Submodule.span K (Set.range a) = ⊤ := by
  let S := Submodule.span K (Set.range a)
  have hall (i : I) (t : E) : t • u i ∈ S := by
    have ht : t ∈ Submodule.span K (Set.range (c i)) := by rw [hc i]; trivial
    induction ht using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact Submodule.subset_span (hlist i j)
    | zero => rw [zero_smul]; exact S.zero_mem
    | add a b _ _ ha hb => rw [add_smul]; exact S.add_mem ha hb
    | smul d a _ ha => rw [smul_assoc]; exact S.smul_mem d ha
  apply top_unique
  intro x htop
  clear htop
  have hx : x ∈ Submodule.span E (Set.range u) := by rw [hu]; trivial
  suffices hh : ∀ t : E, t • x ∈ S by simpa only [one_smul] using hh 1
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hall i
  | zero => intro t; rw [smul_zero]; exact S.zero_mem
  | add a b _ _ ha hb => intro t; rw [smul_add]; exact S.add_mem (ha t) (hb t)
  | smul d a _ ha => intro t; rw [smul_smul]; exact ha _

end HilbertXII.Dirichlet
end
