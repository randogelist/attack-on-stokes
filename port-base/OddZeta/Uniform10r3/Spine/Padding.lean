import OddZeta.Uniform10r3.Spine.Rank

/-! Padding a nontrivial space of relations at either end gains a dimension.
If every shifted relation ended in the image of the right padding map,
descending through the coordinates would force the entire space to vanish. -/
noncomputable section
namespace UniformOddZeta

def tailPad (b : ℕ) : (Fin (b + 1) → ℝ) →ₗ[ℝ] (Fin (b + 2) → ℝ) where
  toFun x := Fin.snoc x (0 : ℝ)
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  map_smul' c x := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

@[simp] theorem tailPad_last (b : ℕ) (x : Fin (b + 1) → ℝ) :
    tailPad b x (Fin.last (b + 1)) = 0 := by simp [tailPad]

@[simp] theorem tailPad_castSucc (b : ℕ) (x : Fin (b + 1) → ℝ) (i : Fin (b + 1)) :
    tailPad b x i.castSucc = x i := by simp [tailPad]

theorem tailPad_injective (b : ℕ) : Function.Injective (tailPad b) := by
  intro x y he
  funext i
  have h := congrFun he i.castSucc
  simpa only [tailPad_castSucc] using h

theorem kernel_growth (b : ℕ) (K : Submodule ℝ (Fin (b + 1) → ℝ))
    (L : Submodule ℝ (Fin (b + 2) → ℝ)) (hK : 0 < Module.finrank ℝ K)
    (hp : ∀ x ∈ K, tailPad b x ∈ L)
    (hs : ∀ x ∈ K, (Fin.cons (0 : ℝ) x : Fin (b + 2) → ℝ) ∈ L) :
    Module.finrank ℝ K < Module.finrank ℝ L := by
  have hm : K.map (tailPad b) ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    exact hp x hx
  rw [(Submodule.equivMapOfInjective (tailPad b) (tailPad_injective b) K).finrank_eq]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge hm ?_
  intro hrev
  have hv (d : ℕ) : ∀ i : Fin (b + 1), i.val + d = b → ∀ x ∈ K, x i = 0 := by
    induction d with
    | zero =>
      intro i hi x hx
      obtain ⟨y, _, he⟩ := hrev (hs x hx)
      have hh := congrFun he i.succ
      rw [Fin.cons_succ, show i.succ = Fin.last (b + 1) from Fin.ext (by
        simp only [Fin.val_succ, Fin.val_last]; omega), tailPad_last] at hh
      exact hh.symm
    | succ d ih =>
      intro i hi x hx
      obtain ⟨y, hy, he⟩ := hrev (hs x hx)
      let j : Fin (b + 1) := ⟨i.val + 1, by omega⟩
      have hh := congrFun he i.succ
      rw [Fin.cons_succ, show i.succ = j.castSucc from Fin.ext rfl, tailPad_castSucc] at hh
      exact hh.symm.trans (ih j (by change i.val + 1 + d = b; omega) y hy)
  have hz : K = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    funext i
    exact hv (b - i.val) i (by omega) x hx
  rw [hz] at hK
  simp at hK

end UniformOddZeta
