import TheEndOfRH.GL2PairingData.Spine.Products
import TheEndOfRH.GL2PairingData.Spine.Signs

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

/-! The representation classes are abstract data. The four cuspidality
predicates attach to the chosen lifts, independent of all series. -/
variable {V : Type*} {d : ℕ} {R : Places V} {S : Signs V d}
  {x y : V × ℕ → ℝ} {s : Prop}

structure Lifts (A B : Type*) where
  adjL : A
  adjR : A
  symL : B
  symR : B
  cusp3 : A → Prop
  cusp5 : B → Prop

variable {A : Type*} {B : Type*} {L : Lifts A B}

def Lifts.Eligible (L : Lifts A B) : Prop :=
  (L.cusp3 L.adjL ∧ L.cusp5 L.symL) ∧ (L.cusp3 L.adjR ∧ L.cusp5 L.symR) ∧
    L.adjL ≠ L.adjR

def Lifts.Same (L : Lifts A B) : Prop := L.symL = L.symR

def Exceptional (S : Signs V d) (t : V × ℕ → ℝ) : Prop :=
  (∃ c : Finset (Fin d), c.Nonempty ∧ ∀ i, S.twist c i = -1 → t i = 0) ∨
    (∀ v, t (v,0) = 0 ∨ t (v,0) = 1 ∨ t (v,0) = 2 ∨ t (v,0) = 4)

structure Comparison (S : Signs V d) (x y : V × ℕ → ℝ) (L : Lifts A B) : Prop where
  adjoint : L.adjL = L.adjR → x = y
  fourths : L.Same → ∀ i, fourth (x i) = fourth (y i)
  left : ¬ (L.cusp3 L.adjL ∧ L.cusp5 L.symL) → Exceptional S x
  right : ¬ (L.cusp3 L.adjR ∧ L.cusp5 L.symR) → Exceptional S y

/-- Only primitive signed factors occur. No limit of any Hecke moment
or of any mismatch count occurs in this input. -/
structure EulerInputs (R : Places V) (S : Signs V d) (x y : V × ℕ → ℝ) (L : Lifts A B) where
  smoothing : SmoothingInput
  quadratic : ∀ c : Finset (Fin d), c.Nonempty →
    DistinctFactors R (fun _ => 1) (S.twist c)
  base : L.Eligible → Products R x y L.Same
  twists : L.Eligible → ∀ c : Finset (Fin d), c.Nonempty → ∀ i j : Label,
    DistinctFactors R (row x y i) (fun a => S.twist c a * row x y j a)

theorem EulerInputs.quadratic_zero (E : EulerInputs R S x y L)
    (c : Finset (Fin d)) (hc : c.Nonempty) : Moment R.mean (S.twist c) 0 := by
  apply ((E.quadratic c hc).orthogonal (BX04 E.smoothing)).changeRow
  · intro i
    exact one_mul _
  · rfl

theorem construct (F : Comparison S x y L) (E : EulerInputs R S x y L)
    (he : L.Eligible) (hs : s ↔ L.Same) : PD R x y s := by
  rw [propext hs]
  exact ⟨assemble (BX04 E.smoothing) (E.base he) F.fourths⟩

theorem BX07 (E : EulerInputs R S x y L) (he : L.Eligible)
    (G : GramAt R.mean x y s) (p : Pattern d) :
    GramAt (S.restrictMean p R.mean) x y s := by
  apply S.gram p G
  intro c hc i j
  apply ((E.twists he c hc i j).orthogonal (BX04 E.smoothing)).changeRow
  · intro a
    ring
  · rfl

theorem flag_unique {s' : Prop} (G : GramAt R.mean x y s)
    (G' : GramAt R.mean x y s') : s ↔ s' := by
  have eq : target s .w .z = target s' .w .z :=
    tendsto_nhds_unique (G .w .z) (G' .w .z)
  by_cases a : s <;> by_cases b : s' <;> simp [target,coincide,a,b] at eq ⊢

end GL2PairingData
end
