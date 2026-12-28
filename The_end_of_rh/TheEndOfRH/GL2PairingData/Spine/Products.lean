import TheEndOfRH.GL2PairingData.Spine.Origin
import TheEndOfRH.GL2PairingData.Spine.Tauberian

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

/-! The off-diagonal input represents a single mixed L-function.
Squared traces of sums, the doubled order, and vanishing of the
mixed boundary orders are consequences. -/
variable {V : Type*} {R : Places V} {f g x y : V × ℕ → ℝ} {s : Prop}

structure DistinctFactors (R : Places V) (f g : V × ℕ → ℝ) where
  left : Record R f 1
  right : Record R g 1
  cross : Mixed R f g

theorem single_regular (A : Record R f 1) (t : ℝ) (ht : t ≠ 0) : A.order t = 0 := by
  have h := (toSeries A).order_bound t ht
  change 4 * A.order t + A.order (2*t) ≤ 3 * 1 at h
  omega

theorem BX02 (D : DistinctFactors R f g) (t : ℝ) (ht : t ≠ 0) :
    D.cross.order t = 0 ∧ (pairRecord D.left D.right D.cross.regular).order t = 0 := by
  have h := (toSeries (pairRecord D.left D.right D.cross.regular)).order_bound t ht
  change 4 * (D.left.order t + D.right.order t + 2 * D.cross.order t) +
    (D.left.order (2*t) + D.right.order (2*t) + 2 * D.cross.order (2*t)) ≤ 3 * 2 at h
  change D.cross.order t = 0 ∧ D.left.order t + D.right.order t + 2 * D.cross.order t = 0
  have a := single_regular D.left t ht
  have b := single_regular D.right t ht
  omega

theorem DistinctFactors.orthogonal (D : DistinctFactors R f g)
    (wi : WienerIkehara) : Moment R.mean (fun i => f i * g i) 0 := by
  have h₁ := (toSeries D.left).mean wi (by decide) (single_regular D.left)
  have h₂ := (toSeries D.right).mean wi (by decide) (single_regular D.right)
  have hp := (toSeries (pairRecord D.left D.right D.cross.regular)).mean wi
    (by decide) (fun t ht => (BX02 D t ht).2)
  simp only [Nat.cast_one] at h₁ h₂
  have h := ((hp.sub h₁).sub h₂).div_const (2 : ℝ)
  rw [show (((2 : ℕ) : ℝ) - 1 - 1) / 2 = 0 by norm_num] at h
  exact h.congr' (Eventually.of_forall fun T => polarization (R.mean T) f g)

structure Products (R : Places V) (x y : V × ℕ → ℝ) (s : Prop) where
  diag : ∀ i, Record R (row x y i) 1
  off : ∀ i j, ¬coincide s i j → Mixed R (row x y i) (row x y j)

def PD (R : Places V) (x y : V × ℕ → ℝ) (s : Prop) : Prop :=
  Nonempty (PairingData x y R.mean s)

theorem BX01 (agree : s → ∀ i, fourth (x i) = fourth (y i)) :
    ∀ i j, coincide s i j → row x y i = row x y j := by
  rintro i j (rfl | ⟨hs, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩)
  · rfl
  · exact funext (agree hs)
  · exact funext (fun a => (agree hs a).symm)

def assemble (wi : WienerIkehara) (P : Products R x y s)
    (agree : s → ∀ i, fourth (x i) = fourth (y i)) :
    PairingData x y R.mean s where
  wi := wi
  agree := BX01 agree
  single i := toSeries (P.diag i)
  pair i j h := toSeries (pairRecord (P.diag i) (P.diag j) (P.off i j h).regular)
  mixed i j h t _ := ⟨(P.off i j h).order t, rfl⟩

theorem BX03 (P : Products R x y s) (i j : Label) (h : ¬coincide s i j) :
    ∃ B : SeriesFor R.mean (row x y i + row x y j) 2,
      ∀ t, B.order t = (P.diag i).order t + (P.diag j).order t + 2 * (P.off i j h).order t :=
  ⟨toSeries (pairRecord (P.diag i) (P.diag j) (P.off i j h).regular), fun _ => rfl⟩

theorem BX05 (sm : SmoothingInput) (P : Products R x y s)
    (agree : s → ∀ i, fourth (x i) = fourth (y i)) :
    PD R x y s ∧ GramAt R.mean x y s := by
  let A := assemble (BX04 sm) P agree
  exact ⟨⟨A⟩, A.gram⟩

theorem PD.gram (h : PD R x y s) : GramAt R.mean x y s := by
  obtain ⟨A⟩ := h
  exact A.gram

theorem not_PD_of_equal (e : x = y) : ¬ PD R x y s := by
  intro h
  have g := h.gram.square
  have h0 : Moment R.mean (fun i => (x i - y i)^2) 0 := by
    have z : (fun i => (x i - y i)^2) = 0 := by funext i; simp [e]
    unfold Moment
    rw [z]
    simp only [map_zero]
    exact tendsto_const_nhds
  have eq : (2:ℝ) = 0 := tendsto_nhds_unique g h0
  norm_num at eq

end GL2PairingData
end
