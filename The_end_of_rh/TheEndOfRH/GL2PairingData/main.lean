import TheEndOfRH.GL2PairingData.Spine.Hecke

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

open GL2Mismatch (Pair Good)
open GrandRHGL12.Arithmetic GL2Improvement.Native
universe u
variable {K : Type u} [Field K] [NumberField K]

variable {A : Type*} {B : Type*} {d : ℕ} (D : Pair K) {S : Signs (Good D.S) d}
  {L : Lifts A B} {s : Prop}

/-- Exact native record for the given Hecke systems. -/
abbrev NativePD (s : Prop) :=
  Nonempty (PairingData (x D) (y D) (places D).mean s)

/-- The forward construction needs no classification or twists. Supply only the untwisted factors and agreement. -/
theorem GL2_NATIVE_PAIRING_BUILD (sm : SmoothingInput)
    (P : Products (places D) (x D) (y D) s)
    (matching : s → ∀ i, fourth (x D i) = fourth (y D i)) :
    NativePD D s :=
  ⟨assemble (BX04 sm) P matching⟩

theorem GL2_NATIVE_PAIRING_IFF (F : Comparison S (x D) (y D) L)
    (E : EulerInputs (places D) S (x D) (y D) L) :
    NativePD D s ↔ L.Eligible ∧ (s ↔ L.Same) :=
  (BX06 F E (powerBound D) (native_left D) (native_right D)).1

theorem GL2_NATIVE_GRAM_IFF (F : Comparison S (x D) (y D) L)
    (E : EulerInputs (places D) S (x D) (y D) L) :
    GramAt (places D).mean (x D) (y D) s ↔ NativePD D s :=
  (BX06 F E (powerBound D) (native_left D) (native_right D)).2

theorem GL2_NATIVE_PAIRING_WITNESSES (F : Comparison S (x D) (y D) L)
    (E : EulerInputs (places D) S (x D) (y D) L) :
    (∃ flag : Prop, NativePD D flag) ↔ FiniteTests (places D) S (x D) (y D) :=
  BX08 F E (powerBound D) (native_left D) (native_right D)

theorem GL2_NATIVE_PAIRING_FIRST (F : Comparison S (x D) (y D) L)
    (E : EulerInputs (places D) S (x D) (y D) L) :
    NativePD D s ↔ FiniteTests (places D) S (x D) (y D) ∧ (s ↔ FirstAgree (x D) (y D)) :=
  tests_and_flag F E (powerBound D) (native_left D) (native_right D) (native_gap D)

/-- The previous native result now takes primitive Euler data in place
of an already assembled PairingData argument. -/
theorem GL2_NATIVE_NATURAL (sm : SmoothingInput)
    (P : Products (places D) (x D) (y D) s)
    (matching : s → ∀ i, fourth (x D i) = fourth (y D i))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    Conclusion atTop s
      ((places D).proportion k a b (disagreement D))
      ((places D).proportion k a b (direction D.left D.right D.S))
      ((places D).proportion k a b (direction D.right D.left D.S)) :=
  GL2Improvement.Native.natural D (assemble (BX04 sm) P matching) ha hab k

/-- At first powers disc and lead are exactly disagreement and direction
by the existing native mismatch_first and lead_first lemmas. -/
theorem GL2_NATIVE_SIGN_CLASS (F : Comparison S (x D) (y D) L)
    (E : EulerInputs (places D) S (x D) (y D) L)
    (tests : FiniteTests (places D) S (x D) (y D))
    (p : Pattern d) (k : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Conclusion atTop (FirstAgree (x D) (y D))
      (relative (places D) S p k a b (disc (x D) (y D)))
      (relative (places D) S p k a b (lead (x D) (y D)))
      (relative (places D) S p k a b (lead (y D) (x D))) := by
  obtain ⟨data⟩ := (GL2_NATIVE_PAIRING_FIRST D F E (s := FirstAgree (x D) (y D))).mpr
    ⟨tests,Iff.rfl⟩
  exact BX09 E (tests.eligible F) (powerBound D) data.gram (traceLaws D data) p k ha hab

theorem GL2_NATIVE_J_CLASS (F : Comparison S (x D) (y D) L)
    (E : EulerInputs (places D) S (x D) (y D) L) (he : L.Eligible)
    (p : Pattern d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (1:ℝ)/6 ≤ liminf (relative (places D) S p true a b (fun i => hit (x D i))) atTop ∧
    (1:ℝ)/6 ≤ liminf (relative (places D) S p true a b (fun i => hit (y D i))) atTop := by
  have G := (construct F E he Iff.rfl).gram
  have H := BX07 E he G p
  have I := H.interval ha hab
  exact ⟨class_j p G H (powerBound D) ha hab (marginal_left I) (native_left D),
    class_j p G H (powerBound D) ha hab (marginal_right I) (native_right D)⟩

end GL2PairingData
end
