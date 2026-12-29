import SCBConservation.Spine.FinitePart
import SCBConservation.Spine.SetTheory

/-!
The uniform finite-experiment statement as an actual formula.
Indices 0,1,2 name b−1, K−1 and c in that order. Quantifying over
every Ackermann code represents every positive b,K and every c ≥ 0.
The model-theoretic transfer never decodes these as external naturals.
-/
set_option autoImplicit false
namespace SCBConservation

structure Test where
  check : F
  params : ∀ i, F.free i check → i = 0 ∨ i = 1 ∨ i = 2

namespace Test
def body (D : Test) : F := F.ex 0 (.all 1 (.ex 2 D.check))
def statement (D : Test) : F := HF.sentence D.body

theorem free_conj {p q : F} {i : ℕ} (h : F.free i (p.conj q)) :
    F.free i p ∨ F.free i q := by
  simp only [F.conj, F.neg, F.free, or_false] at h
  exact h

private theorem free_ex {p : F} {i j : ℕ} (h : F.free i (F.ex j p)) :
    i ≠ j ∧ F.free i p := by
  simp only [F.ex, F.neg, F.free, or_false] at h
  exact h

theorem closed (D : Test) : D.body.Closed := by
  intro i hi
  unfold body at hi
  have hb := free_ex hi
  have hk : i ≠ 1 ∧ F.free i (F.ex 2 D.check) := hb.2
  have hc := free_ex hk.2
  rcases D.params i hc.2 with hi0 | hi1 | hi2
  · exact hb.1 hi0
  · exact hk.1 hi1
  · exact hc.1 hi2

end Test

/-- A representation may use any closed sentence on the internal HF
domain. This includes both the experiment and the finite-rejection codes. -/
structure Representation (s : F) where
  closed : s.Closed
  arithmetic : F
  noParams : arithmetic.Closed
  identifies : Entails ZFC (s.bi (HF.sentence arithmetic))

end SCBConservation
