import KTheta6N.Spine.ActualDeficit

/-!
Exact nonlinear interpolation and monotone binary event estimates for the
actual deficit. This candidate keeps strict and weak cut conventions and
includes the interaction term needed when jumps coincide. It does not yet
supply the full deficit mesh comparison, certificate semantics or prime
limit. No Lean compiler has been run.
-/

open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
namespace KTheta.ActualDeficit
noncomputable section

/-- Any function on integer arguments has this exact interpolation on a
pair of binary inputs. The interaction term is essential when both events
occur, especially for coincident cuts with different endpoint conventions. -/
theorem binary_interpolation (F : ℤ → ℝ) (z a b A B : ℤ)
    (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) :
    F (z+a*A+b*B) = F z + (F (z+a)-F z)*(A:ℝ) +
      (F (z+b)-F z)*(B:ℝ) +
      (F (z+a+b)-F (z+a)-F (z+b)+F z)*(A:ℝ)*(B:ℝ) := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp <;> ring

/-- Real form of the signed-residue count's binary threshold event. -/
def realCountEvent (x u : ℝ) : ℝ :=
  if fracCoord x ≤ 1/2 then RateScaledMesh.step (fracCoord x) u
  else RateScaledMesh.stepClosed (1-fracCoord x) u

theorem real_count_event_eq_cast (x u : ℝ) :
    realCountEvent x u = (countEvent x u : ℝ) := by
  unfold realCountEvent countEvent RateScaledMesh.step RateScaledMesh.stepClosed
  split_ifs <;> norm_num

theorem count_event_binary (x u : ℝ) : countEvent x u = 0 ∨ countEvent x u = 1 := by
  unfold countEvent
  split_ifs <;> simp

theorem real_count_event_nonneg (x u : ℝ) : 0 ≤ realCountEvent x u := by
  unfold realCountEvent RateScaledMesh.step RateScaledMesh.stepClosed
  split_ifs <;> norm_num

theorem real_count_event_le_one (x u : ℝ) : realCountEvent x u ≤ 1 := by
  unfold realCountEvent RateScaledMesh.step RateScaledMesh.stepClosed
  split_ifs <;> norm_num

theorem real_count_event_monotone (x : ℝ) : Monotone (realCountEvent x) := by
  intro a b hab
  by_cases h : fracCoord x ≤ 1/2
  · simp only [realCountEvent, if_pos h]
    exact RateScaledMesh.step_monotone _ hab
  · simp only [realCountEvent, if_neg h]
    exact RateScaledMesh.stepClosed_monotone _ hab

/-- Even if two strict/weak cuts coincide, their product is monotone and
remains between zero and one. -/
theorem real_count_event_product_monotone (x y : ℝ) :
    Monotone (fun u : ℝ => realCountEvent x u * realCountEvent y u) := by
  intro a b hab
  have ha := real_count_event_monotone x hab
  have hb := real_count_event_monotone y hab
  have hxa := real_count_event_nonneg x a
  have hya := real_count_event_nonneg y a
  have hxb := real_count_event_nonneg x b
  have hyb := real_count_event_nonneg y b
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hyb,
    mul_nonneg hxa (sub_nonneg.mpr hb)]

/-- A monotone function taking values in [0,1] has at most unit scaled
mesh error. -/
theorem monotone_unit_mesh_error (f : ℝ → ℝ) (p m : ℕ) (hp : 0 < p)
    (hf : Monotone f) (h0 : ∀ u, 0 ≤ f u) (h1 : ∀ u, f u ≤ 1) :
    |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), f u) -
      ∑ j ∈ Finset.range m, f ((j:ℝ)/(p:ℝ))| ≤ 1 := by
  have h := RateScaledMesh.monotone_scaled_mesh_error f p m hp (hf.monotoneOn _)
  apply abs_le.mpr
  constructor
  · linarith [h.1]
  · linarith [h.2, h0 0, h1 ((m:ℝ)/(p:ℝ))]

theorem event_mesh_error (x : ℝ) (p m : ℕ) (hp : 0 < p) :
    |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), realCountEvent x u) -
      ∑ j ∈ Finset.range m, realCountEvent x ((j:ℝ)/(p:ℝ))| ≤ 1 :=
  monotone_unit_mesh_error _ p m hp (real_count_event_monotone x)
    (real_count_event_nonneg x) (real_count_event_le_one x)

theorem event_product_mesh_error (x y : ℝ) (p m : ℕ) (hp : 0 < p) :
    |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
        realCountEvent x u * realCountEvent y u) -
      ∑ j ∈ Finset.range m,
        realCountEvent x ((j:ℝ)/(p:ℝ)) * realCountEvent y ((j:ℝ)/(p:ℝ))| ≤ 1 := by
  apply monotone_unit_mesh_error _ p m hp (real_count_event_product_monotone x y)
  · intro u
    exact mul_nonneg (real_count_event_nonneg x u) (real_count_event_nonneg y u)
  · intro u
    have ha := real_count_event_le_one x u
    have hb := real_count_event_le_one y u
    have ha0 := real_count_event_nonneg x u
    have hb0 := real_count_event_nonneg y u
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb0]

/-- The actual nonlinear deficit is a constant plus two binary events and
one interaction event throughout [0,1/2). This exact pointwise identity
is the bridge to the independently proved mesh estimates above. -/
theorem ordinary_deficit_event_interpolation (x u : ℝ)
    (hu0 : 0 ≤ u) (hu : u < 1/2) :
    let z := baseOffset x
    let a := -5*countDirection x
    let b := countDirection (8*x)
    let F : ℤ → ℝ := fun d => (NextProof.Rate.progressionDeficit d : ℝ)
    (NextProof.Rate.ordinaryDeficit x u : ℝ) =
      F z + (F (z+a)-F z)*realCountEvent x u +
        (F (z+b)-F z)*realCountEvent (8*x) u +
        (F (z+a+b)-F (z+a)-F (z+b)+F z)*
          realCountEvent x u*realCountEvent (8*x) u := by
  dsimp only
  rw [ordinary_deficit_two_events x u hu0 hu]
  simp only [real_count_event_eq_cast]
  have h := binary_interpolation
    (fun d : ℤ => (NextProof.Rate.progressionDeficit d : ℝ))
    (baseOffset x) (-5*countDirection x) (countDirection (8*x))
    (countEvent x u) (countEvent (8*x) u)
    (count_event_binary x u) (count_event_binary (8*x) u)
  simpa only [sub_eq_add_neg, mul_assoc, neg_mul] using h

end
end KTheta.ActualDeficit
