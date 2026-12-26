import EmporerAllDimensions.Spine.RapidRows

/-!
A concrete decomposition argument for s. On every row split off the same
complemented copy of E. Move those copies one row to the left, while leaving
the complementary summands in place. The first copy of E is then free.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.RapidAbsorption

open AttackOnStokes.Bridges.DomainFrechetIsomorphism RapidRows

attribute [local instance] rapidTopology rapidGroup

private theorem wpos (m i : ℕ) : 0 ≤ rapidWeight m i := by
  unfold rapidWeight
  positivity

private theorem mass_zero (k : ℕ) : mass k 0 = 0 := by
  simpa only [zero_smul, norm_zero, zero_mul] using mass_smul k 0 (0 : rapidSpace)

private theorem shift_control (P : rapidSpace →L[ℝ] rapidSpace)
    (f : ℕ → ℕ) (h : ∀ i, 1+i ≤ 2*(1+f i)) (skip : ℕ) :
    Controlled (fun i => if i < skip then 0 else P.comp (row (f i))) := by
  intro m k
  obtain ⟨l,C,hC,hP⟩ := finite_loss P k
  refine ⟨m+l,2^m*C,fun x i => ?_⟩
  by_cases hi : i < skip
  · simp only [if_pos hi]
    change rapidWeight m i * mass k 0 ≤ _
    rw [mass_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hC) (mass_nn _ _)
  · simp only [if_neg hi, ContinuousLinearMap.comp_apply]
    have hw : rapidWeight m i ≤ 2^m * rapidWeight m (f i) := by
      unfold rapidWeight
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h i) _
    calc
      _ ≤ (2^m * rapidWeight m (f i)) * (C * mass l (row (f i) x)) :=
        mul_le_mul hw (hP _) (mass_nn _ _) (mul_nonneg (by positivity) (wpos _ _))
      _ = 2^m * C * (rapidWeight m (f i) * mass l (row (f i) x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (row_bound _ _ _ _)
        (mul_nonneg (by positivity) hC)

private def current (P : rapidSpace →L[ℝ] rapidSpace) :=
  build _ (shift_control P id (by intro i; simp only [id_eq]; omega) 0)

private def nextRow (P : rapidSpace →L[ℝ] rapidSpace) :=
  build _ (shift_control P (fun i => i+1) (by intro i; omega) 0)

private def previous (P : rapidSpace →L[ℝ] rapidSpace) :=
  build _ (shift_control P (fun i => i-1) (by intro i; omega) 1)

private theorem put_control :
    Controlled (fun i => if i = 0 then ContinuousLinearMap.id ℝ rapidSpace else 0) := by
  intro m k
  refine ⟨k,1,fun x i => ?_⟩
  by_cases hi : i = 0
  · subst i
    simp [rapidWeight]
  · simpa [hi, mass_zero] using mass_nn k x

private def put : rapidSpace →L[ℝ] rapidSpace :=
  build _ put_control

private theorem row_put (x : rapidSpace) (i : ℕ) :
    row i (put x) = if i = 0 then x else 0 := by
  unfold put
  refine (row_build _ put_control x i).trans ?_
  by_cases hi : i = 0 <;> simp [hi]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  (j : E →L[ℝ] rapidSpace) (r : rapidSpace →L[ℝ] E)

private def send : rapidSpace →L[ℝ] E × rapidSpace :=
  (r.comp (row 0)).prod (ContinuousLinearMap.id ℝ rapidSpace -
    current (j.comp r) + nextRow (j.comp r))

private def restore : E × rapidSpace →L[ℝ] rapidSpace :=
  (put.comp j).coprod (ContinuousLinearMap.id ℝ rapidSpace -
    current (j.comp r) + previous (j.comp r))

private theorem first (x : rapidSpace) : (send j r x).1 = r (row 0 x) := rfl

private theorem send_row (x : rapidSpace) (n : ℕ) :
    row n (send j r x).2 =
    row n x - j (r (row n x)) + j (r (row (n+1) x)) := by
  change row n (x - current (j.comp r) x + nextRow (j.comp r) x) = _
  rw [map_add, map_sub]
  simp [current, nextRow]

private theorem restore_zero (p : E × rapidSpace) :
    row 0 (restore j r p) = j p.1 + (row 0 p.2 - j (r (row 0 p.2))) := by
  change row 0 (put (j p.1) + (p.2 - current (j.comp r) p.2 + previous (j.comp r) p.2)) = _
  rw [map_add, map_add, map_sub]
  simp [row_put, current, previous]

private theorem restore_succ (p : E × rapidSpace) (n : ℕ) :
    row (n+1) (restore j r p) =
      row (n+1) p.2 - j (r (row (n+1) p.2)) + j (r (row n p.2)) := by
  change row (n+1) (put (j p.1) + (p.2 - current (j.comp r) p.2 +
    previous (j.comp r) p.2)) = _
  rw [map_add, map_add, map_sub]
  simp [row_put, current, previous]

variable (h : ∀ e, r (j e) = e)

include h in
private theorem restore_send : Function.LeftInverse (restore j r) (send j r) := by
  intro x
  apply rows_ext
  intro n
  cases n with
  | zero =>
    rw [restore_zero, first, send_row]
    simp only [map_add, map_sub, h, sub_self, zero_add] <;> abel
  | succ n =>
    rw [restore_succ, send_row, send_row]
    simp only [map_add, map_sub, h, sub_self, zero_add] <;> abel

include h in
private theorem send_restore : Function.RightInverse (restore j r) (send j r) := by
  intro p
  apply Prod.ext
  · rw [first, restore_zero, map_add, map_sub, h, h, sub_self, add_zero]
  · apply rows_ext
    intro n
    rw [send_row, restore_succ]
    cases n with
    | zero =>
      rw [restore_zero]
      simp only [map_add, map_sub, h, sub_self, add_zero, zero_add] <;> abel
    | succ n =>
      rw [restore_succ]
      simp only [map_add, map_sub, h, sub_self, zero_add] <;> abel

/-- Every space with a continuous linear section into s is absorbed by s. -/
def absorb (h : ∀ e, r (j e) = e) : rapidSpace ≃L[ℝ] E × rapidSpace :=
  ContinuousLinearEquiv.equivOfInverse (send j r) (restore j r)
    (restore_send j r h) (send_restore j r h)

section Reverse
variable [IsTopologicalAddGroup E]

/-- Splitting a continuous linear retraction onto s. -/
def splitEquiv (q : E →L[ℝ] rapidSpace) (a : rapidSpace →L[ℝ] E) (ha : ∀ z, q (a z) = z) :
    E ≃L[ℝ] q.ker × rapidSpace := by
  exact (ContinuousLinearEquiv.equivOfRightInverse q a ha).trans
    (ContinuousLinearEquiv.prodComm ℝ rapidSpace q.ker)

/-- The two retractions need not be inverses, and no basis of E is assumed. -/
def of_retractions (j : E →L[ℝ] rapidSpace) (r : rapidSpace →L[ℝ] E)
    (hj : ∀ e, r (j e) = e)
    (q : E →L[ℝ] rapidSpace) (a : rapidSpace →L[ℝ] E) (ha : ∀ z, q (a z) = z) :
    E ≃L[ℝ] rapidSpace := by
  let e := splitEquiv q a ha
  let twice := (ContinuousLinearEquiv.finTwoArrow ℝ rapidSpace).symm.trans
    (RapidProduct.equiv 2)
  let absorbS : (E × rapidSpace) ≃L[ℝ] E :=
    (e.prodCongr (ContinuousLinearEquiv.refl ℝ rapidSpace)).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ q.ker rapidSpace rapidSpace).trans
        (((ContinuousLinearEquiv.refl ℝ q.ker).prodCongr twice).trans e.symm))
  exact absorbS.symm.trans (absorb j r hj).symm

end Reverse
end EmporerAllDimensions.RapidAbsorption
end
