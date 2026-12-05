import AttackOnYM.GPTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! B05 follows by integrating the deficit over the escape event.
No new physical persistence hypothesis or custom axiom. Prepared source. -/
set_option autoImplicit false
open MeasureTheory

namespace AttackOnYM.GPEventAdmission

universe u v
variable {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : YMTransfer H} {X : Type v} [MeasurableSpace X]
  {d : ObstructedDatum} {W : FouriermanWitness d}
  {M : YMMarkovInterface Y X}

noncomputable section

theorem escapeReadout_of_jointLaw (A : GPEventAdmission W M) :
    A.EscapeReadout := by
  intro n hn
  let S := A.event n
  let V : Set (X × X) := S ×ˢ Sᶜ
  let R : Set (X × X) := S ×ˢ (Set.univ : Set X)
  let f : X × X → ℝ := fun z => 1 - A.observable n z.2
  let p := M.eventMass S
  let q := M.escapeMass S
  let b := ∫ z in R, f z ∂M.jointLaw
  have hp : 0 < p := A.event_pos n hn
  have hh : p ≤ 1 / 2 := A.event_half n hn
  have hp1 : 0 < 1 - p := by linarith
  have he : 0 < A.epsilon n := A.epsilon_pos n
  letI : IsFiniteMeasure M.jointLaw := ⟨by
    rw [M.joint_probability]
    exact ENNReal.one_lt_top⟩
  have hf : Measurable f := measurable_const.sub
    ((A.observable_measurable n).comp measurable_snd)
  have hrange (z : X × X) : 0 ≤ f z ∧ f z ≤ 1 := by
    have hz := A.observable_range n z.2
    dsimp [f]
    constructor <;> linarith [hz.1, hz.2]
  have hfi : Integrable f M.jointLaw :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable
      (Filter.Eventually.of_forall hrange)
  have hV : MeasurableSet V :=
    (A.event_measurable n).prod (A.event_measurable n).compl
  have hlower : ∀ z ∈ V, A.epsilon n ≤ f z := by
    intro z hz
    have hznot : z.2 ∉ A.event n := hz.2
    have hlt : A.observable n z.2 < 1 - A.epsilon n := by
      apply lt_of_not_ge
      intro hx
      apply hznot
      rw [A.event_match n]
      exact hx
    dsimp [f]
    linarith
  have hstep : M.jointLaw.real V * A.epsilon n ≤
      ∫ z in V, f z ∂M.jointLaw := by
    simpa only [smul_eq_mul] using
      (setIntegral_ge_of_const_le (μ := M.jointLaw) (s := V)
        (c := A.epsilon n) hV (measure_ne_top M.jointLaw V) hlower
        hfi.integrableOn)
  have hsub : V ⊆ R := fun z hz => ⟨hz.1, Set.mem_univ _⟩
  have hmono : (∫ z in V, f z ∂M.jointLaw) ≤
      ∫ z in R, f z ∂M.jointLaw :=
    setIntegral_mono_set hfi.integrableOn
      (Filter.Eventually.of_forall (fun z => (hrange z).1))
      (Filter.Eventually.of_forall (fun z => @hsub z))
  have hmass : q * A.epsilon n ≤ b := by
    simpa only [q, b, YMMarkovInterface.escapeMass, V, measureReal_def]
      using hstep.trans hmono
  change q / (p * (1 - p)) ≤ (b / p) / (A.epsilon n * (1 - p))
  apply (div_le_div_iff₀ (mul_pos hp hp1) (mul_pos he hp1)).2
  calc
    q * (A.epsilon n * (1 - p)) = (q * A.epsilon n) * (1 - p) := by ring
    _ ≤ b * (1 - p) := mul_le_mul_of_nonneg_right hmass hp1.le
    _ = (b / p) * (p * (1 - p)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hp)]

end
end AttackOnYM.GPEventAdmission
