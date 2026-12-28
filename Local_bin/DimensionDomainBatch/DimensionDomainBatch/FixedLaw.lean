import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open MeasureTheory Filter Set

namespace DimensionDomainBatch.FixedLaw

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A one-way transfer of exact admission under fixed laws.
Every set of pushforward measure zero must have target measure zero. -/
theorem transferAdmission (μ : Measure X) (η : Measure Y) (F : X → Y)
    (source : X → Prop) (target : Y → Prop)
    (hF : AEMeasurable F μ) (hTarget : MeasurableSet {y | target y})
    (hLaw : η ≪ μ.map F)
    (hAdmit : ∀ᵐ x ∂μ, source x) (hLift : ∀ᵐ x ∂μ, source x → target (F x)) :
    ∀ᵐ y ∂η, target y := by
  apply hLaw.ae_le
  apply (ae_map_iff hF hTarget).2
  filter_upwards [hAdmit, hLift] with x hx h
  exact h hx

/-- A comparison can instead use a joint law on pairs of data.
The source marginal inherits source-null sets. The target law inherits target-marginal
null sets. Transfer each integer horizon and then realize the compatible windows. -/
theorem coupledWindows (μ : Measure X) (η : Measure Y) (joint : Measure (X × Y))
    (source : X → Prop) (window : ℕ → Y → Prop) (global : Y → Prop)
    (hFirst : joint.map Prod.fst ≪ μ) (hSecond : η ≪ joint.map Prod.snd)
    (hWindow : ∀ n, MeasurableSet {y | window n y})
    (hSource : ∀ᵐ x ∂μ, source x)
    (hCompare : ∀ n, ∀ᵐ pair ∂joint, source pair.1 → window n pair.2)
    (hRealize : ∀ᵐ y ∂η, (∀ n, window n y) → global y) :
    ∀ᵐ y ∂η, global y := by
  have hs : ∀ᵐ pair ∂joint, source pair.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hFirst.ae_le hSource)
  have each (n : ℕ) : ∀ᵐ y ∂η, window n y := by
    apply hSecond.ae_le
    apply (ae_map_iff measurable_snd.aemeasurable (hWindow n)).2
    filter_upwards [hs, hCompare n] with pair hx h
    exact h hx
  filter_upwards [ae_all_iff.mpr each, hRealize] with y hy h
  exact h hy

/-- Research target for two specified laws. The same coupling must compare
actual admission for every finite target horizon. -/
def HasWindowCoupling (μ : Measure X) (η : Measure Y)
    (source : X → Prop) (window : ℕ → Y → Prop) : Prop :=
  ∃ joint : Measure (X × Y), joint.map Prod.fst = μ ∧ joint.map Prod.snd = η ∧
    ∀ n, ∀ᵐ pair ∂joint, source pair.1 → window n pair.2

theorem admissionOfWindowCoupling (μ : Measure X) (η : Measure Y)
    (source : X → Prop) (window : ℕ → Y → Prop) (global : Y → Prop)
    (hCouple : HasWindowCoupling μ η source window)
    (hWindow : ∀ n, MeasurableSet {y | window n y})
    (hSource : ∀ᵐ x ∂μ, source x)
    (hRealize : ∀ᵐ y ∂η, (∀ n, window n y) → global y) :
    ∀ᵐ y ∂η, global y := by
  obtain ⟨joint, h₁, h₂, hc⟩ := hCouple
  exact coupledWindows μ η joint source window global
    (by rw [h₁]) (by rw [h₂]) hWindow hSource hc hRealize

/-- Concentration on lifted data obstructs domination whenever the proposed physical
target law charges data outside that class. -/
theorem concentrationObstruction (μ : Measure X) (η : Measure Y) (F : X → Y)
    (s : Set Y) (hF : AEMeasurable F μ) (hs : MeasurableSet s)
    (hImage : ∀ᵐ x ∂μ, F x ∈ s) (hOutside : 0 < η sᶜ) : ¬ η ≪ μ.map F := by
  intro hLaw
  have h : ∀ᵐ y ∂η, y ∈ s := hLaw.ae_le ((mem_ae_map_iff hF hs).2 hImage)
  exact hOutside.ne' (mem_ae_iff.mp h)

end DimensionDomainBatch.FixedLaw
