import GGHResidualCH.Spine.Dilation
import GGHResidualCH.Spine.Profiles

/-!
Physical interpretation of the window model. Initial data, full paths and
histories are different types. The continuous representative in Z carries
the derivative. The high-regularity W representative is used almost everywhere.
-/
noncomputable section
namespace GGHResidualCH
open Set MeasureTheory
set_option autoImplicit false

variable {W Z S V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- At instantiation eligible t v specifies membership in the strong path
space up to time t. The chart must not impose a terminal or symmetry constraint.
critical v is the homogeneous Sobolev norm of order (d-1)/2. -/
structure Chart (S V W Z : Type) where
  eligible : ℝ → V → Prop
  embed : S → Z
  state : V → ℝ → Z
  high : V → ℝ → W
  critical : V → ℝ → ℝ

def prescribed (n : ℕ) (i : Option (ℝ → Z)) : ℝ → Z :=
  match i with
  | none => 0
  | some r => dilate (Window.horizon n) r

namespace Chart

variable (C : Chart S V W Z) (G : Graph W Z)

def solves (a : S) (n : ℕ) (t : ℝ) (i : Option (ℝ → Z)) (v : V) : Prop :=
  C.eligible t v ∧ C.state v 0 = C.embed a ∧
    ∀ᵐ x ∂(volume.restrict (Ioc 0 t)),
      G.D (C.high v x) = C.state v x ∧
      deriv (C.state v) x + G.L (C.high v x) + G.B (C.high v x) (C.high v x) =
        prescribed n i x

def cost (ν t : ℝ) (v : V) : ℝ :=
  (ν^3)⁻¹ * ∫ x in (0:ℝ)..t, (C.critical v x)^4

def regular : Set S :=
  {a | ∀ n : ℕ, ∃ v, C.solves G a n (Window.horizon n) none v}

def exceptional (ν : ℝ) (Γ : Set (ℝ → Z)) : Set S :=
  {a | ∃ n : ℕ, ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
    ∀ r ∈ Γ, budget r < δ → ∀ v, C.solves G a n (Window.horizon n) (some r) v →
      M < C.cost ν (Window.horizon n) v}

end Chart

/-- Only legitimate inputs need to be identified. No condition on the
physical PDE is imposed at discontinuous encodings. -/
def AllowedInput (i : Option (ℝ → Z)) : Prop :=
  ∀ r, i = some r → ContinuousOn r unitTimes

structure Matches (P : Window.Model S (ℝ → Z) budget) (C : Chart S P.Path W Z)
    (G : Graph W Z) (ν : ℝ) : Prop where
  viscosity : 0 < ν
  mass : ∀ n r, ContinuousOn r unitTimes →
    P.mass n r = dilationMass (Window.horizon n) r
  lifts : ∀ a n t i v, 0 < t → t ≤ Window.horizon n → AllowedInput i →
    (P.lift a n t i v ↔ C.solves G a n t i v)
  action : ∀ a n t i v, 0 < t → t ≤ Window.horizon n → AllowedInput i →
    P.lift a n t i v → P.action v = C.cost ν t v

namespace Matches

variable {P : Window.Model S (ℝ → Z) budget} {C : Chart S P.Path W Z}
  {G : Graph W Z} {ν : ℝ}

theorem regular_eq (H : Matches P C G ν) : C.regular G = {a | Window.Regular P a} := by
  ext a
  change (∀ n, ∃ v, C.solves G a n (Window.horizon n) none v) ↔
    ∀ n, ∃ v, P.lift a n (Window.horizon n) none v
  refine forall_congr' fun n => exists_congr fun v => ?_
  exact (H.lifts a n (Window.horizon n) none v (Window.horizon_pos n) le_rfl
    (by simp [AllowedInput])).symm

theorem exceptional_eq (H : Matches P C G ν) {Γ : Set (ℝ → Z)}
    (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes) :
    C.exceptional G ν Γ = Window.Res P Γ := by
  ext a
  change (∃ n : ℕ, ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Γ, budget r < δ →
    ∀ v, C.solves G a n (Window.horizon n) (some r) v → M < C.cost ν (Window.horizon n) v) ↔
      ∃ n, Window.Diverges P Γ a n
  refine exists_congr fun n => forall_congr' fun M => imp_congr_right fun _ =>
    exists_congr fun δ => and_congr_right fun _ => forall_congr' fun r =>
      imp_congr_right fun hr => imp_congr_right fun _ => ?_
  have hi : AllowedInput (some r) := by
    intro s he
    rw [← Option.some.inj he]
    exact hc r hr
  unfold Window.Above
  refine forall_congr' fun v => ?_
  have hl := H.lifts a n (Window.horizon n) (some r) v (Window.horizon_pos n) le_rfl hi
  rw [← hl]
  exact imp_congr_right fun hv => by rw [H.action _ _ _ _ _ (Window.horizon_pos n) le_rfl hi hv]

/-- Both sides of the equality are written directly in the chart. -/
theorem chart_complement (H : Matches P C G ν) {Γ : Set (ℝ → Z)}
    (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes) (ha : Window.Accum budget Γ) :
    (C.exceptional G ν Γ)ᶜ = C.regular G := by
  rw [H.exceptional_eq hc, Window.bx16 P ha, H.regular_eq]

theorem lift_budget_iff (H : Matches P C G ν) (a : S) (n : ℕ) {r : ℝ → Z}
    (hr : ContinuousOn r unitTimes) (M : ℝ) :
    Window.AtMost P a n r M ↔
      ∃ v, C.solves G a n (Window.horizon n) (some r) v ∧
        C.cost ν (Window.horizon n) v ≤ M := by
  have hi : AllowedInput (some r) := by
    intro s he
    rw [← Option.some.inj he]
    exact hr
  unfold Window.AtMost
  refine exists_congr fun v => ?_
  have hl := H.lifts a n (Window.horizon n) (some r) v (Window.horizon_pos n) le_rfl hi
  rw [← hl]
  exact and_congr_right fun hv => by rw [H.action _ _ _ _ _ (Window.horizon_pos n) le_rfl hi hv]

/-- Joint statement with the actual action integral and dilated momentum on the right. -/
theorem bx18_chart (H : Matches P C G ν) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h) (a : S) :
    RiemannWetzel.CH ∧ a ∈ C.regular G ↔
      ∃ Γ : Set (ℝ → Z), Coherent (G.realized smooth) Γ ∧
        ∀ n : ℕ, ∃ M : ℝ, ∀ ε : ℝ, 0 < ε →
          ¬ {r | r ∈ Γ ∧ budget r < ε ∧
            ∃ v, C.solves G a n (Window.horizon n) (some r) v ∧
              C.cost ν (Window.horizon n) v ≤ M}.Countable := by
  rw [H.regular_eq]
  have cont {Γ : Set (ℝ → Z)} (hw : Coherent (G.realized smooth) Γ) :
      ∀ r ∈ Γ, ContinuousOn r unitTimes :=
    fun r hr t ht => (hw.1.analytic r hr t ht).continuousAt.continuousWithinAt
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨Γ, hw⟩ := (ch_iff_coherent hd (G.contains hs)).mp hc
    refine ⟨Γ, hw, ?_⟩
    intro n
    obtain ⟨M, hM⟩ := (Window.bx18 P hw.2 a).mp hr n
    refine ⟨M, fun ε hε hcnt => hM ε hε (hcnt.mono ?_)⟩
    rintro r ⟨hΓ, hb, hv⟩
    exact ⟨hΓ, hb, (H.lift_budget_iff a n (cont hw r hΓ) M).mp hv⟩
  · rintro ⟨Γ, hw, hall⟩
    refine ⟨hw.ch, (Window.bx18 P hw.2 a).mpr ?_⟩
    intro n
    obtain ⟨M, hM⟩ := hall n
    refine ⟨M, fun ε hε hcnt => hM ε hε (hcnt.mono ?_)⟩
    rintro r ⟨hΓ, hb, hv⟩
    exact ⟨hΓ, hb, (H.lift_budget_iff a n (cont hw r hΓ) M).mpr hv⟩

end Matches
end GGHResidualCH
end
