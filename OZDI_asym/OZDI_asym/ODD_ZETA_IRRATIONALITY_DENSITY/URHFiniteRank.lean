import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFinitePanel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHHalfBridge
import Mathlib.Topology.Separation.Basic

/-!
# Testing rational relations on finite panels

Each proposed relation may require its own panel size. A finite list
of relations can be tested at one common size.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Anchored OZDIAsym.OddDensity

/-- Every finite family of continuous observations avoiding specified
values at the true sequence avoids them simultaneously on a single panel. -/
theorem panel_finite_ne_iff (K : ℕ) {ι X : Type*} [TopologicalSpace X] [T1Space X]
    (s : Finset ι) (f : ι → (ℕ → ℝ) → X) (v : ι → X)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∀ i ∈ s, f i centered ≠ v i) ↔
      ∃ N : ℕ, ∀ y, Panel K N y → ∀ i ∈ s, f i y ≠ v i := by
  constructor
  · intro h
    let U : ι → Set (ℕ → ℝ) := fun i => {y | f i y ≠ v i}
    have ho : IsOpen (⋂ i ∈ s, U i) :=
      isOpen_biInter_finset fun i hi => (isOpen_ne (x := v i)).preimage (hf i hi)
    have hc : centered ∈ ⋂ i ∈ s, U i := Set.mem_iInter₂.mpr h
    obtain ⟨N, hN⟩ := panel_open K ho hc
    exact ⟨N, fun y hy => Set.mem_iInter₂.mp (hN y hy)⟩
  · rintro ⟨N, hN⟩
    exact hN centered (centered_panel K N)

theorem panel_ne_iff (K : ℕ) {X : Type*} [TopologicalSpace X] [T1Space X]
    (f : (ℕ → ℝ) → X) (v : X) (hf : Continuous f) :
    f centered ≠ v ↔ ∃ N : ℕ, ∀ y, Panel K N y → f y ≠ v := by
  constructor
  · exact panel_open K ((isOpen_ne (x := v)).preimage hf)
  · rintro ⟨N, hN⟩
    exact hN centered (centered_panel K N)

private theorem panel_centered_cast (k : ℕ) : ((1 + centered k : ℝ) : ℂ) = Z k := by
  rw [Complex.ofReal_add, Complex.ofReal_one, centered_Z]
  ring

private theorem panel_coord_continuous (k : ℕ) :
    Continuous (fun y : ℕ → ℝ => 1 + y k) :=
  continuous_const.add (continuous_apply k)

theorem panel_irrational_iff (K k : ℕ) :
    OutsideQ (Z k) ↔ ∀ q : ℚ, ∃ N : ℕ, ∀ y, Panel K N y → 1 + y k ≠ (q : ℝ) := by
  unfold OutsideQ
  refine forall_congr' fun q => ?_
  have he : Z k = (q : ℂ) ↔ 1 + centered k = (q : ℝ) := by
    rw [← Complex.ofReal_inj, panel_centered_cast, Complex.ofReal_ratCast]
  exact (not_congr he).trans
    (panel_ne_iff K (fun y => 1 + y k) (q : ℝ) (panel_coord_continuous k))

/-- A fixed rational affine form can be excluded on a panel exactly
when it does not vanish at the two true values. -/
theorem panel_linear_iff (K k n : ℕ) (q a b : ℚ) :
    (a : ℂ) * Z k + (b : ℂ) * Z n ≠ ((-q : ℚ) : ℂ) ↔
      ∃ N : ℕ, ∀ y, Panel K N y →
        (q : ℝ) + (a : ℝ) * (1 + y k) + (b : ℝ) * (1 + y n) ≠ 0 := by
  let f : (ℕ → ℝ) → ℝ := fun y =>
    (q : ℝ) + (a : ℝ) * (1 + y k) + (b : ℝ) * (1 + y n)
  have hf : Continuous f :=
    ((continuous_const (y := (q : ℝ))).add
      ((continuous_const (y := (a : ℝ))).mul (panel_coord_continuous k))).add
      ((continuous_const (y := (b : ℝ))).mul (panel_coord_continuous n))
  have hcast : (f centered : ℂ) =
      (q : ℂ) + (a : ℂ) * Z k + (b : ℂ) * Z n := by
    unfold f
    rw [Complex.ofReal_add, Complex.ofReal_add]
    simp only [Complex.ofReal_mul, panel_centered_cast, Complex.ofReal_ratCast]
  have he : (a : ℂ) * Z k + (b : ℂ) * Z n = ((-q : ℚ) : ℂ) ↔ f centered = 0 := by
    rw [← Complex.ofReal_inj, hcast, Complex.ofReal_zero, Rat.cast_neg,
      eq_neg_iff_add_eq_zero, add_assoc (q : ℂ), add_comm (q : ℂ)]
  exact (not_congr he).trans (panel_ne_iff K f 0 hf)

/-- Rational independence of 1 and two fixed samples is equivalent to
excluding each nontrivial rational affine relation on some finite panel. -/
theorem panel_free_iff (K k n : ℕ) :
    FreePair (Z k) (Z n) ↔
      ∀ q a b : ℚ, (q ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) →
        ∃ N : ℕ, ∀ y, Panel K N y →
          (q : ℝ) + (a : ℝ) * (1 + y k) + (b : ℝ) * (1 + y n) ≠ 0 := by
  constructor
  · intro h q a b hne
    apply (panel_linear_iff K k n q a b).mp
    intro he
    obtain ⟨ha, hb⟩ := h a b (-q) he
    have hz : ((-q : ℚ) : ℂ) = 0 := by
      rw [← he, ha, hb, Rat.cast_zero, zero_mul, zero_mul, add_zero]
    have hq : -q = 0 := by exact_mod_cast hz
    exact hne.elim (fun h => h (neg_eq_zero.mp hq))
      (fun h => h.elim (fun h' => h' ha) (fun h' => h' hb))
  · intro h a b q he
    have hn : ¬ (-q ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) := by
      intro hne
      apply (panel_linear_iff K k n (-q) a b).mpr (h (-q) a b hne)
      rw [neg_neg]
      exact he
    constructor
    · by_contra ha
      exact hn (Or.inr (Or.inl ha))
    · by_contra hb
      exact hn (Or.inr (Or.inr hb))

#print axioms panel_finite_ne_iff
#print axioms panel_ne_iff
#print axioms panel_irrational_iff
#print axioms panel_linear_iff
#print axioms panel_free_iff

end Secondgen.Admission.OddURH

end
