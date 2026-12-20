import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindBoxes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Rational
import Mathlib.Data.Nat.Factorial.Basic

/-!
# WX-02. One factorial sequence for the primitive Dirichlet marks

Use the WX-03 cyclotomic continuations at levels n!. A strip zero of a
character survives passage to any multiple of its level. In the other
direction the factors are taken at their primitive conductors. This
identifies exactly the part of h2 tested by a cofinal diagonal of boxes.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Tower

open Filter TheEndOfRH
open scoped Classical

variable {z : ℂ} {H : StripLFamily}

/-- The correction in a change of level cannot vanish in the strip. -/
theorem primitive_zero {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hs : InCriticalStrip z) (hz : χ.LFunction z = 0) :
    (WX03.Cyclotomic.factor χ).value z = 0 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (s := z) (Or.inr (strip_avoids_pole hs))
  rw [χ.changeLevel_primitiveCharacter, hz] at he
  change χ.primitiveCharacter.LFunction z = 0
  refine (mul_eq_zero.mp he.symm).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
  exact fun p hp => WX01.local_ne_zero (Nat.prime_of_mem_primeFactors hp).one_lt
    (χ.primitiveCharacter.norm_le_one p) hs.1

/-- A character need not be primitive to enter a larger cyclotomic field. -/
theorem level_of_character {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (hqm : q ∣ m) (hs : InCriticalStrip z)
    (hz : χ.LFunction z = 0) : (WX03.Cyclotomic.continuation m).value z = 0 := by
  let ψ := DirichletCharacter.changeLevel hqm χ
  have hψ : ψ.LFunction z = 0 := by
    unfold ψ
    rw [DirichletCharacter.LFunction_changeLevel hqm χ (s := z) (Or.inr (strip_avoids_pole hs)),
      hz, zero_mul]
  change (∏ η : DirichletCharacter ℂ m, (WX03.Cyclotomic.factor η).value z) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ ψ) (primitive_zero ψ hs hψ)

/-- This is an exact conductor divisibility condition, including level one. -/
theorem level_iff (m : ℕ) [NeZero m] (hs : InCriticalStrip z) :
    (WX03.Cyclotomic.continuation m).value z = 0 ↔
      ∃ D : PrimitiveDirichletFactor, D.modulus ∣ m ∧ D.value z = 0 := by
  constructor
  · intro hz
    change (∏ η : DirichletCharacter ℂ m, (WX03.Cyclotomic.factor η).value z) = 0 at hz
    obtain ⟨χ, _, hχ⟩ := Finset.prod_eq_zero_iff.mp hz
    exact ⟨WX03.Cyclotomic.factor χ, χ.conductor_dvd_level, hχ⟩
  · rintro ⟨D, hm, hz⟩
    let _ : NeZero D.modulus := D.nonzero
    exact level_of_character D.character hm hs hz

def stage (n : ℕ) : LiteralDedekindValue :=
  (@WX03.Cyclotomic.continuation n.factorial ⟨Nat.factorial_ne_zero n⟩).toLiteralValue

def Shared (z : ℂ) : Prop := ∃ D : PrimitiveDirichletFactor, D.value z = 0

theorem stage_iff (n : ℕ) (hs : InCriticalStrip z) :
    (stage n).val z = 0 ↔
      ∃ D : PrimitiveDirichletFactor, D.modulus ∣ n.factorial ∧ D.value z = 0 := by
  let _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  exact level_iff n.factorial hs

theorem shared_of_stage (n : ℕ) (hs : InCriticalStrip z) (hz : (stage n).val z = 0) :
    Shared z := by
  obtain ⟨D, _, hD⟩ := (stage_iff n hs).mp hz
  exact ⟨D, hD⟩

theorem Shared.persists (h : Shared z) (hs : InCriticalStrip z) :
    ∀ᶠ n : ℕ in atTop, (stage n).val z = 0 := by
  obtain ⟨D, hD⟩ := h
  let _ : NeZero D.modulus := D.nonzero
  have hp := Nat.pos_of_ne_zero (NeZero.ne D.modulus)
  filter_upwards [eventually_ge_atTop D.modulus] with n hn
  exact (stage_iff n hs).mpr ⟨D, Nat.dvd_factorial hp hn, hD⟩

theorem shared_iff (hs : InCriticalStrip z) :
    Shared z ↔ ∃ n : ℕ, (stage n).val z = 0 := by
  constructor
  · exact fun h => (h.persists hs).exists
  · rintro ⟨n, hn⟩
    exact shared_of_stage n hs hn

/-- A positive test family whose marks are exactly the shared ones. -/
def family : StripLFamily where
  Object := ℕ
  value := fun n => (stage n).val
  holomorphic := fun n => trivialHeckeSector.holomorphic (stage n)
  nonzero := fun n => trivialHeckeSector.nonzero (stage n)

theorem family_cover : ZeroCover family.marked literalDirichletFamily := by
  intro n s hz
  change ℕ at n
  change InCriticalStrip s ∧ (stage n).val s = 0 at hz
  obtain ⟨D, hD⟩ := shared_of_stage n hz.1 hz.2
  exact ⟨D, hz.1, hD⟩

theorem character_cover : ZeroCover literalDirichletFamily family.marked := by
  intro D s hz
  change PrimitiveDirichletFactor at D
  change InCriticalStrip s ∧ D.value s = 0 at hz
  obtain ⟨n, hn⟩ := (shared_iff hz.1).mp ⟨D, hz.2⟩
  exact ⟨n, hz.1, hn⟩

private theorem eventually_in_box (hs : InCriticalStrip z) :
    ∀ᶠ n : ℕ in atTop, z ∈ Grid.box n := by
  obtain ⟨k, hk, hx⟩ := Grid.mem_box hs
  change z.re ∈ Set.Icc (1 / (k : ℝ)) (1 - 1 / (k : ℝ)) ∧ z.im ∈ Set.Icc (-(k : ℝ)) k at hx
  filter_upwards [eventually_ge_atTop k] with n hn
  have hle : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hd := one_div_le_one_div_of_le (Nat.cast_pos.mpr (show 0 < k by omega)) hle
  change z.re ∈ Set.Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) ∧ z.im ∈ Set.Icc (-(n : ℝ)) n
  exact ⟨⟨hd.trans hx.1.1, hx.1.2.trans (sub_le_sub_left hd 1)⟩,
    ⟨(neg_le_neg hle).trans hx.2.1, hx.2.2.trans hle⟩⟩

/-- At stage n test one literal function in just its own box n.
The outer index n and the mesh refinement index are independent. -/
def Diagonal (H : StripLFamily) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ hn : 3 ≤ n,
    Grid.Frequent (stage n).val H (Grid.boxMesh n hn)

theorem Diagonal.cover (h : Diagonal H) : ZeroCover literalDirichletFamily H.marked := by
  unfold Diagonal at h
  intro D s hz
  change PrimitiveDirichletFactor at D
  change InCriticalStrip s ∧ D.value s = 0 at hz
  have hp := Shared.persists (z := s) ⟨D, hz.2⟩ hz.1
  obtain ⟨n, ⟨hn, ht⟩, hzero, hbox⟩ := (h.and_eventually (hp.and (eventually_in_box hz.1))).exists
  have hd : DifferentiableAt ℂ (stage n).val s :=
    (trivialHeckeSector.holomorphic (stage n)).differentiableAt (Grid.strip_open.mem_nhds hz.1)
  obtain ⟨L, hL⟩ := ht.witness (Grid.box_subset hn) hbox hd hzero
  exact ⟨L, hz.1, hL⟩

theorem diagonal_iff (H : StripLFamily) :
    Diagonal H ↔ ZeroCover literalDirichletFamily H.marked := by
  refine ⟨Diagonal.cover, fun h => ?_⟩
  unfold Diagonal
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 3] with n hn
  have ha : AnalyticOnNhd ℂ (stage n).val Grid.strip :=
    (trivialHeckeSector.holomorphic (stage n)).analyticOnNhd Grid.strip_open
  have hne : ∃ s ∈ Grid.strip, (stage n).val s ≠ 0 := trivialHeckeSector.nonzero (stage n)
  refine ⟨hn, ((Grid.uniform_of_cover (H := H) (Grid.compact_box n) (Grid.box_subset hn)
    ha hne ?_).eventual (Grid.boxMesh n hn)).frequent⟩
  intro s hs hz
  obtain ⟨D, hD⟩ := shared_of_stage n (Grid.box_subset hn hs) hz
  obtain ⟨L, _, hL⟩ := h D s ⟨Grid.box_subset hn hs, hD⟩
  exact ⟨L, hL⟩

/-- A single actual label at each successful level is a stronger input.
Finite omissions of Euler factors are allowed. -/
theorem diagonal_of_omissions
    (h : ∃ᶠ n : ℕ in atTop, ∃ L : H.Object, WX01.OmitsFactors (H.value L) (stage n).val) :
    Diagonal H := by
  apply (diagonal_iff H).mpr
  intro D s hz
  change PrimitiveDirichletFactor at D
  change InCriticalStrip s ∧ D.value s = 0 at hz
  have hp := Shared.persists (z := s) ⟨D, hz.2⟩ hz.1
  obtain ⟨_, ⟨L, _, _, _, _, he⟩, hn⟩ := (h.and_eventually hp).exists
  exact ⟨L, hz.1, (he s hz.1).trans (by rw [hn, zero_mul])⟩

#print axioms level_iff
#print axioms shared_iff
#print axioms family_cover
#print axioms character_cover
#print axioms diagonal_iff
#print axioms diagonal_of_omissions

end Secondgen.Admission.OddURH.WX02.Tower

end
