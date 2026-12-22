import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTActivity
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTLocal

/-! A concrete calibration of the moment test with no expansion or
all-character input. An arbitrary signed conductor-one packet passes
exactly when its net exponent is nonnegative. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTCalibration
open Filter TheEndOfRH TheEndOfRH.LiteratureRH.Descent
open AHVRPNTTest AHVRPNTAtoms
open scoped Topology CompactlySupported

def unitFactor : PrimitiveDirichletFactor :=
  ⟨1, inferInstance, 1, DirichletCharacter.isPrimitive_one_level_one⟩

theorem principal_eq (D : PrimitiveDirichletFactor) (h : D.character = 1) :
    D = unitFactor := by
  rcases D with ⟨q,hq,χ,hp⟩
  letI := hq
  change χ = 1 at h
  subst χ
  have he : q = 1 := by
    have hc := (DirichletCharacter.isPrimitive_def _).mp hp
    rw [DirichletCharacter.conductor_one] at hc
    exact hc.symm
  subst q
  rfl

theorem atom_exists : ∃ t, 0 < mult unitFactor t := by
  obtain ⟨N,hN⟩ := ((principal_response_limit 0).eventually
    (Ioi_mem_nhds (AHVRPNTActivity.reading_pos 0))).exists
  change 0 < ∑' t, (mult unitFactor t : ℝ) * oddTest 0 N t at hN
  by_contra hn
  have hz (t : ℝ) : mult unitFactor t = 0 :=
    Classical.byContradiction fun ht => hn ⟨t,Nat.pos_of_ne_zero ht⟩
  simp [hz] at hN

theorem principal {n : ℕ} (D : Fin n → PrimitiveDirichletFactor) (e : Fin n → ℤ)
    (hp : ∀ i, (D i).character = 1) :
    Test D e moments ↔ 0 ≤ ∑ i, e i := by
  have hm (t : ℝ) : AHVRPNTTest.mass D e t = (∑ i, e i) * (mult unitFactor t : ℤ) := by
    rw [AHVRPNTTest.mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [principal_eq (D i) (hp i)]
  rw [AHVRPNTLocal.principal_iff D e hp]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := atom_exists
    have hi : (0 : ℤ) < mult unitFactor t := by exact_mod_cast ht
    have he := h t
    rw [hm t] at he
    by_contra! hn
    exact (not_lt_of_ge he) (mul_neg_of_neg_of_pos hn hi)
  · intro h t
    rw [hm t]
    exact mul_nonneg h (Int.natCast_nonneg _)

/-- The same finite packet also admits a local sharp reconstruction
under the package's boundary estimates for its own factors. -/
def Boundary (D : PrimitiveDirichletFactor) : Prop :=
  letI := D.nonzero
  AHVR.PrimeReconstruction.BoundaryPrimeEstimate D.character

theorem local_sharp {n : ℕ} (D : Fin n → PrimitiveDirichletFactor)
    (hx : ∀ i, AHVRPNTLocal.Expansion (D i)) (hb : ∀ i, Boundary (D i)) :
    Reconstruct D sharp := by
  intro i f
  letI := (D i).nonzero
  obtain ⟨ι,γ,w⟩ := AHVRPNTLocal.witness (D i) (hx i)
  exact AHVR.zeroCountingMeasure_from_primePowers_of_boundaryEstimate
    (D i).character w (hb i) f

theorem interchange {n : ℕ} (D : Fin n → PrimitiveDirichletFactor) (e : Fin n → ℤ)
    (hx : ∀ i, AHVRPNTLocal.Expansion (D i)) (hb : ∀ i, Boundary (D i)) :
    Test D e sharp ↔ Test D e moments :=
  (criterion D e (local_sharp D hx hb)).symm.trans
    (criterion D e (AHVRPNTLocal.packet D hx))

#print axioms atom_exists
#print axioms principal
#print axioms local_sharp
#print axioms interchange
end Secondgen.Admission.OddURH.AHVRPNTCalibration
