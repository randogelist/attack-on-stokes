import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Stabilizer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03PrimeTrace

/-!
# WX-03. From first prime traces to a subfield

Work in any finite Galois field T containing the proposed target F and
the cyclotomic field B. One split prime of T recovers the list length.
At each split prime of B this forces complete splitting in F. Take the
normal core of the common fixing subgroup and apply the pole comparison
to its fixed field over B.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField Ideal MulAction WX03.Cyclotomic IntermediateField
open scoped Classical Pointwise

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (T : Type) [Field T] [NumberField T] [IsGalois ℚ T]
    (F B : IntermediateField ℚ T)

private abbrev coreField : IntermediateField ℚ T :=
  fixedField (F.fixingSubgroup ⊓ B.fixingSubgroup).normalCore

omit [IsGalois ℚ T] in
private theorem left_le : F ≤ coreField T F B :=
  (IntermediateField.le_iff_le _ _).mpr (Subgroup.normalCore_le _ |>.trans inf_le_left)

omit [IsGalois ℚ T] in
private theorem right_le : B ≤ coreField T F B :=
  (IntermediateField.le_iff_le _ _).mpr (Subgroup.normalCore_le _ |>.trans inf_le_right)

set_option backward.isDefEq.respectTransparency false in
theorem split_core (p : Nat.Primes) (hf : Split F p) (hb : Split B p) :
    Split (coreField T F B) p := by
  have hF := (split_subfield T F p).mp hf
  have hB := (split_subfield T B p).mp hb
  refine (split_subfield T _ p).mpr fun P => ?_
  rw [coreField, IntermediateField.fixingSubgroup_fixedField]
  intro σ hσ
  have he : σ • P.val = P.val := hσ
  change ∀ τ : Gal(T/ℚ), τ * σ * τ⁻¹ ∈ F.fixingSubgroup ⊓ B.fixingSubgroup
  intro τ
  let R : ↥(Above T p) := Ideal.primesOver.mk (below p) (τ • P.val)
  have hτ : τ * σ * τ⁻¹ ∈ decomposition T p R := by
    change (τ * σ * τ⁻¹) • (τ • P.val) = τ • P.val
    rw [mul_smul, inv_smul_smul, mul_smul, he]
  exact ⟨hF R hτ, hB R hτ⟩

set_option backward.isDefEq.respectTransparency false in
/-- This step requires neither a primitive element nor control of
higher prime powers. The ambient field can be strictly larger than
the normal closure of the two intermediate fields. -/
theorem le_of_splitting [IsGalois ℚ B] (S : Finset Nat.Primes)
    (h : ∀ p ∉ S, Pole.degree B p = 1 → Split F p ∧ Split B p) : F ≤ B := by
  let E := coreField T F B
  have hb : B ≤ E := right_le T F B
  let _ : Algebra B E := (IntermediateField.inclusion hb).toRingHom.toAlgebra
  let _ : IsScalarTower ℚ B E := IsScalarTower.of_algHom (IntermediateField.inclusion hb)
  have hr : Module.finrank B E = 1 := by
    apply Pole.descent B E S
    intro p hp hf
    obtain ⟨h₁, h₂⟩ := h p hp hf
    exact (split_galois E p).mp (split_core T F B p h₁ h₂)
  have he : B = E := by
    apply IntermediateField.eq_of_le_of_finrank_eq hb
    rw [← Module.finrank_mul_finrank ℚ B E, hr, mul_one]
  exact (left_le T F B).trans he.ge

variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ B]

/-- A constant first trace on the splitting class determines the
degree and puts F inside B. Only the primes away from n are used. -/
theorem of_constant_count {k : ℕ}
    (h : ∀ p : Nat.Primes, ¬ p.val ∣ n → Pole.degree B p = 1 → primeCount F p = k) :
    k = Module.finrank ℚ F ∧ F ≤ B := by
  let _ : IsGalois ℚ B := IsCyclotomicExtension.isGalois {n} ℚ B
  let a := max n (discr T).natAbs
  let S : Finset Nat.Primes := (Finset.range (a + 1)).subtype Nat.Prime
  have good (p : Nat.Primes) (hp : p ∉ S) : ¬ p.val ∣ n ∧ ¬ p.val ∣ (discr T).natAbs := by
    have hgt : a < p.val := by
      by_contra! hle
      exact hp (Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    have hd : 0 < (discr T).natAbs := Int.natAbs_pos.mpr (discr_ne_zero T)
    exact ⟨fun hn => hgt.not_ge ((Nat.le_of_dvd (NeZero.pos n) hn).trans (le_max_left _ _)),
      fun hn => hgt.not_ge ((Nat.le_of_dvd hd hn).trans (le_max_right _ _))⟩
  have hk : k = Module.finrank ℚ F := by
    obtain ⟨p, hp, hf⟩ := degree_one_outside T S
    have ht := split_of_degree_one T p (good p hp).2 hf
    have hb := ((split_galois B p).mp (split_below T B p ht)).1
    exact (h p (good p hp).1 hb).symm.trans ((split_iff F p).mp (split_below T F p ht))
  refine ⟨hk, le_of_splitting T F B S ?_⟩
  intro p hp hf
  have hn := (good p hp).1
  refine ⟨(split_iff F p).mpr ((h p hn hf).trans hk), (split_galois B p).mpr ⟨hf, ?_⟩⟩
  exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := n) p.val B hn

theorem of_euler {k : ℕ} (A : Fin k → Label) (ha : ∀ i, (A i).q ∣ n)
    (h : OnRight F A) : k = Module.finrank ℚ F ∧ F ≤ B :=
  of_constant_count T F B (n := n) fun p hp hf => prime_count_at_split F A h ha B p hp hf

end Secondgen.Admission.OddURH.WX03.Descent

end
