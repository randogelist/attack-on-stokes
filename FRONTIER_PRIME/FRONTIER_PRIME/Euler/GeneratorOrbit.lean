import FRONTIER_PRIME.Euler.GeneratorFibres

/-! Reindex all nonzero lattice points by an integral ideal and a unit. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

abbrev Index := {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0}

abbrev Point := {p : ClassGroup (𝓞 K) × (𝓞 K) //
  p.2 ≠ 0 ∧ p.2 ∈ (inverseClassRep K p.1).val}

def gen (I : Index K) := Classical.choose (positive_ideal_generator K I)

theorem gen_spec (I : Index K) :
    gen K I ≠ 0 ∧
    Ideal.span {gen K I} = I.val * (inverseClassRep K (idealClassOfNorm K I)).val ∧
    (Algebra.norm ℤ (gen K I)).natAbs =
      Ideal.absNorm I.val * Ideal.absNorm (inverseClassRep K (idealClassOfNorm K I)).val := by
  have h := Classical.choose_spec (positive_ideal_generator K I)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem span_gen_mul (I : Index K) (u : (𝓞 K)ˣ) :
    Ideal.span {gen K I * (u : 𝓞 K)} =
      I.val * (inverseClassRep K (idealClassOfNorm K I)).val := by
  have h : Ideal.span {gen K I} = Ideal.span {gen K I * (u : 𝓞 K)} :=
    Ideal.span_singleton_eq_span_singleton.mpr ⟨u, rfl⟩
  exact h.symm.trans (gen_spec K I).2.1

def send (p : Index K × (𝓞 K)ˣ) : Point K :=
  ⟨(idealClassOfNorm K p.1, gen K p.1 * (p.2 : 𝓞 K)),
    mul_ne_zero (gen_spec K p.1).1 p.2.ne_zero,
    (Ideal.span_singleton_le_iff_mem _).mp ((span_gen_mul K p.1 p.2).le.trans Ideal.mul_le_right)⟩

theorem send_bijective : Function.Bijective (send K) := by
  constructor
  · rintro ⟨I, u⟩ ⟨J, v⟩ h
    have hc : idealClassOfNorm K I = idealClassOfNorm K J :=
      congrArg (fun p : Point K => p.val.1) h
    have ha : gen K I * (u : 𝓞 K) = gen K J * (v : 𝓞 K) :=
      congrArg (fun p : Point K => p.val.2) h
    have e := span_gen_mul K I u
    rw [ha, hc, span_gen_mul] at e
    have hIJ : J = I := Subtype.ext (mul_right_cancel₀
      (mem_nonZeroDivisors_iff_ne_zero.mp (inverseClassRep K (idealClassOfNorm K J)).property) e)
    subst J
    have huv : u = v := Units.ext (mul_left_cancel₀ (gen_spec K I).1 ha)
    rw [huv]
  · rintro ⟨⟨C, a⟩, ha, hm⟩
    obtain ⟨I, ⟨hc, he⟩, _⟩ := generator_fibre K C ha hm
    have hs := (gen_spec K I).2.1
    rw [hc, ← he] at hs
    obtain ⟨u, hu, _⟩ := generator_unit_unique K (gen_spec K I).1 hs
    exact ⟨(I,u), Subtype.ext (Prod.ext hc hu)⟩

def equiv : (Index K × (𝓞 K)ˣ) ≃ Point K := Equiv.ofBijective (send K) (send_bijective K)

theorem equiv_apply (I : Index K) (u : (𝓞 K)ˣ) :
    (equiv K (I,u)).val = (idealClassOfNorm K I, gen K I * (u : 𝓞 K)) := rfl

end
end FrontierPrime.Expanded.IdealOrbit
