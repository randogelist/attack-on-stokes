import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.Basic

/-!
# WX-03. A finite set of coefficient indices for all linear comparisons

Choose columns, retaining their original indices. The interpolation
map is a right inverse to restriction on every input, and recovers
each row from the specified family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Probes

open Submodule
open scoped Classical

variable {A : Type} (v : ℕ → A → ℂ)

def Spanning (P : ℕ → Prop) : Prop :=
  ∀ m, v m ∈ span ℂ (Set.range fun i : {j // P j} => v i.val)

def Resolves (S : Finset ℕ) : Prop :=
  ∀ m, v m ∈ span ℂ (Set.range fun i : ↥S => v i.val)

theorem spanning_of_support {P : ℕ → Prop} (h : ∀ m, ¬ P m → ∀ a, v m a = 0) :
    Spanning v P := by
  intro m
  by_cases hm : P m
  · exact subset_span ⟨⟨m, hm⟩, rfl⟩
  · rw [show v m = 0 from funext (h m hm)]
    exact zero_mem _

theorem small [Fintype A] {P : ℕ → Prop} (h : Spanning v P) :
    ∃ S : Finset ℕ, (∀ m ∈ S, P m) ∧ S.card ≤ Fintype.card A ∧ Resolves v S := by
  let u := fun i : {m // P m} => v i.val
  obtain ⟨I, f, _, he, hi⟩ := exists_linearIndependent' ℂ u
  let _ : Finite I := hi.finite
  let _ : Fintype I := Fintype.ofFinite I
  let S := Finset.univ.image (fun i => (f i).val)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact (f i).property
  · have hb := hi.fintype_card_le_finrank
    rw [Module.finrank_pi] at hb
    exact Finset.card_image_le.trans ((Finset.card_univ).le.trans hb)
  · have hs : Set.range (u ∘ f) ⊆ Set.range (fun i : ↥S => v i.val) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, rfl⟩
    intro m
    have hv : v m ∈ span ℂ (Set.range (u ∘ f)) := by
      rw [he]
      exact h m
    exact Submodule.span_mono hs hv

def sample (S : Finset ℕ) : (ℕ → ℂ) →ₗ[ℂ] (↥S → ℂ) where
  toFun a i := a i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Resolves

variable {v} {S : Finset ℕ} (h : Resolves v S)

def weights (m : ℕ) : ↥S → ℂ :=
  ((Submodule.mem_span_range_iff_exists_fun ℂ).mp (h m)).choose

theorem weighted (m : ℕ) (a : A) :
    (∑ i : ↥S, h.weights m i * v i.val a) = v m a := by
  have he := ((Submodule.mem_span_range_iff_exists_fun ℂ).mp (h m)).choose_spec
  simpa only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he a

def interpolate : (↥S → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun F m := if hm : m ∈ S then F ⟨m, hm⟩ else ∑ i, h.weights m i * F i
  map_add' F G := by
    funext m
    by_cases hm : m ∈ S <;> simp [hm, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext m
    by_cases hm : m ∈ S
    · simp [hm]
    · simp only [dif_neg hm, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval (F : ↥S → ℂ) (i : ↥S) : h.interpolate F i.val = F i := by
  change (if hm : i.val ∈ S then F ⟨i.val, hm⟩ else ∑ j, h.weights i.val j * F j) = _
  rw [dif_pos i.property]

theorem recover (a : A) :
    h.interpolate (sample S (fun m => v m a)) = fun m => v m a := by
  funext m
  by_cases hm : m ∈ S
  · exact h.eval _ ⟨m, hm⟩
  · change (if h' : m ∈ S then v (⟨m, h'⟩ : ↥S).val a else ∑ i, h.weights m i * v i.val a) = _
    rw [dif_neg hm]
    exact h.weighted m a

end Resolves

end Secondgen.Admission.OddURH.WX03.Probes

end
