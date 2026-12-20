import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03LinearProbes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03EulerRows

/-!
# WX-03. Exactly when prime evaluations suffice

For a fixed list, all columns must lie in the span of the prime
columns. Conversely any finite class system evaluated at good
primes forces precisely this containment.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Probes

open Submodule
open scoped Classical

variable {A : Type} (v : ℕ → A → ℂ)

theorem of_classes {X : Type} [Finite X] (C : (X → ℂ) →ₗ[ℂ] (ℕ → ℂ)) (r : A → X → ℂ)
    (hg : ∀ x, ∃ p : Nat.Primes, ∀ F, C F p.val = F x)
    (h0 : v 0 = 0) (hc : ∀ m, m ≠ 0 → ∀ a, v m a = C (r a) m) :
    Spanning v Nat.Prime := by
  let _ : Fintype X := Fintype.ofFinite X
  let d : X → X → ℂ := fun x y => if x = y then 1 else 0
  have hd (F : X → ℂ) : (∑ x, F x • d x) = F := by
    funext y
    simp [Finset.sum_apply, d]
  let W := span ℂ (Set.range fun i : {m // Nat.Prime m} => v i.val)
  have hr (x : X) : (fun a => r a x) ∈ W := by
    obtain ⟨p, hp⟩ := hg x
    have he : v p.val = (fun a => r a x) :=
      funext fun a => (hc p.val p.property.ne_zero a).trans (hp (r a))
    exact subset_span ⟨⟨p.val, p.property⟩, he⟩
  intro m
  by_cases hm : m = 0
  · rw [hm, h0]
    exact zero_mem _
  have he : v m = ∑ x, C (d x) m • (fun a => r a x) := by
    funext a
    rw [hc m hm a]
    have ha := congrArg (fun F => C F m) (hd (r a))
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    rw [← ha, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact W.sum_mem fun x _ => W.smul_mem _ (hr x)

theorem prime_iff [Fintype A] :
    Spanning v Nat.Prime ↔ ∃ S : Finset ℕ,
      (∀ m ∈ S, Nat.Prime m) ∧ S.card ≤ Fintype.card A ∧ Resolves v S := by
  refine ⟨small v, ?_⟩
  rintro ⟨S, hp, _, hs⟩ m
  have ht : Set.range (fun i : ↥S => v i.val) ⊆
      Set.range (fun p : {m // Nat.Prime m} => v p.val) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, hp _ i.property⟩, rfl⟩
  exact Submodule.span_mono ht (hs m)

theorem classes_iff [Fintype A] (h0 : v 0 = 0) :
    Spanning v Nat.Prime ↔
      ∃ (X : Type) (_ : Finite X) (C : (X → ℂ) →ₗ[ℂ] (ℕ → ℂ)) (r : A → X → ℂ),
        (∀ x, ∃ p : Nat.Primes, ∀ F, C F p.val = F x) ∧
        ∀ m, m ≠ 0 → ∀ a, v m a = C (r a) m := by
  constructor
  · intro h
    obtain ⟨S, hp, _, hs⟩ := (prime_iff v).mp h
    refine ⟨↥S, inferInstance, hs.interpolate, fun a => sample S (fun m => v m a),
      fun i => ⟨⟨i.val, hp _ i.property⟩, fun F => hs.eval F i⟩, ?_⟩
    exact fun m _ a => (congrFun (hs.recover a) m).symm
  · rintro ⟨X, hX, C, r, hg, hc⟩
    let _ : Finite X := hX
    exact of_classes v C r hg h0 hc

end Secondgen.Admission.OddURH.WX03.Probes

end
