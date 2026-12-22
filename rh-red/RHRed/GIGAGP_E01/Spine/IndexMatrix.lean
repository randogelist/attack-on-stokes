import New.Core.ModuleIndex

/-!
GIGA_GP E01 · IndexMatrix
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
A uniform determinant bound over compatible coefficient rings.
-/

set_option autoImplicit false

namespace GPArithmetic
open Finset Submodule

/-- Pull back a single index certificate and take its product over translates.
This part uses only modules over a commutative ring. -/
private lemma gp_index_images {O U V W I : Type*} [CommRing O]
    [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
    [AddCommGroup W] [Module O W] {M N : Submodule O V} {z : O}
    (h : IndexDvd M N z) (i : W →ₗ[O] V) (f : I → W →ₗ[O] U)
    (R : Submodule O U) (pass : ∀ s x, i x ∈ N → f s x ∈ R)
    {A : Set W} (ha : ∀ x ∈ A, i x ∈ M)
    (t : Finset I) {n : ℕ} (y : Fin n → U)
    (hy : ∀ k, y k ∈ Set.image2 (fun s x ↦ f s x) t A) :
    ∃ u : Matrix (Fin n) (Fin n) O, u.det ∣ z ^ #t ∧
      ∀ j, (∑ k, u j k • y k) ∈ R := by
  have H (s : I) : IndexDvd (M.comap i) (R.comap (f s)) z :=
    h.comap i le_rfl (fun x _ hx ↦ pass s x hx)
  refine IndexDvd.sup (f := f) (N' := R) H t n y ?_
  intro k
  obtain ⟨s, hs, x, hx, e⟩ := hy k
  exact subset_span (Or.inl ⟨s, hs, x, ha x hx, e⟩)

/-- Construct the determinant certificate without evaluating any concrete lift.
First extend divisibility to the exact requested power, then apply the local bound. -/
theorem gp_index_matrix {O K U V W X I : Type*} [CommRing O] [CommRing K]
    [AddCommGroup U] [Module O U] [Module K U]
    [AddCommGroup V] [Module O V] [Module K V]
    [AddCommGroup W] [Module O W] [Module K W]
    [AddCommGroup X] [Module O X] [Module K X]
    [LinearMap.CompatibleSMul W V O K] [LinearMap.CompatibleSMul W U O K]
    [LinearMap.CompatibleSMul U X O K]
    {M : Submodule O V} {p : O} {bound : ℕ} (i : W →ₗ[K] V)
    (B : I → W →ₗ[K] U) (T : U →ₗ[K] X) (R : Submodule O X)
    (L : ∃ r : ℕ, r ≤ bound ∧ ∃ N : Submodule O V, IndexDvd M N (p ^ r) ∧
      ∀ s x, i x ∈ N → T (B s x) ∈ R)
    {A : Set W} (ha : ∀ x ∈ A, i x ∈ M)
    (t : Finset I) {n : ℕ} (y : Fin n → U)
    (hy : ∀ k, y k ∈ Set.image2 (fun s x ↦ B s x) t A)
    (ok : O → Prop) (cost : ∀ d : O, d ∣ p ^ (#t * bound) → ok d) :
    ∃ u : Matrix (Fin n) (Fin n) O, ok u.det ∧ ∀ j, T (∑ k, u j k • y k) ∈ R := by
  obtain ⟨r, hr, N, hN, pass⟩ := L
  obtain ⟨u, hu, H⟩ := gp_index_images hN (i.restrictScalars O)
    (fun s ↦ (B s).restrictScalars O) (R.comap (T.restrictScalars O))
    pass (A := A) ha t y hy
  rw [← pow_mul] at hu
  have hrt : r * #t ≤ #t * bound :=
    (Nat.mul_le_mul_right (#t) hr).trans_eq (Nat.mul_comm bound (#t))
  have hd : u.det ∣ p ^ (#t * bound) :=
    hu.trans ⟨p ^ (#t * bound - r * #t), by rw [← pow_add, Nat.add_sub_of_le hrt]⟩
  exact ⟨u, cost u.det hd, H⟩

end GPArithmetic
