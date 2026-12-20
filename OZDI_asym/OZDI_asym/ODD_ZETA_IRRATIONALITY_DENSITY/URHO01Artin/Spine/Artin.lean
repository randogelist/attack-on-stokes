import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import ArtinRH.NativeMeromorphicDescent

/-! Artin holomorphy and right half-plane zeta factorizations are
independent arguments. Only nontrivial irreducible factors belong in A. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open NumberField TheEndOfRH Infrastructure SplitPNT

variable {A : NativeArtinMeromorphicFamily}
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The arithmetic interpretation of the supplied Artin family remains external. -/
def CX_ARTIN_HOLOMORPHY (A : NativeArtinMeromorphicFamily) : Prop :=
  ∀ i : A.Object, ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
    ∀ s : ℂ, 1 < s.re → E s = A.value i s

def ArtinProduct (A : NativeArtinMeromorphicFamily) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] : Prop :=
  ∃ (r : ℕ) (u : Fin r → A.Object) (e : Fin r → ℕ),
    ∀ s : ℂ, 1 < s.re → dedekindZeta L s =
      dedekindZeta K s * ∏ i : Fin r, A.value (u i) s ^ e i

theorem entire_product (cx : CX_ARTIN_HOLOMORPHY A) {r : ℕ}
    (u : Fin r → A.Object) (e : Fin r → ℕ) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
      ∀ s : ℂ, 1 < s.re → q s = ∏ i : Fin r, A.value (u i) s ^ e i := by
  choose E hE he using fun i => cx (u i)
  refine ⟨fun s => ∏ i : Fin r, E i s ^ e i, ?_, ?_⟩
  · exact Differentiable.fun_finsetProd fun i _ => (hE i).pow (e i)
  · intro s hs
    exact Finset.prod_congr rfl fun i _ => congrArg (fun z : ℂ => z ^ e i) (he i s hs)

theorem ArtinProduct.entire (p : ArtinProduct A K L) (cx : CX_ARTIN_HOLOMORPHY A) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * q s := by
  obtain ⟨r, u, e, identity⟩ := p
  obtain ⟨q, hq, he⟩ := entire_product cx u e
  refine ⟨q, hq, ?_⟩
  intro s hs
  rw [he s hs]
  exact identity s hs

theorem ArtinProduct.factor (p : ArtinProduct A K L) (cx : CX_ARTIN_HOLOMORPHY A) :
    PuncturedFactor K L := by
  obtain ⟨q, hq, he⟩ := p.entire cx
  exact ⟨q, hq.differentiableOn, he⟩

def TailProducts (T : Tower) (A : NativeArtinMeromorphicFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Embedded K →
    Nonempty (DedekindContinuation K) → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      (K →ₐ[ℚ] (T.stage j).K) → ArtinProduct A K (T.stage j).K

theorem tower_of_artin {T : Tower}
    (complete : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → Nonempty (FieldCompletion (T.stage j).K))
    (p : TailProducts T A) (cx : CX_ARTIN_HOLOMORPHY A) :
    TowerBackground T := by
  obtain ⟨B, hB⟩ := complete
  intro K fld nf hK hd
  obtain ⟨J, hJ⟩ := p K hK hd
  refine ⟨max B J, ?_⟩
  intro j hj i
  exact ⟨hB j ((le_max_left _ _).trans hj),
    (hJ j ((le_max_right _ _).trans hj) i).factor cx⟩

#print axioms entire_product
#print axioms ArtinProduct.entire
#print axioms ArtinProduct.factor
#print axioms tower_of_artin

end Secondgen.Admission.OddURH.O01

end
