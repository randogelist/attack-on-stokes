import TheEndOfRH.LiteratureRH.Descent.ArtinPositive

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinCancellation
open ProviderRH07 ProviderRH08 ProviderRH07Euler ArtinJoint

theorem regroup {n : ℕ} (a v : Fin n → ℤ) (key : Fin n → Fin n)
    (same : ∀ i, v i = v (key i))
    (net : ∀ j, 0 ≤ ∑ i, if key i = j then a i else 0)
    (hv : ∀ i, 0 ≤ v i) : 0 ≤ ∑ i, a i * v i := by
  have he : (∑ j, (∑ i, if key i = j then a i else 0) * v j) =
      ∑ i, a i * v i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (key i)]
    · rw [if_pos (rfl : key i = key i), ← same i]
    · intro j _ hj
      rw [if_neg (Ne.symm hj), zero_mul]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  rw [← he]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (net j) (hv j)

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

def Grouped (H : StripLFamily) (E : Euler H B) (b : B.Object) : Prop :=
  ∃ key : Fin (E.count b) → Fin (E.count b),
    (∀ i (s : ℂ), 1 < s.re →
      H.value (E.factors b i) s = H.value (E.factors b (key i)) s) ∧
    ∀ j, 0 ≤ ∑ i, if key i = j then E.exponent b i else 0

def Effective (D : Realization F A B) (E : Euler F.finiteHecke B) : Prop :=
  ∀ L, A.irreducibleNontrivial L → Grouped F.finiteHecke E (D.readout.embed (D.index L))

theorem noPoles (D : Realization F A B) (E : Euler F.finiteHecke B)
    (h : Effective D E) : NoPoles D := by
  intro L hL s hs
  let b := D.readout.embed (D.index L)
  obtain ⟨key, same, net⟩ := h L hL
  rw [(brauer (factorization E) D.readout).signed_identity (D.index L) s hs]
  let v := fun i => (meromorphicOrderAt (F.finiteHecke.value (E.factors b i)) s).untop₀
  refine regroup (E.exponent b) v key ?_ net ?_
  · intro i
    have hg := germs (E.hecke b i) (E.hecke b (key i)) (same i) s
    exact congrArg (fun x : WithTop ℤ => x.untop₀) (meromorphicOrderAt_congr hg)
  · intro i
    exact ArtinPositive.order_nonneg F.finiteHecke (E.factors b i) s hs

theorem entire (D : Realization F A B) (E : Euler F.finiteHecke B)
    (h : Effective D E) : CX_RH08 A :=
  (entire_iff D).mpr (noPoles D E h)

#print axioms regroup
#print axioms noPoles
#print axioms entire
end TheEndOfRH.LiteratureRH.Descent.ArtinCancellation
