import OZDI_asym.Spine.Leading
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Transport finite families of order-zero shifts

The shift parameter becomes the outer polynomial variable. The remaining
variables are sent to distinct order-zero jet coordinates. Substituting
the outer variable back into the coefficient ring gives a left inverse.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

def pack (d : ℕ) :
    MvPolynomial (Fin (d + 1)) (Polynomial ℂ) →+* Polynomial Test :=
  MvPolynomial.eval₂Hom
    (Polynomial.mapRingHom (MvPolynomial.C : ℂ →+* Test))
    (fun k : Fin (d + 1) => Polynomial.C (MvPolynomial.X (k.val, 0)))

/-- It suffices to check a substitution on scalars, the shift parameter
and each of the d + 1 jet coordinates. -/
private theorem pack_substitution {d : ℕ} {S : Type} [CommRing S]
    (f : Test →+* S) (x : S)
    (g : MvPolynomial (Fin (d + 1)) (Polynomial ℂ) →+* S)
    (hc : ∀ c : ℂ, f (MvPolynomial.C c) = g (MvPolynomial.C (Polynomial.C c)))
    (hx : x = g (MvPolynomial.C Polynomial.X))
    (hk : ∀ k : Fin (d + 1), f (MvPolynomial.X (k.val, 0)) = g (MvPolynomial.X k))
    (P : MvPolynomial (Fin (d + 1)) (Polynomial ℂ)) :
    Polynomial.eval₂ f x (pack d P) = g P := by
  suffices h : (Polynomial.eval₂RingHom f x).comp (pack d) = g from
    RingHom.congr_fun h P
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, pack, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      exact hc c
    · simp only [RingHom.comp_apply, pack, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
      exact hx
  · intro k
    simp only [RingHom.comp_apply, pack, MvPolynomial.eval₂Hom_X',
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact hk k

private def unpackCoeff (d : ℕ) :
    Test →+* MvPolynomial (Fin (d + 1)) (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Polynomial.C : ℂ →+* Polynomial ℂ))
    (fun i : Index => if h : i.1 < d + 1 then MvPolynomial.X ⟨i.1, h⟩ else 0)

theorem pack_ne_zero {d : ℕ} {P : MvPolynomial (Fin (d + 1)) (Polynomial ℂ)}
    (hp : P ≠ 0) : pack d P ≠ 0 := by
  have he : Polynomial.eval₂ (unpackCoeff d) (MvPolynomial.C Polynomial.X) (pack d P) = P := by
    refine pack_substitution (d := d) (unpackCoeff d) (MvPolynomial.C Polynomial.X)
      (RingHom.id _) ?_ rfl ?_ P
    · intro c
      simp only [unpackCoeff, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.id_apply]
    · intro k
      simp only [unpackCoeff, MvPolynomial.eval₂Hom_X', dif_pos k.isLt, RingHom.id_apply]
  intro hz
  apply hp
  rw [← he, hz, Polynomial.eval₂_zero]

theorem pack_eval {d : ℕ} (P : MvPolynomial (Fin (d + 1)) (Polynomial ℂ)) (r : ℕ) :
    Polynomial.eval₂ (MvPolynomial.aeval (shiftedJet r) : Test →ₐ[ℂ] ℂ).toRingHom
        (r : ℂ) (pack d P) =
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom (r : ℂ))
        (fun k : Fin (d + 1) => riemannZeta ((2 * (r + k.val) + 3 : ℕ) : ℂ)) P := by
  refine pack_substitution (d := d)
    (MvPolynomial.aeval (shiftedJet r) : Test →ₐ[ℂ] ℂ).toRingHom (r : ℂ)
    (MvPolynomial.eval₂Hom (Polynomial.evalRingHom (r : ℂ))
      (fun k : Fin (d + 1) => riemannZeta ((2 * (r + k.val) + 3 : ℕ) : ℂ)))
    ?_ ?_ ?_ P
  · intro c
    rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    change MvPolynomial.aeval (shiftedJet r) (MvPolynomial.C c : Test) = c
    simp
  · rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  · intro k
    rw [MvPolynomial.eval₂Hom_X']
    change MvPolynomial.aeval (shiftedJet r) (MvPolynomial.X (k.val, 0) : Test) = _
    rw [MvPolynomial.aeval_X, Nat.add_comm r k.val]
    simp [shiftedJet, zetaJet]

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
