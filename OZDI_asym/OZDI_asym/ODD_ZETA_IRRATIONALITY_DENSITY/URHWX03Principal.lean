import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Record

/-!
# WX-03. A necessary slot for every literal target field

A list made entirely of nonprincipal Dirichlet characters extends across
one, contradicting the nonzero Dedekind residue. Even for a one-object
arithmetic family the seven-field record can therefore be strictly weaker
than a provider with the literal reading.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH NumberField Filter Set DirichletCharacter
open scoped Topology

private theorem no_entire (d : LiteralDedekindValue) {P : ℂ → ℂ}
    (hp : Differentiable ℂ P) (h : ∀ s, InCriticalStrip s → d.val s = P s) : False := by
  obtain ⟨K, f, nf, D, he⟩ := d.property
  let _ : Field K := f
  let _ : NumberField K := nf
  obtain ⟨z, hz, hh⟩ := match_of_strip (a := d.val) (b := P) h
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hall : Set.EqOn d.val P ({1}ᶜ : Set ℂ) :=
    ((literal_holomorphic d).analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_frequently_eq
      (hp.differentiableOn.analyticOnNhd isOpen_compl_singleton) hc (strip_avoids_pole hz) hh
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hzeta : Tendsto (fun r : ℝ => ((r : ℂ) - 1) * dedekindZeta K r)
      (𝓝[>] (1 : ℝ)) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hzero : Tendsto (fun r : ℝ => ((r : ℂ) - 1) * P r) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, zero_mul] using
      (hr.sub_const 1).mul ((hp.continuous.tendsto 1).comp hr)
  apply Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  refine tendsto_nhds_unique hzeta (hzero.congr' ?_)
  refine eventually_nhdsWithin_of_forall fun r hr' => ?_
  have hne : (r : ℂ) ≠ 1 := fun e => (show 1 < r from hr').ne' (Complex.ofReal_injective e)
  change ((r : ℂ) - 1) * P r = ((r : ℂ) - 1) * dedekindZeta K r
  rw [← hall hne, ← he, D.euler_agreement r (show 1 < r from hr')]

namespace DirichletModel

variable {H : StripLFamily} (M : DirichletModel H)

/-- This applies also to fields outside the full cyclotomic levels. -/
theorem principal_slot {k : ℕ} (f : Fin k → H.Object) (d : LiteralDedekindValue)
    (h : ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (f i) s) :
    ∃ i, (M.label (f i)).χ = 1 := by
  by_contra! hn
  have ha (i : Fin k) : Differentiable ℂ (M.label (f i)).value := by
    let _ : NeZero (M.label (f i)).q := (M.label (f i)).nz
    exact differentiable_LFunction (hn i)
  refine no_entire d (P := fun s => ∏ i, (M.label (f i)).value s)
    (Differentiable.fun_finsetProd fun i _ => ha i) ?_
  exact fun s hs => (h s hs).trans (Finset.prod_congr rfl fun i _ => M.value (f i) hs)

theorem principal_of_literal (L : H.Object)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) :
    ∃ i, (M.label (P.factor L i)).χ = 1 :=
  M.principal_slot (P.factor L) (P.extension L) fun s hs =>
    (congrFun (hp (P.extension L)) s).symm.trans (P.product_identity L s hs)

end DirichletModel

private theorem some_nonzero (a : Label) : ∃ s, InCriticalStrip s ∧ a.value s ≠ 0 := by
  let _ : NeZero a.q := a.nz
  obtain ⟨D, _, ho⟩ := WX01.conductor_model a.χ
  obtain ⟨s, hs, hn⟩ := Cyclotomic.nonzero D
  obtain ⟨v, hv⟩ := ho.recover hs
  refine ⟨s, hs, fun hz => hn ?_⟩
  change a.χ.LFunction s = 0 at hz
  rw [hv, hz, mul_zero]

/-- A nonprincipal character modulo three, with no companions. -/
theorem record_without_literal :
    ∃ H : StripLFamily, Nonempty (DirichletModel H) ∧
      Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily H) ∧
      ¬ ∃ P : FiniteHeckeDedekindProduct literalDedekindFamily H,
        ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val := by
  let _ : Fact (2 < (3 : ℕ)) := ⟨by decide⟩
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (ZMod.neg_one_ne_one (n := 3))
  have hn : χ ≠ 1 := by
    intro he
    apply hχ
    rw [he]
    exact MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod 3))
  let a : Label := ⟨3, inferInstance, χ⟩
  let H : StripLFamily := {
    Object := Unit
    value := fun _ => a.value
    holomorphic := fun _ => a.regular.mono fun _ hs => strip_avoids_pole hs
    nonzero := fun _ => some_nonzero a }
  let M : DirichletModel H :=
    ⟨fun _ => a, fun _ => match_of_strip (a := a.value) (b := a.value) fun _ _ => rfl⟩
  refine ⟨H, ⟨M⟩, ⟨M.record⟩, ?_⟩
  rintro ⟨P, hp⟩
  obtain ⟨_, hi⟩ := M.principal_of_literal () P hp
  exact hn hi

end Secondgen.Admission.OddURH.WX03

end
