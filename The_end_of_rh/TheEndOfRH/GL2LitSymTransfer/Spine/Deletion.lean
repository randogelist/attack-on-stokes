import TheEndOfRH.GL2LitSymClassical.main

/-!
A single deleted Euler factor on the reflected interval.

The conditional hypothesis is the identity of reflected values before and
after deletion. The cancellation argument uses only continuity from the
left. In particular it works at 1/4 and at repeated old zeros.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField Classical Topology BigOperators

/-- Reciprocal polynomial at a good place with squared trace x. -/
def deletionQuartic (x T : ℝ) : ℝ :=
  1 - x*T + (2*x-2)*T^2 - x*T^3 + T^4

theorem deletionQuartic_pos {x T : ℝ} (hx : x ≤ 4) (hT : 1 < T) :
    0 < deletionQuartic x T := by
  have hp : 0 < (1-T)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hT.ne)
  have he : 1-(x-2)*T+T^2 = (1-T)^2 + (4-x)*T := by ring
  unfold deletionQuartic
  rw [← denominator, he]
  exact mul_pos hp (add_pos_of_pos_of_nonneg hp
    (mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans hT.le)))

theorem deletionQuartic_continuous (x : ℝ) {Q : ℝ} (hQ : 1 < Q) :
    Continuous (fun u : ℝ => deletionQuartic x (Q^u)) := by
  have h : Q ≠ 0 := (zero_lt_one.trans hQ).ne'
  unfold deletionQuartic
  fun_prop (disch := assumption)

/-- Cancel a common factor away from a point, then take the left limit.
The common factor itself may have a zero of arbitrary order at t. -/
theorem cancel_product_from_left {f g P : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hu : t ≤ 1/4)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) (1/4)))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) (1/4)))
    (hp : ∀ᶠ u in 𝓝[<] t, P u ≠ 0)
    (he : ∀ u ∈ Set.Icc (0 : ℝ) (1/4), f u * P u = g u * P u) :
    f t = g t := by
  have hid : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  have hin : ∀ᶠ u in 𝓝[<] t, u ∈ Set.Icc (0 : ℝ) (1/4) := by
    filter_upwards [hid.eventually (lt_mem_nhds ht), hlt] with u hl hr
    exact ⟨hl.le, hr.le.trans hu⟩
  have hi : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝[Set.Icc (0 : ℝ) (1/4)] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hid, hin⟩
  have hft : Tendsto f (𝓝[<] t) (𝓝 (f t)) := (hf t ⟨ht.le,hu⟩).tendsto.comp hi
  have hgt : Tendsto g (𝓝[<] t) (𝓝 (g t)) := (hg t ⟨ht.le,hu⟩).tendsto.comp hi
  have hfg : f =ᶠ[𝓝[<] t] g := by
    filter_upwards [hin, hp] with u hiu hpu
    exact mul_right_cancel₀ hpu (he u hiu)
  exact tendsto_nhds_unique (hft.congr' hfg) hgt

private theorem factor_left_ne (x t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, linearFactor x u ≠ 0 := by
  have hid : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  by_cases h : 2*x < t
  · filter_upwards [hid.eventually (lt_mem_nhds h)] with u hu
    exact fun hz => hu.ne (linearFactor_zero hz).2
  · have hlt : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
    filter_upwards [hlt] with u hu
    intro hz
    apply h
    rw [(linearFactor_zero hz).2]
    exact hu

private theorem product_left_ne {ι : Type*} (s : Finset ι) (x : ι → ℝ) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, (∏ i ∈ s, linearFactor (x i) u) ≠ 0 := by
  have hall : ∀ᶠ u in 𝓝[<] t, ∀ i ∈ s, linearFactor (x i) u ≠ 0 :=
    (eventually_all_finset s).mpr fun i _ => factor_left_ne (x i) t
  filter_upwards [hall] with u hu
  exact Finset.prod_ne_zero_iff.mpr hu

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K} {F G : CuspEigen K} {w : PrimePlace K}

theorem removedPolynomial_left_ne (D : Parameters K) (F : CuspEigen K) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, removedPolynomial D F u ≠ 0 := by
  filter_upwards [product_left_ne F.bad (fun v => thetaOn D F (.inl v)) t,
    product_left_ne Finset.univ (fun v => thetaOn D F (.inr v)) t] with u hf hi
  exact mul_ne_zero hf hi

theorem removedPolynomial_insert (D : Parameters K) (hw : w ∉ F.bad)
    (hb : G.bad = insert w F.bad) (hs : systemOf G = systemOf F) (u : ℝ) :
    removedPolynomial D G u =
      linearFactor (thetaOn D F (.inl w)) u * removedPolynomial D F u := by
  have hθ : thetaOn D G = thetaOn D F := congrArg D.theta hs
  unfold removedPolynomial
  rw [hθ, hb, Finset.prod_insert hw, mul_assoc]

/-- At each positive point the additional linear factor vanishes exactly
when the multiplier vanishes. The two regular parts may be different. -/
theorem reflected_insert_zero_iff (P R : RegularPart K) (hw : w ∉ F.bad)
    (hb : G.bad = insert w F.bad) (hs : systemOf G = systemOf F)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Set.Icc (0 : ℝ) (1/4)))
    (he : ∀ u ∈ Set.Icc (0 : ℝ) (1/4), reflected D G R u = H u * reflected D F P u)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    H t = 0 ↔ 2 * thetaOn D F (.inl w) = t := by
  let a := poleTotal F P.shape - 1
  let b := poleTotal G R.shape - 1
  let L := linearFactor (thetaOn D F (.inl w))
  let f := fun u : ℝ => H u * (u^a * P.W u)
  let g := fun u : ℝ => (u^b * R.W u) * L u
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) (1/4)) :=
    hH.mul (((continuous_id.pow a).continuousOn).mul P.cont)
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) (1/4)) :=
    (((continuous_id.pow b).continuousOn).mul R.cont).mul
      (linearFactor_continuous _).continuousOn
  have heq : f t = g t := by
    refine cancel_product_from_left ht hu hf hg (removedPolynomial_left_ne D F t) ?_
    intro u h
    have he' := he u h
    unfold reflected at he'
    rw [removedPolynomial_insert D hw hb hs] at he'
    dsimp [f, g, a, b, L]
    linear_combination -1 * he'
  change H t * (t^a * P.W t) = (t^b * R.W t) * L t at heq
  have h₁ := mul_ne_zero (pow_ne_zero a ht.ne') (P.nz t ⟨ht.le, hu⟩)
  have h₂ := mul_ne_zero (pow_ne_zero b ht.ne') (R.nz t ⟨ht.le, hu⟩)
  constructor
  · intro hz
    rw [hz, zero_mul] at heq
    have hl := (mul_eq_zero.mp heq.symm).resolve_left h₂
    exact (linearFactor_zero hl).2
  · intro hx
    have hp : 0 < thetaOn D F (.inl w) := by linarith only [ht, hx]
    have hl : L t = 0 := by simp [L, linearFactor, hp, hx]
    rw [hl, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_right h₁

/-- Reflected-value deletion is an explicit input. No exponent or local
Satake formula is included in this identity. -/
def ReflectedDeletion (D : Parameters K) (F G : CuspEigen K) (w : PrimePlace K)
    (P R : RegularPart K) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (1/4), reflected D G R t =
    deletionQuartic (‖eigenvalue F w‖^2) ((q w : ℝ)^t) * reflected D F P t

private theorem norm_gt_one (w : PrimePlace K) : (1 : ℝ) < q w := by
  exact_mod_cast (show 1 < q w from EulerBox.two_le_norm w)

theorem ReflectedDeletion.zero_iff {P R : RegularPart K}
    (he : ReflectedDeletion D F G w P R) (hw : w ∉ F.bad)
    (hb : G.bad = insert w F.bad) (hs : systemOf G = systemOf F)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    deletionQuartic (‖eigenvalue F w‖^2) ((q w : ℝ)^t) = 0 ↔
      2 * thetaOn D F (.inl w) = t :=
  reflected_insert_zero_iff P R hw hb hs
    (deletionQuartic_continuous _ (norm_gt_one w)).continuousOn he ht hu

/-- With a common exponent on the omitted places and w, a trace of
modulus at most two rules out every zero needed by the R07 grid. -/
theorem ReflectedDeletion.polynomial {P R : RegularPart K}
    (he : ReflectedDeletion D F G w P R) (hw : w ∉ F.bad)
    (hb : G.bad = insert w F.bad) (hs : systemOf G = systemOf F)
    (hsmall : ‖eigenvalue F w‖ ≤ 2)
    (hflat : ∀ v, omitted F v → thetaOn D F v = thetaOn D F (.inl w))
    (row : OneScale F (reflected D F P)) :
    ∀ᶠ n in atTop, PolynomialPass F n := by
  let C := buildComparison P row
  have hn : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), C.unitPart t ≠ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with hz | hp
    · rw [← hz]
      exact C.origin
    intro hz
    have hl : leading C.value t = 0 := by rw [C.factorization t ht, hz, mul_zero]
    obtain ⟨v, hv, hθ⟩ := C.divisor t hp ht.2 hl
    rw [hflat v hv] at hθ
    have hz' := (he.zero_iff hw hb hs hp ht.2).mpr hθ
    have hsq : ‖eigenvalue F w‖ ^ 2 ≤ 4 := by
      nlinarith only [hsmall, norm_nonneg (eigenvalue F w)]
    exact (deletionQuartic_pos hsq (Real.one_lt_rpow (norm_gt_one w) hp)).ne' hz'
  obtain ⟨c, hc, hlow⟩ := lower_of_unit C.continuous hn C.factorization
  have hpoly := eventually_polynomial C.order_lt hc (approximation C.expansions) hlow
  filter_upwards [eventually_ge_atTop 4, hpoly] with n hn' hh
  exact ⟨hn', hh⟩

end R07GL2.LitSym
end
