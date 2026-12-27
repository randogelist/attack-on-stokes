import FRONTIER10C.main

/-!
Differential field of centered jets. Lean 4.33.0 source draft.
Module FRONTIER10C.DifferentialFieldAlgebra in the FRONTIER10C package.
The single base import supplies E08. This module has no native build result.
The arbitrary-element independence argument is given separately on paper.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FRONTIER10C.DTA
noncomputable section

def origin : Path := fun _ => false
abbrev Branch := {w : Path // w ≠ origin}
abbrev Den := {m : ℕ // 2 ≤ m}
abbrev Factor := {r : ℕ // 1 ≤ r}
abbrev Label := (Den × Branch) × ℕ
abbrev Input := {x : ℝ // 0 < x ∧ x < 2 ∧ IsAlgebraic ℚ x}

def nextJet (i : Label) : Label := (i.1, i.2 + 1)

def stretch (r : Factor) (m : Den) : Den :=
  ⟨r.val * m.val, le_trans m.property (Nat.le_mul_of_pos_left _ r.property)⟩

def move (r : Factor) (i : Label) : Label := ((stretch r i.1.1, i.1.2), i.2)

theorem move_injective (r : Factor) : Function.Injective (move r) := by
  intro i j h
  have he : r.val * i.1.1.val = r.val * j.1.1.val :=
    congrArg (fun k : Label => k.1.1.val) h
  have hm : i.1.1 = j.1.1 := Subtype.ext (Nat.eq_of_mul_eq_mul_left r.property he)
  have hw := congrArg (fun k : Label => k.1.2) h
  have hj := congrArg (fun k : Label => k.2) h
  exact Prod.ext (Prod.ext hm hw) hj

theorem move_next (r : Factor) (i : Label) :
    move r (nextJet i) = nextJet (move r i) := rfl

def mulFactor (r s : Factor) : Factor :=
  ⟨r.val * s.val, Nat.mul_pos r.property s.property⟩

theorem move_mul (r s : Factor) (i : Label) :
    move r (move s i) = move (mulFactor r s) i := by
  have he : stretch r (stretch s i.1.1) = stretch (mulFactor r s) i.1.1 :=
    Subtype.ext (Nat.mul_assoc r.val s.val i.1.1.val).symm
  exact Prod.ext (Prod.ext he rfl) rfl

private theorem alg_div_nat {x : ℝ} (hx : IsAlgebraic ℚ x) (m : ℕ) :
    IsAlgebraic ℚ (x / (m : ℝ)) := by
  have hi : IsAlgebraic ℚ ((m : ℝ)⁻¹) := by
    simpa only [Rat.cast_inv, Rat.cast_natCast] using
      (isAlgebraic_ratCast ℚ ((m : ℚ)⁻¹) : IsAlgebraic ℚ (((m : ℚ)⁻¹ : ℚ) : ℝ))
  rw [div_eq_mul_inv]
  exact isAlgebraic_iff_isIntegral.mpr (hx.isIntegral.mul hi.isIntegral)

theorem den_pos (m : Den) : 0 < (m.val : ℝ) := by
  have h := m.property
  exact Nat.cast_pos.mpr (by omega)

def arg (t : Input) (m : Den) : Point := by
  have h : (2 : ℝ) ≤ m.val := by exact_mod_cast m.property
  exact ⟨t.val / m.val, div_pos t.property.1 (den_pos m),
    (div_lt_one (den_pos m)).mpr (lt_of_lt_of_le t.property.2.1 h),
    alg_div_nat t.property.2.2 _⟩

def rescale (r : Factor) (t : Input) : Input := by
  have h : (1 : ℝ) ≤ r.val := by exact_mod_cast r.property
  have hp := zero_lt_one.trans_le h
  exact ⟨t.val / r.val, div_pos t.property.1 hp,
    lt_of_le_of_lt (div_le_self t.property.1.le h) t.property.2.1,
    alg_div_nat t.property.2.2 _⟩

theorem arg_injective (t : Input) : Function.Injective (arg t) := by
  intro a b h
  have he : t.val / (a.val : ℝ) = t.val / (b.val : ℝ) := congrArg Subtype.val h
  have hm := (div_eq_div_iff (den_pos a).ne' (den_pos b).ne').mp he
  exact Subtype.ext (Nat.cast_injective (mul_left_cancel₀ t.property.1.ne' hm.symm))

def raw (x : ℝ) (i : Label) : ℝ :=
  value (x / i.1.1.val) (i.1.2.val, i.2) - value (x / i.1.1.val) (origin, i.2)

/-- The reference variables are sent to zero in the inverse substitution. -/
theorem independent (t : Input) : AlgebraicIndependent ℚ (raw t.val) := by
  classical
  let I := (Den × Path) × ℕ
  let idx : I → Coord × Point := fun i => ((i.1.2, i.2), arg t i.1.1)
  have hi : Function.Injective idx := by
    intro i j h
    exact Prod.ext (Prod.ext (arg_injective t (congrArg Prod.snd h))
      (congrArg (fun a : Coord × Point => a.1.1) h))
      (congrArg (fun a : Coord × Point => a.1.2) h)
  let y : I → ℝ := fun i => value (arg t i.1.1).val (i.1.2, i.2)
  have hall : AlgebraicIndependent ℚ (fun i : Coord × Point => value i.2.val i.1) :=
    Proof.E08
  have hy : AlgebraicIndependent ℚ y := hall.comp idx hi
  let f : Label → MvPolynomial I ℚ := fun i =>
    MvPolynomial.X ((i.1.1, i.1.2.val), i.2) - MvPolynomial.X ((i.1.1, origin), i.2)
  let g : I → MvPolynomial Label ℚ := fun i =>
    if h : i.1.2 ≠ origin then MvPolynomial.X ((i.1.1, ⟨i.1.2, h⟩), i.2) else 0
  have he (i : Label) : MvPolynomial.aeval y (f i) = raw t.val i := by
    simp only [f, map_sub, MvPolynomial.aeval_X] <;> rfl
  have inv (i : Label) : MvPolynomial.aeval g (f i) = MvPolynomial.X i := by
    rcases i with ⟨⟨m, ⟨w, hw⟩⟩, j⟩
    simp [f, g, hw]
  apply algebraicIndependent_iff.mpr
  intro P hP
  have hz : MvPolynomial.aeval y (MvPolynomial.aeval f P) = 0 := by
    rw [MvPolynomial.comp_aeval_apply]
    simp only [he]
    exact hP
  have hh := congrArg (MvPolynomial.aeval g)
    (hy.eq_zero_of_aeval_eq_zero (MvPolynomial.aeval f P) hz)
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hh
  simpa only [inv, MvPolynomial.aeval_X_left_apply] using hh

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false

abbrev RingPoly := MvPolynomial Label ℚ
abbrev K := FractionRing RingPoly

/-- A formal jet, viewed in the rational function field. -/
def gen (i : Label) : K :=
  algebraMap RingPoly K (MvPolynomial.X i)

/-- The polynomial derivation takes its values directly in the fraction field. -/
def polyD : Derivation ℚ RingPoly K :=
  MvPolynomial.mkDerivation ℚ (fun i : Label => gen (nextJet i))

/-- The differentials of a localization are obtained by extension of scalars. -/
private theorem fractionBaseChange :
    IsBaseChange K (KaehlerDifferential.map ℚ ℚ RingPoly K) := by
  letI : Algebra.FormallyEtale RingPoly K :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors RingPoly)
  exact KaehlerDifferential.isBaseChange_of_formallyEtale ℚ RingPoly K

private def differentialMap : KaehlerDifferential ℚ K →ₗ[K] K :=
  fractionBaseChange.lift polyD.liftKaehlerDifferential

private theorem differentialMap_poly (p : RingPoly) :
    differentialMap (KaehlerDifferential.D ℚ K (algebraMap RingPoly K p)) = polyD p := by
  rw [← KaehlerDifferential.map_D ℚ ℚ RingPoly K, differentialMap,
    IsBaseChange.lift_eq, Derivation.liftKaehlerDifferential_comp_D]

/-- Use the same rational action on the field as in its rational algebra.
The localization also provides an action on the underlying module. -/
scoped instance (priority := high) fieldRatModule : Module ℚ K := Algebra.toModule

private def viaDifferentials {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : KaehlerDifferential R A →ₗ[A] A) : Derivation R A A :=
  f.compDer (KaehlerDifferential.D R A)

/-- The derivation on the entire field, including rational quotients. -/
def D : Derivation ℚ K K :=
  viaDifferentials (R := ℚ) (A := K) differentialMap

theorem D_poly (p : RingPoly) : D (algebraMap RingPoly K p) = polyD p :=
  differentialMap_poly p

@[simp] theorem D_gen (i : Label) : D (gen i) = gen (nextJet i) := by
  unfold gen
  rw [D_poly, polyD, MvPolynomial.mkDerivation_X] <;> rfl

theorem D_rat (q : ℚ) : D (algebraMap ℚ K q) = 0 :=
  D.map_algebraMap q

theorem D_quotient (x y : K) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  rw [D.leibniz_div]
  simp only [smul_eq_mul, div_eq_mul_inv, inv_pow]
  ring

/-- Every rational function is a quotient of polynomials, so specifying the
jet shifts determines the derivation uniquely. -/
theorem D_unique (E : Derivation ℚ K K) (h : ∀ i, E (gen i) = gen (nextJet i)) :
    E = D := by
  have hp : E.compAlgebraMap RingPoly = D.compAlgebraMap RingPoly := by
    apply MvPolynomial.derivation_ext
    intro i
    exact (h i).trans (D_gen i).symm
  have he (p : RingPoly) : E (algebraMap RingPoly K p) = D (algebraMap RingPoly K p) :=
    Derivation.congr_fun hp p
  apply Derivation.ext
  intro x
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective RingPoly x
  rw [E.leibniz_div, D.leibniz_div, he, he]

private def overIntegers {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) : Derivation ℤ A A :=
  d.restrictScalars ℤ

/-- An opt-in differential ring structure. No global instance on fraction fields. -/
def fieldDifferential : Differential K :=
  ⟨overIntegers (R := ℚ) (A := K) D⟩

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
open MvPolynomial nonZeroDivisors
noncomputable section
set_option autoImplicit false

/-- An independent family specializes the entire fraction field. -/
def specialize (x : Label → ℝ) (hx : AlgebraicIndependent ℚ x) : K →+* ℝ :=
  IsFractionRing.lift (K := K) (g := (aeval x : RingPoly →ₐ[ℚ] ℝ).toRingHom)
    (algebraicIndependent_iff_injective_aeval.mp hx)

theorem specialize_injective (x : Label → ℝ) (hx : AlgebraicIndependent ℚ x) :
    Function.Injective (specialize x hx) :=
  (specialize x hx).injective

@[simp] theorem specialize_poly (x : Label → ℝ) (hx : AlgebraicIndependent ℚ x)
    (P : RingPoly) : specialize x hx (algebraMap RingPoly K P) = aeval x P := by
  unfold specialize
  rw [IsFractionRing.lift_algebraMap] <;> rfl

@[simp] theorem specialize_gen (x : Label → ℝ) (hx : AlgebraicIndependent ℚ x)
    (i : Label) : specialize x hx (gen i) = x i := by
  change specialize x hx (algebraMap RingPoly K (X i)) = x i
  rw [specialize_poly, aeval_X]

/-- The same numerator and nonzero denominator work at every independent
specialization. No specialization makes the denominator vanish. -/
theorem specialize_fraction (k : K) :
    ∃ P Q : RingPoly, Q ≠ 0 ∧
      ∀ (x : Label → ℝ) (hx : AlgebraicIndependent ℚ x),
        aeval x Q ≠ 0 ∧ specialize x hx k = aeval x P / aeval x Q := by
  obtain ⟨P, Q, hQ, hk⟩ := IsFractionRing.div_surjective RingPoly k
  have hn : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ
  refine ⟨P, Q, hn, fun x hx => ⟨fun h => hn (hx.eq_zero_of_aeval_eq_zero Q h), ?_⟩⟩
  rw [← hk, map_div₀, specialize_poly, specialize_poly]

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
open MvPolynomial
noncomputable section
set_option autoImplicit false

/-- Rational constants, generators, addition, multiplication and division
generate the field. The division step need only be shown for a nonzero divisor. -/
theorem field_induction {motive : K → Prop} (x : K)
    (rat : ∀ q : ℚ, motive (q : K))
    (var : ∀ i : Label, motive (gen i))
    (add : ∀ a b : K, motive a → motive b → motive (a + b))
    (mul : ∀ a b : K, motive a → motive b → motive (a * b))
    (div : ∀ a b : K, b ≠ 0 → motive a → motive b → motive (a / b)) :
    motive x := by
  have hp (p : RingPoly) : motive (algebraMap RingPoly K p) := by
    induction p using MvPolynomial.induction_on with
    | C q =>
      have he : algebraMap RingPoly K (C q) = (q : K) :=
        eq_ratCast ((algebraMap RingPoly K).comp (C : ℚ →+* RingPoly)) q
      rw [he]
      exact rat q
    | add a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact mul _ _ ha (var i)
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective RingPoly x
  exact div _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq) (hp p) (hp q)

/-- Field homomorphisms are determined by their values on the jet generators. -/
theorem ext_gen {F : Type} [Field F] (a b : K →+* F)
    (h : ∀ i : Label, a (gen i) = b (gen i)) : a = b := by
  apply RingHom.ext
  intro x
  refine field_induction (motive := fun y => a y = b y) x ?_ h ?_ ?_ ?_
  · intro q
    rw [map_ratCast, map_ratCast]
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]
  · intro u v hu hv
    rw [map_mul, map_mul, hu, hv]
  · intro u v _ hu hv
    rw [map_div₀, map_div₀, hu, hv]

private def movedPoly (r : Factor) : RingPoly →+* K :=
  (algebraMap RingPoly K).comp (rename (move r) : RingPoly →ₐ[ℚ] RingPoly).toRingHom

private theorem movedPoly_injective (r : Factor) : Function.Injective (movedPoly r) := by
  intro a b h
  apply MvPolynomial.rename_injective (move r) (move_injective r)
  exact IsFractionRing.injective RingPoly K h

/-- The shift acts by relabelling variables, then extending to fractions. -/
def shift (r : Factor) : K →+* K :=
  IsFractionRing.lift (K := K) (g := movedPoly r) (movedPoly_injective r)

theorem shift_injective (r : Factor) : Function.Injective (shift r) := (shift r).injective

@[simp] theorem shift_gen (r : Factor) (i : Label) :
    shift r (gen i) = gen (move r i) := by
  unfold gen shift
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap RingPoly K (rename (move r) (X i)) = _
  rw [rename_X]

/-- Commutation extends from the generator rule to every rational expression. -/
theorem D_shift (r : Factor) (x : K) : D (shift r x) = shift r (D x) := by
  refine field_induction (motive := fun y => D (shift r y) = shift r (D y)) x ?_ ?_ ?_ ?_ ?_
  · intro q
    have hd : D (q : K) = 0 := by
      rw [← eq_ratCast (algebraMap ℚ K) q]
      exact D.map_algebraMap q
    rw [map_ratCast, hd, map_zero]
  · intro i
    rw [shift_gen, D_gen, D_gen, shift_gen, move_next]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro a b ha hb
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ha, hb]
  · intro a b _ ha hb
    simp only [map_div₀, D_quotient, map_mul, map_sub, map_pow, ha, hb]

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false

private theorem scale_euler (w : Path) (j n : ℕ) {x : ℝ} (hx : 0 < x) :
    scale x (w,j+1) n / x =
      (marker w n : ℝ) ^ j * ((marker w n : ℝ) * x ^ (marker w n - 1)) := by
  change (marker w n : ℝ) ^ (j+1) * x ^ marker w n / x = _
  apply (div_eq_iff hx.ne').mpr
  have hp : x ^ (marker w n - 1) * x = x ^ marker w n := by
    rw [← pow_succ, Nat.sub_add_cancel (marker_pos w n)]
  rw [← hp, pow_succ (marker w n : ℝ) j]
  ring

/-- On the real interval (0,1), ordinary differentiation advances the Euler
order and introduces a factor 1/t. A larger radius controls the derivative
series uniformly all the way down to the open lower endpoint. -/
theorem hasDerivAt_value (w : Path) (j : ℕ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (fun x : ℝ => value x (w,j)) (value t (w,j+1) / t) t := by
  obtain ⟨r, htr, hr⟩ := exists_between hu
  have hr0 : 0 < r := ht.trans htr
  let g (n : ℕ) (x : ℝ) := scale x (w,j) (1+n)
  let g' (n : ℕ) (x : ℝ) := scale x (w,j+1) (1+n) / x
  let b (n : ℕ) := scale r (w,j+1) (1+n) / r
  have hb : Summable b := (tails_shift_summable r hr0 hr (w,j+1) 1).div_const r
  have hd (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo 0 r) : HasDerivAt (g n) (g' n x) x := by
    unfold g'
    rw [scale_euler w j (1+n) hx.1]
    exact (hasDerivAt_pow (marker w (1+n)) x).const_mul ((marker w (1+n) : ℝ) ^ j)
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo 0 r) : ‖g' n x‖ ≤ b n := by
    unfold g' b
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (tails_scale_pos x hx.1 (w,j+1) (1+n)) hx.1),
      scale_euler w j (1+n) hx.1, scale_euler w j (1+n) hr0]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le _) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hmem : t ∈ Set.Ioo 0 r := ⟨ht, htr⟩
  have hs : Summable (fun n => g n t) := tails_shift_summable t ht hu (w,j) 1
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hb
    isOpen_Ioo isPreconnected_Ioo hd hbound hmem hs hmem
  simpa only [g, g', value, tail, tsum_div_const] using h

/-- The Euler derivation on these analytic generators agrees with the jet shift. -/
theorem euler_value (w : Path) (j : ℕ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    t * deriv (fun x : ℝ => value x (w,j)) t = value t (w,j+1) := by
  rw [(hasDerivAt_value w j ht hu).deriv, mul_comm, div_mul_cancel₀ _ ht.ne']

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false

/-- An algebraic point in the open interval (0,2) evaluates the whole field. -/
def ev (t : Input) : K →+* ℝ := specialize (raw t.val) (independent t)

theorem ev_injective (t : Input) : Function.Injective (ev t) := (ev t).injective

@[simp] theorem ev_gen (t : Input) (i : Label) : ev t (gen i) = raw t.val i :=
  specialize_gen _ _ _

theorem ev_irrational (t : Input) (a : K) (ha : ∀ q : ℚ, a ≠ (q : K)) :
    Irrational (ev t a) := by
  rintro ⟨q, hq⟩
  apply ha q
  apply ev_injective t
  rw [map_ratCast]
  exact hq.symm

theorem shift_mul (r s : Factor) (a : K) :
    shift r (shift s a) = shift (mulFactor r s) a := by
  have he : (shift r).comp (shift s) = shift (mulFactor r s) := by
    apply ext_gen
    intro i
    rw [RingHom.comp_apply, shift_gen, shift_gen, shift_gen, move_mul]
  exact DFunLike.congr_fun he a

theorem ev_shift (t : Input) (r : Factor) (a : K) :
    ev t (shift r a) = ev (rescale r t) a := by
  have he : (ev t).comp (shift r) = ev (rescale r t) := by
    apply ext_gen
    intro i
    rw [RingHom.comp_apply, shift_gen, ev_gen, ev_gen]
    have hv : t.val / ((stretch r i.1.1).val : ℝ) =
        (rescale r t).val / (i.1.1.val : ℝ) := by
      change t.val / ((r.val * i.1.1.val : ℕ) : ℝ) = t.val / r.val / i.1.1.val
      rw [Nat.cast_mul, div_div]
    simp only [raw, move, hv]
  exact DFunLike.congr_fun he a

private theorem scaled_derivative (t : Input) (m : Den) (w : Path) (j : ℕ) :
    HasDerivAt (fun x : ℝ => value (x / m.val) (w, j))
      (value (t.val / m.val) (w, j+1) / t.val) t.val := by
  have ht := t.property.1.ne'
  have hm := (den_pos m).ne'
  have hf : HasDerivAt (fun x : ℝ => x / m.val) (1 / (m.val : ℝ)) t.val :=
    (hasDerivAt_id' t.val).div_const _
  have hu : 0 < t.val / m.val := (arg t m).property.1
  have hv : t.val / m.val < 1 := (arg t m).property.2.1
  have h := (hasDerivAt_value w j hu hv).comp t.val hf
  have he : value (t.val / m.val) (w, j+1) / (t.val / m.val) * (1 / (m.val : ℝ)) =
      value (t.val / m.val) (w, j+1) / t.val := by
    field_simp
  rw [he] at h
  exact h

theorem raw_derivative (t : Input) (i : Label) :
    HasDerivAt (fun x : ℝ => raw x i) (raw t.val (nextJet i) / t.val) t.val := by
  have h := (scaled_derivative t i.1.1 i.1.2.val i.2).sub
    (scaled_derivative t i.1.1 origin i.2)
  rw [← sub_div] at h
  exact h

/-- A single representative realizes a and its first Euler derivative at
every algebraic input. Its ordinary derivative is D(a) evaluated there, divided by t. -/
def Realized (a : K) : Prop :=
  ∃ f : ℝ → ℝ, (∀ t : Input, f t.val = ev t a) ∧
    ∀ t : Input, HasDerivAt f (ev t (D a) / t.val) t.val

theorem realize (a : K) : Realized a := by
  refine field_induction (motive := Realized) a ?_ ?_ ?_ ?_ ?_
  · intro q
    refine ⟨fun _ => (q : ℝ), fun t => (map_ratCast (ev t) q).symm, fun t => ?_⟩
    have hc : D (q : K) = 0 := by
      rw [← eq_ratCast (algebraMap ℚ K) q]
      exact D_rat q
    rw [hc, map_zero, zero_div]
    exact hasDerivAt_const _ _
  · intro i
    refine ⟨fun x => raw x i, fun t => (ev_gen t i).symm, fun t => ?_⟩
    rw [D_gen, ev_gen]
    exact raw_derivative t i
  · rintro a b ⟨f, hf, df⟩ ⟨g, hg, dg⟩
    refine ⟨f + g, fun t => ?_, fun t => ?_⟩
    · rw [Pi.add_apply, hf, hg, map_add]
    · rw [map_add, map_add, add_div]
      exact (df t).add (dg t)
  · rintro a b ⟨f, hf, df⟩ ⟨g, hg, dg⟩
    refine ⟨f * g, fun t => ?_, fun t => ?_⟩
    · rw [Pi.mul_apply, hf, hg, map_mul]
    · have h := (df t).mul (dg t)
      rw [hf, hg] at h
      have he : ev t (D (a * b)) / t.val =
          ev t (D a) / t.val * ev t b + ev t a * (ev t (D b) / t.val) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, div_eq_mul_inv]
        ring
      rw [he]
      exact h
  · rintro a b hb ⟨f, hf, df⟩ ⟨g, hg, dg⟩
    refine ⟨f / g, fun t => ?_, fun t => ?_⟩
    · rw [Pi.div_apply, hf, hg, map_div₀]
    · have hn : g t.val ≠ 0 := by
        rw [hg]
        exact fun h => hb (ev_injective t (h.trans (map_zero (ev t)).symm))
      have h := (df t).div (dg t) hn
      rw [hf, hg] at h
      have he : ev t (D (a / b)) / t.val =
          (ev t (D a) / t.val * ev t b - ev t a * (ev t (D b) / t.val)) / ev t b ^ 2 := by
        rw [D_quotient, map_div₀, map_sub, map_mul, map_mul, map_pow]
        simp only [div_eq_mul_inv]
        ring
      rw [he]
      exact h

theorem euler_realization (a : K) :
    ∃ f : ℝ → ℝ, ∀ t : Input, f t.val = ev t a ∧
      DifferentiableAt ℝ f t.val ∧ t.val * deriv f t.val = ev t (D a) := by
  obtain ⟨f, hf, hd⟩ := realize a
  refine ⟨f, fun t => ⟨hf t, (hd t).differentiableAt, ?_⟩⟩
  rw [(hd t).deriv, mul_comm, div_mul_cancel₀ _ t.property.1.ne']

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false

/-- Differentiate j times, then rescale the argument by a positive integer. -/
def orbit (a : K) (r : Factor) (j : ℕ) : K :=
  shift r (((D : K → K)^[j]) a)

theorem iter_gen (i : Label) (j : ℕ) :
    ((D : K → K)^[j]) (gen i) = gen (i.1, i.2 + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, D_gen] <;> rfl

theorem orbit_gen (i : Label) (r : Factor) (j : ℕ) :
    orbit (gen i) r j = gen (move r (i.1, i.2 + j)) := by
  rw [orbit, iter_gen, shift_gen]

theorem orbit_succ (a : K) (r : Factor) (j : ℕ) :
    D (orbit a r j) = orbit a r (j + 1) := by
  unfold orbit
  rw [D_shift, Function.iterate_succ_apply']

theorem orbit_eval (t : Input) (a : K) (r : Factor) (j : ℕ) :
    ev t (orbit a r j) = ev (rescale r t) (((D : K → K)^[j]) a) :=
  ev_shift t r _

def orbitLabel (m : Den) (j₀ : ℕ) (u : Branch × Factor × ℕ) : Label :=
  move u.2.1 ((m, u.1), j₀ + u.2.2)

theorem orbitLabel_injective (m : Den) (j₀ : ℕ) :
    Function.Injective (orbitLabel m j₀) := by
  intro u v e
  have he : u.2.1.val * m.val = v.2.1.val * m.val :=
    congrArg (fun i : Label => i.1.1.val) e
  have hm : 0 < m.val := lt_of_lt_of_le (by decide : 0 < 2) m.property
  have hr : u.2.1 = v.2.1 := Subtype.ext (Nat.eq_of_mul_eq_mul_right hm he)
  have hj : j₀ + u.2.2 = j₀ + v.2.2 := congrArg Prod.snd e
  exact Prod.ext (congrArg (fun i : Label => i.1.2) e)
    (Prod.ext hr (Nat.add_left_cancel hj))

/-- All paths, all integer rescalings and all derivative orders jointly,
at a common fixed starting denominator and a common initial order. -/
theorem generator_orbits (t : Input) (m : Den) (j₀ : ℕ) :
    AlgebraicIndependent ℚ (fun u : Branch × Factor × ℕ =>
      ev t (orbit (gen ((m, u.1), j₀)) u.2.1 u.2.2)) := by
  have he : (fun u : Branch × Factor × ℕ =>
      ev t (orbit (gen ((m, u.1), j₀)) u.2.1 u.2.2)) = raw t.val ∘ orbitLabel m j₀ := by
    funext u
    rw [orbit_gen, ev_gen] <;> rfl
  rw [he]
  exact (independent t).comp _ (orbitLabel_injective m j₀)

/-- The stronger arbitrary-element statement from the mathematical note.
This is a target definition, with no Lean proof claimed here. -/
def AllOrbits : Prop :=
  ∀ (t : Input) (a : K), (∀ q : ℚ, a ≠ (q : K)) →
    AlgebraicIndependent ℚ (fun u : Factor × ℕ => ev t (orbit a u.1 u.2))

/-- A direct consequence of the stronger endpoint, explicitly conditional. -/
theorem orbit_transcendental (h : AllOrbits) (t : Input) (a : K)
    (ha : ∀ q : ℚ, a ≠ (q : K)) (r : Factor) (j : ℕ) :
    Transcendental ℚ (ev t (orbit a r j)) :=
  (h t a ha).transcendental (r, j)

end
end FRONTIER10C.DTA
