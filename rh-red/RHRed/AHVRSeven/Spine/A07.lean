import Lib.Cyclotomic.OddSha.OddShaBound

/-!
A07 adapts Lib/Cyclotomic/OddSha/OddShaBound.lean in the compact GRH proof
by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC.
See that project's LICENSE and NOTICE (Apache 2.0).

Use the detecting-point construction and retain the class-number factor
in its common bound. The prime, ring, and twist quantifiers are uniform.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace RHRed.AHVRSeven

open Function Ideal NeZero IsCyclotomicExtension.Rat IsDedekindDomain.HeightOneSpectrum
open Nat DirichletCharacter Finset IsDiscreteValuationRing MulAut NumberField Pointwise

attribute [local simp] smul_sum classNumber_ne_zero cycInv mul_assoc smul_smul smul_sub tateTwist

/-- The detecting-point integer can be chosen divisible by the class number. -/
theorem A07_divisible N t [NeZero N] E [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (h : ∀ x, algebraMap E Ω x ∈ cycloField N) : ∃ X ≠ 0, classNumber E ∣ X ∧ X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber
  E ∧ ∀ l [_L : ThePrime l] O [CommRing O] [PadicIntegerRing O l], HasEnoughRootsOfUnity O
  (Monoid.exponent (ZMod N)ˣ) → ∀ e < t, ∀ n, Module.length O (shaOdd l E O e n) ≤ addVal O X := by
  choose! X hX hk hS using exists_isStickelbergerBound N
  generalize hy : _ + 3 = y
  let Y e := 4 * φ N * (4 * X e * X e)
  use (Ioo 0 t).prod Y ^ y ^ 20 * classNumber E, by simp [Y, ne, prod_eq_zero_iff]; grind,
    dvd_mul_left _ _, by
      simp_rw [Y, ← mul_assoc]
      grw [hk, show _ + _ ≤ y by grind, (?_ : _ * 4 ≤ 2 ^ (2 * y ^ 6)), prod_const, card_Ioo,
        (?_ : _ - 1 ≤ y)] <;> ring_nf <;> grind [Nat.lt_two_pow_self, totient_le]
  introv _ _; obtain rfl | he := eq_or_ne e 0
  · choose _ _ _ _ _ d R using exists_detecting_points_hom Gal(Ω/E) ∅ 0 (by simp [iInf_of_isEmpty])
    refine .trans (And.elim (length_le_of_detecting_points (.funUnique ..)) (forall₂_and.1 fun z h ↦
      R ?_ ?_ ?_ ?_)) (addVal_le_iff_dvd.2 (d.trans (by simp)).natCast) <;> simp [shaOdd,
      mem_selmerModule_iff, shaLocalSet, inertiaAbove, placesDividing] at h <;> grind
      [FinPlace.isPlaceOver_placeOver, IsPlaceOver.valuation_natCast_lt_one_iff]
  let ι := MulSemiringAction.toAlgAut Gal(Ω/E) ℚ Ω
  obtain ⟨hS, ⟨j, -⟩, hN, hE, p, hp, H⟩ := hS e he, isClosedEmbedding_galois_restrict ι, (fun g k ↦
      ⟨⟨_, g.2, g.3, (h · ⟨g, k⟩)⟩, rfl⟩ : _ ≤ ι.range), (by tauto : cycChar Ω l = (cycChar Ω
    l).comp ι ∧ ∀ g, ι (conjGal g) = cmConj * ι g * cmConj), exists_detecting_points_cocycles h l
  choose S hs using cycCharMod_surjective N
  let s := (S · / S 1)
  choose b hb using fun u g ↦ hN («conj» u («conj» cmConj g * g⁻¹)) (by simp [mul_left_comm])
  choose hZ hΦ using fun {x} (m : x ∈ shaOdd l E O e n) ↦ have a := mem_selmerModule_iff.1 m.2
    have hA u g k w (e : ι (b u g * k) = ι w := by simp [*]) : x (b u g) = x w - x k := by
      simp [*, ← j.1.2 e]
    let T ψ u g := (cycPowDirichlet (N := N) l e ψ u).1 • x (b u g) ()
    let z ψ := ∑ t, T ψ (s t)
    have hZ ψ : z ψ ∈ component l e ψ _ := ⟨_root_.sum_mem fun _ _ ↦ .comp (m.2.2.comp_continuous
      (by simp [j.continuous_iff, Function.comp_def, *]; fun_prop)) (_ • · _), fun g k ↦ by
      have hT {v} w (h : w / v ∈ cycloGalGroup N) : T ψ w k = T ψ v k := by
        obtain ⟨u, rfl⟩ := by simpa [eq_div_iff_mul_eq'] using hN _ h
        simp_all [T, cycPowDirichlet, hA v k u⁻¹ (u⁻¹ * b (ι u * v) k)]; ring_nf
      simp [z, T, mul_left_comm,
        ← Fintype.sum_equiv (.mulRight (cycCharMod Ω N g)) _ (fun t ↦ T ψ (s t)
        k) fun t ↦ hT (s t * g) (by simp [s, *]), fun u ↦ hA u g (b (u * g) k) (b u (g * k))], by
      rintro g (_|⟨h, d⟩); simp [z, T, *, hA _ cmConj 1 1]
      choose w e using fun u ↦ hN («conj» u g) (by simpa)
      have k u : x (w u) = 0 := d.rec (fun ⟨_, p, _, n, i⟩ ↦ a.2.1 _ ((n.smul u).exists_above.imp
        fun _ ⟨b, o⟩ ↦ ⟨by simpa [← o, placesDividing] using p, _, b, (e u).symm.subst (i.conj u)⟩))
        fun ⟨A, p, i, a⟩ ↦ m.1.1 _ ⟨u • A, by simpa using (val_smul_lt_one u).2 p, if_neg he ▸
        ⟨(e u).symm.subst (conj_mem_decompGroup_smul i), by simp [*]⟩⟩
      simp [z, T, *, fun t ↦ hA t g (w t) (w (t * cmConj))]⟩; And.intro hZ
    fun (h : ∀ ψ, cycPowDirichlet l e ψ cmConj = -1 → z ψ = 0) g () ↦ show (4 * φ N) • x g () = 0 by
      have := mul_eq_one_iff_inv_eq.1 isComplexConj_cmConj.mul_self
      linear_combination (norm :=
        (simp [sum_characters_eq, cast_smul_eq_nsmul, z, T, s, *, cycPowDirichlet,
       ← sum_smul, ← mul_sum, sum_comm, -hE, fun g ↦ hA 1 (ι g) g (conjGal g)]; ring))
       Fintype.sum_congr (z · (ι (conjGal g))) (z · (ι g)) (fun ψ ↦ by
       cases (cycPowDirichlet l e ψ cmConj).inv_eq_self_iff.1 (by grind) <;> simp [(hZ
         ψ).2.symm, *]) + 2 * φ N * congrFun₂ ((Submodule.mem_iInf _).1 m.1.2 he) g ()
  by_contra C; have K {ι} [Fintype ι] (p : ι → _) c H :=
    C (.trans (length_le_of_detecting_points (.funUnique ..)
    (fun z h i ↦ (mul_smul ..).trans (funext (hΦ (nsmul_mem h _) (fun ψ k ↦ by simpa [funext_iff]
    using (nsmul_component_eq_zero hS k he (hZ h _))) (p i)))) H) (addVal_le_iff_dvd.2 (prod_const
    (Y e) ▸ (pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem Y (by grind)) c).mul_right _).natCast))
  have := mt (Fintype.card_coe p ▸ hp y (by omega)) (K (↑) · (H · ·.2 ∘ Subtype.forall.1))
  choose! γ hγ using (exists_detecting_points_component (O :=
    O) (ψ := ·) hS · he (hX e he) (by nlinarith))
  refine K (fun (t, ψ, i) ↦ b (s t) (γ ψ i)) ?_ fun z h k ↦ (nsmul_eq_zero_iff_of_coprime (.pow_left
    n (coprime_of_lt_prime out ?_ _L.out))).1 ⟨funext₂ ?_, funext₂ (hΦ h (hγ · · _ (hZ h _) ?_))⟩
  simp [by simpa using sum_characters_eq O (n := N) 1]; grw [(?_ : φ _ ≤ y),
    factorization_le_of_le_pow ((hk _ he).trans ?_), add_one_le_of_lt (?_ : y ^ 6 < y ^ 18)]
  all_goals (try gcongr) <;> first | nlinarith [N.totient_le] | simp [↓nsmul_quot_eq_zero, k (_, _,
    _)]

/-- The class-number quotient has a finite bound independent of E. -/
theorem A07_quotient N t [NeZero N] E [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (h : ∀ x, algebraMap E Ω x ∈ cycloField N) : ∃ c : ℕ, c ≠ 0 ∧ c ≤ 2 ^ (4 * (N + t + 3) ^ 27) ∧
  ∀ l [_L : ThePrime l] O [CommRing O] [PadicIntegerRing O l], HasEnoughRootsOfUnity O
  (Monoid.exponent (ZMod N)ˣ) → ∀ e < t, ∀ n, Module.length O (shaOdd l E O e n) ≤ addVal O ((c * classNumber E : ℕ) : O) := by
  obtain ⟨X, hX, ⟨c, hc⟩, hsize, hall⟩ := A07_divisible N t E h
  rw [mul_comm] at hc
  subst X
  refine ⟨c, ?_, ?_, hall⟩
  · intro hzero
    exact hX (by rw [hzero, zero_mul])
  · exact le_of_mul_le_mul_right hsize (Nat.pos_of_ne_zero (by simp))

/-- Restore the common integer required by A07. -/
theorem A07 N t [NeZero N] E [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (h : ∀ x, algebraMap E Ω x ∈ cycloField N) : ∃ X ≠ 0, X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber
  E ∧ ∀ l [_L : ThePrime l] O [CommRing O] [PadicIntegerRing O l], HasEnoughRootsOfUnity O
  (Monoid.exponent (ZMod N)ˣ) → ∀ e < t, ∀ n, Module.length O (shaOdd l E O e n) ≤ addVal O X := by
  obtain ⟨c, hc, hsize, hall⟩ := A07_quotient N t E h
  exact ⟨c * classNumber E, mul_ne_zero hc (by simp), Nat.mul_le_mul_right _ hsize, hall⟩

end RHRed.AHVRSeven
