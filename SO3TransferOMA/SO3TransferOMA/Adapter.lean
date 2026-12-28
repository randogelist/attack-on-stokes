import OMAStatements.S_wpc_langlands_functoriality
import Mathlib

/-!
# A nonempty counterexample to the universal transfer predicate

Problem wpc-langlands-functoriality, statement by @theopavlove
https://lefttosolve.com/p/wpc-langlands-functoriality

The public proof by @pankajarm uses an empty target. Here the source is
a trivial character and the target includes the constant SO(3) system.
There are infinitely many places. Each target is unramified outside a
finite set, yet has only finitely many parameter matches. The obstruction
comes from polynomial moments and a fixed finite extension of ℚ.

The endpoint is about the stated FunctorialityData predicate. Its fields
do not require a realization by automorphic representations. No such
identification or refutation of classical functoriality is asserted.

The dependency modules come from the native SO3Transfer r3 build at
986f081e37633c26620dce064ce1b9466de1da5a. The statement is pinned for comparison at
41d738744eb895794618c6f692c0dcbf9744d41a. This file requires the upstream
statement module and Mathlib. It has not been compiled or submitted.
-/

/-!
# The rational matrix obstruction for the compact SO(3) example

A fixed nonzero complex vector can have eigenvalue ±√p for a rational
matrix at only finitely many primes p, even if the matrix varies with p.
For the geometric application the rational matrix represents Tₚ / 2 on
a fixed list of polynomial moments. The theorem `finite_half` accepts
the original matrix for Tₚ. The passage from adelic forms to these
matrices is outside this file.
-/

noncomputable section

namespace SO3Hecke

private theorem prime_eq_of_product_rat {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (r : ℚ) (hr : (r : ℂ)^2 = (p : ℂ) * (q : ℂ)) : p = q := by
  have hs : IsSquare (p * q) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨r, ?_⟩
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_natCast, Nat.cast_mul, Rat.cast_mul, ← sq (r : ℂ), hr]
  obtain ⟨k, hk⟩ := hs
  have hpk : p ∣ k := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [sq, ← hk]
    exact ⟨q, rfl⟩
  obtain ⟨u, hu⟩ := hpk
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  refine ⟨u * u, ?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  rw [hk, hu]
  ac_rfl

/-- All conjugates coincide, so the common value is the average trace. -/
private theorem rational_of_embeddings {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] (x : K) (z : ℂ)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, σ x = z) : ∃ r : ℚ, algebraMap ℚ ℂ r = z := by
  classical
  letI : Nonempty (K →ₐ[ℚ] ℂ) := ⟨K.val⟩
  have hn : (Fintype.card (K →ₐ[ℚ] ℂ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  refine ⟨Algebra.trace ℚ K x / (Fintype.card (K →ₐ[ℚ] ℂ) : ℚ), ?_⟩
  rw [map_div₀, map_natCast, div_eq_iff hn, trace_eq_sum_embeddings ℂ (x := x)]
  calc
    _ = ∑ _σ : K →ₐ[ℚ] ℂ, z := Finset.sum_congr rfl fun σ _ => h σ
    _ = z * (Fintype.card (K →ₐ[ℚ] ℂ) : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Every embedding either fixes or negates the chosen square root.
Two primes with the same signs have rational square-root product. -/
theorem finite_prime_squares (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    {p : ℕ | p.Prime ∧ ∃ x : K, x^2 = (p : K)}.Finite := by
  classical
  let S := {p : ℕ | p.Prime ∧ ∃ x : K, x^2 = (p : K)}
  have ex : ∀ p : S, ∃ x : K, x^2 = (p.val : K) := fun p => p.property.2
  choose x hx using ex
  let sign : S → (K →ₐ[ℚ] ℂ) → Bool :=
    fun p σ => decide (σ (x p) = K.val (x p))
  have hs (p : S) (σ : K →ₐ[ℚ] ℂ) : (σ (x p))^2 = (p.val : ℂ) := by
    rw [← map_pow, hx, map_natCast]
  have hinj : Function.Injective sign := by
    intro p q e
    have same (σ : K →ₐ[ℚ] ℂ) :
        σ (x p * x q) = K.val (x p) * K.val (x q) := by
      have he : σ (x p) = K.val (x p) ↔ σ (x q) = K.val (x q) := by
        have g : decide (σ (x p) = K.val (x p)) =
            decide (σ (x q) = K.val (x q)) := congrFun e σ
        have t : decide (σ (x p) = K.val (x p)) = true ↔
            decide (σ (x q) = K.val (x q)) = true := by rw [g]
        simpa only [decide_eq_true_eq] using t
      rw [map_mul]
      by_cases ep : σ (x p) = K.val (x p)
      · rw [ep, he.mp ep]
      · have en (i : S) (hi : σ (x i) ≠ K.val (x i)) :
            σ (x i) = -K.val (x i) := by
          have z : (σ (x i))^2 = (K.val (x i))^2 :=
            (hs i σ).trans (hs i K.val).symm
          exact (sq_eq_sq_iff_eq_or_eq_neg.mp z).resolve_left hi
        rw [en p ep, en q (mt he.mpr ep), neg_mul_neg]
    obtain ⟨r, hr⟩ := rational_of_embeddings (K := K) (x p * x q) _ same
    apply Subtype.ext
    apply prime_eq_of_product_rat p.property.1 q.property.1 r
    change (algebraMap ℚ ℂ r)^2 = (p.val : ℂ) * (q.val : ℂ)
    rw [hr, mul_pow]
    exact congrArg₂ (fun a b : ℂ => a * b) (hs p K.val) (hs q K.val)
  exact Set.finite_coe_iff.mp (Finite.of_injective sign hinj)

/-- The scalars preserving a finite rational space form a field.
A nonzero such scalar acts injectively and hence surjectively. -/
private def stabilizerField (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W] :
    IntermediateField ℚ ℂ where
  carrier := {a : ℂ | ∀ w ∈ W, a * w ∈ W}
  zero_mem' := by intro w _; simp
  one_mem' := by intro w hw; simpa using hw
  add_mem' := by
    intro a b ha hb
    change ∀ w ∈ W, a * w ∈ W at ha
    change ∀ w ∈ W, b * w ∈ W at hb
    intro w hw
    rw [add_mul]
    exact W.add_mem (ha w hw) (hb w hw)
  mul_mem' := by
    intro a b ha hb
    change ∀ w ∈ W, a * w ∈ W at ha
    change ∀ w ∈ W, b * w ∈ W at hb
    intro w hw
    rw [mul_assoc]
    exact ha _ (hb w hw)
  algebraMap_mem' := by
    intro r w hw
    rw [← Algebra.smul_def]
    exact W.smul_mem r hw
  inv_mem' := by
    intro a ha w hw
    change ∀ u ∈ W, a * u ∈ W at ha
    by_cases h : a = 0
    · simp [h]
    let m : W →ₗ[ℚ] W :=
      { toFun := fun u => ⟨a * (u : ℂ), ha _ u.property⟩
        map_add' := by
          intro u v
          apply Subtype.ext
          exact mul_add a (u : ℂ) (v : ℂ)
        map_smul' := by
          intro r u
          apply Subtype.ext
          change a * (r • (u : ℂ)) = r • (a * (u : ℂ))
          rw [mul_smul_comm] }
    have hm : Function.Injective m := by
      intro u v e
      have he : a * (u : ℂ) = a * (v : ℂ) :=
        congrArg (fun z : W => (z : ℂ)) e
      exact Subtype.ext (mul_left_cancel₀ h he)
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hm ⟨w, hw⟩
    have hu' : a * (u : ℂ) = w := congrArg (fun z : W => (z : ℂ)) hu
    rw [← hu', inv_mul_cancel_left₀ h]
    exact u.property

private theorem stabilizer_finite (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (w : ℂ) (hw : w ∈ W) (hne : w ≠ 0) :
    FiniteDimensional ℚ (stabilizerField W) := by
  let K := stabilizerField W
  let ev : K →ₗ[ℚ] W :=
    { toFun := fun a => ⟨(a : ℂ) * w, by
        have ha : ∀ u ∈ W, (a : ℂ) * u ∈ W := a.property
        exact ha w hw⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact add_mul (a : ℂ) (b : ℂ) w
      map_smul' := by
        intro r a
        apply Subtype.ext
        change (r • (a : ℂ)) * w = r • ((a : ℂ) * w)
        rw [smul_mul_assoc] }
  apply FiniteDimensional.of_injective ev
  intro a b e
  have he : (a : ℂ) * w = (b : ℂ) * w :=
    congrArg (fun z : W => (z : ℂ)) e
  exact Subtype.ext (mul_right_cancel₀ hne he)

variable {ι : Type*} [Fintype ι]

/-- A rational matrix acts on the fixed complex vector with eigenvalue
whose square is p. In the application use half the unnormalized Hecke operator. -/
def Hit (v : ι → ℂ) (p : ℕ) : Prop :=
  ∃ (A : ι → ι → ℚ) (t : ℂ), t^2 = (p : ℂ) ∧
    ∀ i, ∑ j, (A i j : ℂ) * v j = t * v i

theorem finite_hits (v : ι → ℂ) (hv : ∃ i, v i ≠ 0) :
    {p : ℕ | p.Prime ∧ Hit v p}.Finite := by
  classical
  let W := Submodule.span ℚ (Set.range v)
  have gen (i : ι) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  letI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  obtain ⟨i₀, hi₀⟩ := hv
  let K := stabilizerField W
  letI : FiniteDimensional ℚ K := stabilizer_finite W (v i₀) (gen i₀) hi₀
  apply (finite_prime_squares K).subset
  rintro p ⟨hp, A, t, ht, he⟩
  have hstab : t ∈ K := by
    change ∀ w ∈ Submodule.span ℚ (Set.range v), t * w ∈ W
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      rw [← he i]
      apply W.sum_mem
      intro j _
      have hj := W.smul_mem (A i j) (gen j)
      rw [Algebra.smul_def] at hj
      exact hj
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact W.smul_mem r hx
  refine ⟨hp, ⟨t, hstab⟩, ?_⟩
  apply K.val.injective
  rw [map_pow, map_natCast]
  exact ht

/-- For a fixed nonzero vector, only finitely many primes can have
a rational matrix with eigenvalue `l` on this vector and `(l / 2)^2 = p`. -/
theorem finite_half (v : ι → ℂ) (hv : ∃ i, v i ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ (B : ι → ι → ℚ) (l : ℂ),
      (l / 2)^2 = (p : ℂ) ∧ ∀ i, ∑ j, (B i j : ℂ) * v j = l * v i}.Finite := by
  apply (finite_hits v hv).subset
  rintro p ⟨hp, B, l, hl, he⟩
  refine ⟨hp, (fun i j => B i j / 2), l / 2, hl, ?_⟩
  intro i
  calc
    _ = (∑ j, (B i j : ℂ) * v j) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Rat.cast_div, Rat.cast_ofNat]
      ring
    _ = (l / 2) * v i := by rw [he i]; ring

/-- Even allowing all primes in a fixed finite exceptional set to be omitted,
the required matching of Hecke eigenvalues is impossible. -/
theorem no_cofinite_transfer (v : ι → ℂ) (hv : ∃ i, v i ≠ 0) :
    ¬ ∃ S : Set ℕ, S.Finite ∧ ∀ p : ℕ, p.Prime → p ∉ S → Hit v p := by
  rintro ⟨S, hS, h⟩
  apply Nat.infinite_setOfPred_prime
  apply (hS.union (finite_hits v hv)).subset
  intro p hp
  by_cases e : p ∈ S
  · exact Or.inl e
  · exact Or.inr ⟨hp, h p hp e⟩

end SO3Hecke
end

/-!
# The diagonal dual map and the unnormalized Hecke operator

The source is the split torus. The dual target is SL₂(ℂ). At a split place
of norm p, the spherical sum uses p contributions from the upper triangular
representatives with first diagonal entry p, and one from the last coset.
The identification of these cosets with a local double coset is an arithmetic
input to the application. This file computes the sum and fixes the normalization.
-/

namespace SO3Transfer

noncomputable section

open scoped MatrixGroups

private def torusParameter (z : ℂˣ) : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero

private theorem torusParameter_matrix (z : ℂˣ) :
    (torusParameter z).1 = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] :=
  Matrix.SpecialLinearGroup.diag2_coe' z.ne_zero

/-- Diagonal inclusion of the dual torus. -/
def dualMap : ℂˣ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun := torusParameter
  map_one' := by
    refine Subtype.ext ?_
    change (torusParameter 1).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [torusParameter_matrix, Matrix.one_fin_two, Units.val_one, inv_one]
  map_mul' z w := by
    refine Subtype.ext ?_
    change (torusParameter (z * w)).1 = (torusParameter z).1 * (torusParameter w).1
    rw [torusParameter_matrix, torusParameter_matrix, torusParameter_matrix,
      Matrix.mul_fin_two, Units.val_mul, mul_inv_rev]
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_comm]

theorem dualMap_matrix (z : ℂˣ) :
    (dualMap z : Matrix (Fin 2) (Fin 2) ℂ) = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] :=
  torusParameter_matrix z

theorem dualMap_injective : Function.Injective dualMap := by
  intro z w h
  apply Units.ext
  have he : (dualMap z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (dualMap w : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congrArg (fun s : SL(2, ℂ) => (s : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [dualMap_matrix, dualMap_matrix] at he
  exact he

theorem dualMap_one : dualMap 1 = 1 :=
  map_one dualMap

theorem trace_dualMap (z : ℂˣ) :
    Matrix.trace (dualMap z : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) + (z : ℂ)⁻¹ := by
  rw [dualMap_matrix, Matrix.trace_fin_two_of]

theorem trace_identity :
    Matrix.trace ((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  norm_num [Matrix.trace_one]

theorem trace_negative_identity :
    Matrix.trace ((-1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = -2 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, trace_identity]

/-- Eigenvalue of the sum over right cosets, with the maximal compact of volume one. -/
def satakeValue (p : ℕ) (s : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℂ :=
  (Real.sqrt (p : ℝ) : ℂ) * Matrix.trace (s : Matrix (Fin 2) (Fin 2) ℂ)

/-- The value is independent of the representative of a Satake conjugacy class. -/
theorem satakeValue_conjugate (p : ℕ) (g s : SL(2, ℂ)) :
    satakeValue p (g * s * g⁻¹) = satakeValue p s := by
  unfold satakeValue
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

private theorem sqrt_cast_square (p : ℕ) :
    (Real.sqrt (p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]

theorem sqrt_cast_ne_zero (p : ℕ) (hp : 0 < p) :
    (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hs := sqrt_cast_square p
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact (Nat.cast_ne_zero.mpr hp.ne' : (p : ℂ) ≠ 0) hs.symm

/-- The two kinds of terms in normalized unramified induction. -/
def sphericalSum (p : ℕ) (z : ℂˣ) : ℂ :=
  (∑ _ : Fin p, (z : ℂ) / (Real.sqrt (p : ℝ) : ℂ)) +
    (Real.sqrt (p : ℝ) : ℂ) / (z : ℂ)

theorem sphericalSum_eq (p : ℕ) (hp : 0 < p) (z : ℂˣ) :
    sphericalSum p z = satakeValue p (dualMap z) := by
  rw [sphericalSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, satakeValue, trace_dualMap, ← sqrt_cast_square p, sq, mul_assoc,
    mul_div_cancel₀ _ (sqrt_cast_ne_zero p hp), mul_add, div_eq_mul_inv]

theorem trivial_source_value (p : ℕ) :
    satakeValue p (dualMap 1) = 2 * (Real.sqrt (p : ℝ) : ℂ) := by
  rw [dualMap_one, satakeValue, trace_identity, mul_comm]

theorem central_square (p : ℕ) (s : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hs : s = 1 ∨ s = -1) : (satakeValue p s / 2) ^ 2 = (p : ℂ) := by
  rw [← sqrt_cast_square p]
  rcases hs with rfl | rfl
  · rw [satakeValue, trace_identity]
    ring
  · rw [satakeValue, trace_negative_identity]
    ring

/-- For the trivial target representation all p+1 cosets contribute one. -/
theorem trivial_target_value (p : ℕ) (hp : 0 < p) :
    satakeValue p (dualMap (Units.mk0 (Real.sqrt (p : ℝ) : ℂ) (sqrt_cast_ne_zero p hp))) =
      (p : ℂ) + 1 := by
  rw [← sphericalSum_eq p hp, sphericalSum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Units.val_mk0, div_self (sqrt_cast_ne_zero p hp), mul_one]

theorem central_ne_degree (p : ℕ) (hp : 1 < p) (s : SL(2, ℂ)) (hs : s = 1 ∨ s = -1) :
    satakeValue p s ≠ (p : ℂ) + 1 := by
  intro he
  have h := central_square p s hs
  rw [he] at h
  have hp' : (p : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hp)
  apply (pow_ne_zero 2 (sub_ne_zero.mpr hp'))
  linear_combination 4 * h

end

end SO3Transfer

/-!
# Rational translation of coordinate monomials

A word lists the matrix entries in a product, allowing repetitions. Left
multiplication by a rational matrix acts on the words of each fixed length
by rational coefficients. Orthogonality is unnecessary for this identity.
-/

namespace SO3Transfer

noncomputable section

abbrev Axis := Fin 3
abbrev Slot := Axis × Axis
abbrev Word (d : ℕ) := Fin d → Slot

def monomial {d : ℕ} (a : Word d) (R : Axis → Axis → ℂ) : ℂ :=
  ∏ n, R (a n).1 (a n).2

theorem monomial_zero (a : Word 0) (R : Axis → Axis → ℂ) :
    monomial a R = 1 := by
  exact Fin.prod_univ_zero (fun n => R (a n).1 (a n).2)

theorem monomial_one (i j : Axis) (R : Axis → Axis → ℂ) :
    monomial (d := 1) (fun _ => (i, j)) R = R i j := by
  exact Fin.prod_univ_one (fun _ => R i j)

theorem monomial_append {d e : ℕ} (a : Word d) (b : Word e)
    (R : Axis → Axis → ℂ) :
    monomial (Fin.append a b) R = monomial a R * monomial b R := by
  unfold monomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private def entryCoeff (γ : Axis → Axis → ℚ) (s t : Slot) : ℚ :=
  if t.2 = s.2 then γ s.1 t.1 else 0

private theorem translate_coordinate (γ : Axis → Axis → ℚ) (s : Slot)
    (R : Axis → Axis → ℂ) :
    (∑ k, (γ s.1 k : ℂ) * R k s.2) =
      ∑ t : Slot, (entryCoeff γ s t : ℂ) * R t.1 t.2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  symm
  rw [Finset.sum_eq_single s.2]
  · simp [entryCoeff]
  · intro j _ hj
    simp [entryCoeff, hj]
  · simp

theorem translate_monomial {d : ℕ} (γ : Axis → Axis → ℚ) (a : Word d) :
    ∃ c : Word d → ℚ, ∀ R : Axis → Axis → ℂ,
      monomial a (fun i j => ∑ k, (γ i k : ℂ) * R k j) =
        ∑ b : Word d, (c b : ℂ) * monomial b R := by
  refine ⟨fun b => ∏ n, entryCoeff γ (a n) (b n), ?_⟩
  intro R
  calc
    _ = ∏ n, ∑ t : Slot, (entryCoeff γ (a n) t : ℂ) * R t.1 t.2 := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro n _
      exact translate_coordinate γ (a n) R
    _ = ∑ b : Word d, ∏ n, (entryCoeff γ (a n) (b n) : ℂ) * R (b n).1 (b n).2 :=
      Fintype.prod_sum (κ := fun _ : Fin d => Slot)
        (fun n t => (entryCoeff γ (a n) t : ℂ) * R t.1 t.2)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.prod_mul_distrib]
      have castProd : ((∏ n, entryCoeff γ (a n) (b n) : ℚ) : ℂ) =
          ∏ n, (entryCoeff γ (a n) (b n) : ℂ) :=
        map_prod (Rat.castHom ℂ) (fun n => entryCoeff γ (a n) (b n)) Finset.univ
      exact congrArg (fun z : ℂ => z * monomial b R) castProd.symm

end

end SO3Transfer

/-!
# The real rotation group and its rational translations

Over the real numbers the star operation on matrices is transpose. The
determinant-one unitary subgroup is therefore the ordinary rotation group.
-/

namespace SO3Transfer

noncomputable section

abbrev Rot := Matrix.specialUnitaryGroup Axis ℝ

private theorem rotVal_continuous :
    Continuous (fun g : Rot => (g.val : Matrix Axis Axis ℝ)) :=
  continuous_subtype_val

scoped instance rotTop : IsTopologicalGroup Rot where
  continuous_mul := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    exact (rotVal_continuous.comp continuous_fst).mul (rotVal_continuous.comp continuous_snd)
  continuous_inv := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    exact rotVal_continuous.star

private theorem rotSet_closed :
    IsClosed {A : Matrix Axis Axis ℝ | A ∈ Matrix.specialUnitaryGroup Axis ℝ} := by
  have h₁ : Continuous (fun A : Matrix Axis Axis ℝ => A * star A) :=
    continuous_id.mul continuous_star
  have h₂ : Continuous (fun A : Matrix Axis Axis ℝ => A.det) :=
    continuous_id.matrix_det
  simp only [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  change IsClosed ({A : Matrix Axis Axis ℝ | A * star A = 1} ∩
    {A : Matrix Axis Axis ℝ | A.det = 1})
  exact (isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)

private theorem rotSet_compact :
    IsCompact {A : Matrix Axis Axis ℝ | A ∈ Matrix.specialUnitaryGroup Axis ℝ} := by
  have hc : IsCompact ((Metric.closedBall (0 : ℝ) 1).matrix : Set (Matrix Axis Axis ℝ)) :=
    (isCompact_closedBall (0 : ℝ) 1).matrix
  refine hc.of_isClosed_subset rotSet_closed ?_
  intro A hA i j
  change A ∈ Matrix.specialUnitaryGroup Axis ℝ at hA
  change A i j ∈ Metric.closedBall (0 : ℝ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.mp hA).1 i j

scoped instance rotCompact : CompactSpace Rot :=
  isCompact_iff_compactSpace.mp rotSet_compact

def coords (g : Rot) (i j : Axis) : ℂ := (g.val i j : ℂ)

theorem coords_continuous (i j : Axis) : Continuous (fun g : Rot => coords g i j) :=
  Complex.continuous_ofReal.comp (rotVal_continuous.matrix_elem i j)

theorem coords_injective : Function.Injective coords := by
  intro g h heq
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact Complex.ofReal_injective (congrFun (congrFun heq i) j)

theorem coords_star (g : Rot) (i j : Axis) : star (coords g i j) = coords g i j :=
  Complex.conj_ofReal (g.val i j)

structure RationalRotation where
  g : Rot
  q : Axis → Axis → ℚ
  rational : ∀ i j, coords g i j = (q i j : ℂ)

theorem RationalRotation.translate (u : RationalRotation) (g : Rot) :
    coords (u.g * g) = fun i j => ∑ k, (u.q i k : ℂ) * coords g k j := by
  funext i j
  change (((u.g.val * g.val) i j : ℝ) : ℂ) = _
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul]
  change coords u.g i k * coords g k j = _
  rw [u.rational]

end

end SO3Transfer

/-! Products of matrix entries span a dense complex star algebra. -/
namespace SO3Transfer
noncomputable section

def wordMap {d : ℕ} (a : Word d) : C(Rot, ℂ) :=
  ⟨fun g => monomial a (coords g), by
    unfold monomial
    exact continuous_finsetProd _ (fun n _ => coords_continuous (a n).1 (a n).2)⟩

theorem wordMap_apply {d : ℕ} (a : Word d) (g : Rot) :
    wordMap a g = monomial a (coords g) := rfl

theorem wordMap_star {d : ℕ} (a : Word d) : star (wordMap a) = wordMap a := by
  apply ContinuousMap.ext
  intro g
  simp only [ContinuousMap.star_apply, wordMap_apply, monomial, star_prod, coords_star]

def words : Set C(Rot, ℂ) := {F | ∃ d : ℕ, ∃ a : Word d, F = wordMap a}

abbrev wordSpan := Submodule.span ℂ words

theorem wordMap_mem {d : ℕ} (a : Word d) : wordMap a ∈ wordSpan :=
  Submodule.subset_span (show wordMap a ∈ words from ⟨d, a, rfl⟩)

private theorem word_one : (1 : C(Rot, ℂ)) ∈ wordSpan := by
  let a : Word 0 := fun _ => (0, 0)
  have he : wordMap a = 1 := ContinuousMap.ext (fun g => monomial_zero a (coords g))
  rw [← he]
  exact wordMap_mem a

private theorem word_mul {f g : C(Rot, ℂ)} (hf : f ∈ wordSpan) (hg : g ∈ wordSpan) :
    f * g ∈ wordSpan := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨d, a, rfl⟩ := hf
    obtain ⟨e, b, rfl⟩ := hg
    have h : wordMap (Fin.append a b) = wordMap a * wordMap b :=
      ContinuousMap.ext (fun x => monomial_append a b (coords x))
    rw [← h]
    exact wordMap_mem _
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ hx hy => rw [add_mul]; exact wordSpan.add_mem hx hy
  | add_right x y z _ _ _ hy hz => rw [mul_add]; exact wordSpan.add_mem hy hz
  | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact wordSpan.smul_mem r h
  | smul_right r x y _ _ h => rw [mul_smul_comm]; exact wordSpan.smul_mem r h

private theorem word_star {f : C(Rot, ℂ)} (hf : f ∈ wordSpan) : star f ∈ wordSpan := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, a, rfl⟩ := hx
    rw [wordMap_star]
    exact wordMap_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact wordSpan.add_mem hx hy
  | smul r x _ h => rw [star_smul]; exact wordSpan.smul_mem _ h

def wordAlgebra : StarSubalgebra ℂ C(Rot, ℂ) where
  carrier := ↑wordSpan
  one_mem' := word_one
  zero_mem' := wordSpan.zero_mem
  add_mem' := fun hx hy => wordSpan.add_mem hx hy
  mul_mem' := fun hx hy => word_mul hx hy
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact wordSpan.smul_mem r word_one
  star_mem' := fun hx => word_star hx

theorem wordAlgebra_separates : wordAlgebra.SeparatesPoints := by
  intro x y hxy
  have hex : ∃ i j : Axis, coords x i j ≠ coords y i j := by
    by_contra! h
    exact hxy (coords_injective (funext fun i => funext fun j => h i j))
  obtain ⟨i, j, hij⟩ := hex
  let a : Word 1 := fun _ => (i, j)
  refine ⟨_, ⟨wordMap a, wordMap_mem a, rfl⟩, ?_⟩
  change monomial a (coords x) ≠ monomial a (coords y)
  rw [show monomial a (coords x) = coords x i j from monomial_one i j _,
      show monomial a (coords y) = coords y i j from monomial_one i j _]
  exact hij

theorem wordSpan_dense : closure (wordSpan : Set C(Rot, ℂ)) = Set.univ := by
  change closure (wordAlgebra : Set C(Rot, ℂ)) = Set.univ
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    wordAlgebra wordAlgebra_separates
  exact congrArg (fun A : StarSubalgebra ℂ C(Rot, ℂ) => (A : Set C(Rot, ℂ))) h

end
end SO3Transfer

/-! Haar moments on the real group. The measure can have any Haar normalization. -/
namespace SO3Transfer
noncomputable section
open MeasureTheory

local instance rotMeasurable : MeasurableSpace Rot := borel Rot
local instance rotBorel : BorelSpace Rot := ⟨rfl⟩

private abbrev μrot : Measure Rot := Measure.haar

private theorem rot_integrable (F : C(Rot, ℂ)) : Integrable F μrot :=
  F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def haarLinear : C(Rot, ℂ) →ₗ[ℂ] ℂ where
  toFun F := ∫ x, F x ∂μrot
  map_add' F G := integral_add (rot_integrable F) (rot_integrable G)
  map_smul' c F := integral_const_mul c (fun x => F x)

def haarAverage : C(Rot, ℂ) →L[ℂ] ℂ :=
  haarLinear.mkContinuous (μrot.real Set.univ) (by
    intro F
    change ‖∫ x, F x ∂μrot‖ ≤ _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun x => F.norm_coe_le_norm x)))

theorem haarAverage_apply (F : C(Rot, ℂ)) :
    haarAverage F = ∫ x, F x ∂μrot := rfl

def shift (g : Rot) (F : C(Rot, ℂ)) : C(Rot, ℂ) :=
  ⟨fun x => F (g * x), F.continuous.comp (continuous_const.mul continuous_id)⟩

theorem shift_apply (g : Rot) (F : C(Rot, ℂ)) (x : Rot) :
    shift g F x = F (g * x) := rfl

theorem haarAverage_shift (g : Rot) (F : C(Rot, ℂ)) :
    haarAverage (shift g F) = haarAverage F :=
  integral_mul_left_eq_self (μ := μrot) (fun x => F x) g

private theorem energy_ne_zero (F : C(Rot, ℂ)) (x : Rot) (hx : F x ≠ 0) :
    haarAverage (F * star F) ≠ 0 := by
  have hc : Continuous (fun y => ‖F y‖ ^ 2) := F.continuous.norm.pow 2
  have hp : 0 < ∫ y, ‖F y‖ ^ 2 ∂μrot :=
    integral_pos_of_integrable_nonneg_nonzero (x := x) hc
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun y => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have he (y : Rot) : (F * star F) y = ((‖F y‖ ^ 2 : ℝ) : ℂ) := by
    change F y * star (F y) = _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [haarAverage_apply]
  simp_rw [he]
  rw [integral_complex_ofReal]
  exact_mod_cast hp.ne'

def moment (F : C(Rot, ℂ)) {d : ℕ} (a : Word d) : ℂ :=
  haarAverage (F * wordMap a)

/-- No density or nonvanishing hypothesis on the moments is required. -/
theorem detecting_word (F : C(Rot, ℂ)) (x : Rot) (hx : F x ≠ 0) :
    ∃ d : ℕ, ∃ a : Word d, moment F a ≠ 0 := by
  classical
  by_contra! h
  let Z := {P : C(Rot, ℂ) | haarAverage (F * P) = 0}
  have hz : IsClosed Z := by
    have hcont : Continuous (fun P : C(Rot, ℂ) => haarAverage (F * P)) :=
      haarAverage.continuous.comp (continuous_const.mul continuous_id)
    exact isClosed_eq hcont (continuous_const (y := (0 : ℂ)))
  have hsub : (wordSpan : Set C(Rot, ℂ)) ⊆ Z := by
    intro P hP
    change P ∈ Submodule.span ℂ words at hP
    change haarAverage (F * P) = 0
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨d, a, rfl⟩ := hP
      exact h d a
    | zero => rw [mul_zero, map_zero]
    | add P Q _ _ hP hQ => rw [mul_add, map_add, hP, hQ, add_zero]
    | smul c P _ hP => rw [mul_smul_comm, map_smul, hP, smul_zero]
  have hall := closure_minimal hsub hz
  rw [wordSpan_dense] at hall
  exact energy_ne_zero F x hx (hall (Set.mem_univ (star F)))

/-- Pull left translation off the function and onto the polynomial test. -/
theorem shifted_moment (u : RationalRotation) {d : ℕ} (a : Word d) :
    ∃ c : Word d → ℚ, ∀ F : C(Rot, ℂ),
      moment (shift u.g⁻¹ F) a = ∑ b, (c b : ℂ) * moment F b := by
  obtain ⟨c, hc⟩ := translate_monomial u.q a
  refine ⟨c, ?_⟩
  intro F
  have he : shift u.g (shift u.g⁻¹ F * wordMap a) =
      ∑ b : Word d, (c b : ℂ) • (F * wordMap b) := by
    apply ContinuousMap.ext
    intro x
    simp only [shift_apply, ContinuousMap.mul_apply, inv_mul_cancel_left,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, wordMap_apply]
    rw [u.translate x, hc (coords x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold moment
  rw [← haarAverage_shift u.g (shift u.g⁻¹ F * wordMap a), he, map_sum]
  simp only [map_smul, smul_eq_mul]

end
end SO3Transfer

/-! A sum of p+1 translations by rational rotations, on finitely many copies
of the compact real group. The functions are fixed. Every individual
translation and choice of component may vary with the prime and the row. -/
namespace SO3Transfer
noncomputable section
open scoped MatrixGroups

variable {J : Type*}

def RotationSum (F : J → C(Rot, ℂ)) (p : ℕ) (l : ℂ) : Prop :=
  ∀ j, ∃ (dest : Fin (p+1) → J) (u : Fin (p+1) → RationalRotation),
    ∑ k, shift (u k).g⁻¹ (F (dest k)) = l • F j

def vector (F : J → C(Rot, ℂ)) (d : ℕ) (i : J × Word d) : ℂ :=
  moment (F i.1) i.2

theorem vector_nonzero (F : J → C(Rot, ℂ)) (h : ∃ j x, F j x ≠ 0) :
    ∃ d : ℕ, ∃ i : J × Word d, vector F d i ≠ 0 := by
  obtain ⟨j, x, hx⟩ := h
  obtain ⟨d, a, ha⟩ := detecting_word (F j) x hx
  exact ⟨d, (j, a), ha⟩

variable [Fintype J]

/-- Insert the translated word coefficients in the selected component. -/
private theorem translated_row (F : J → C(Rot, ℂ)) (j : J) (u : RationalRotation)
    {d : ℕ} (a : Word d) :
    ∃ row : J × Word d → ℚ,
      ∑ i, (row i : ℂ) * vector F d i = moment (shift u.g⁻¹ (F j)) a := by
  classical
  obtain ⟨c, hc⟩ := shifted_moment u a
  refine ⟨fun i => if i.1 = j then c i.2 else 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j, hc (F j)]
  · simp [vector]
  · intro j' _ hne
    simp [hne]
  · simp

theorem RotationSum.matrix {F : J → C(Rot, ℂ)} {p : ℕ} {l : ℂ}
    (h : RotationSum F p l) (d : ℕ) :
    ∃ B : (J × Word d) → (J × Word d) → ℚ,
      ∀ i, ∑ j, (B i j : ℂ) * vector F d j = l * vector F d i := by
  classical
  suffices rows : ∀ i : J × Word d, ∃ row : J × Word d → ℚ,
      ∑ j, (row j : ℂ) * vector F d j = l * vector F d i by
    choose B hB using rows
    exact ⟨B, hB⟩
  rintro ⟨i, a⟩
  obtain ⟨dest, u, he⟩ := h i
  choose r hr using fun k => translated_row F (dest k) (u k) a
  refine ⟨fun j => ∑ k, r k j, ?_⟩
  calc
    _ = ∑ j : J × Word d, ∑ k : Fin (p+1), (r k j : ℂ) * vector F d j := by
      simp only [Rat.cast_sum, Finset.sum_mul]
    _ = ∑ k : Fin (p+1), moment (shift (u k).g⁻¹ (F (dest k))) a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hr k
    _ = moment (∑ k, shift (u k).g⁻¹ (F (dest k))) a := by
      unfold moment
      rw [Finset.sum_mul, map_sum]
    _ = l * vector F d (i, a) := by
      rw [he]
      change haarAverage ((l • F i) * wordMap a) = l * haarAverage (F i * wordMap a)
      rw [smul_mul_assoc, map_smul, smul_eq_mul]

/-- Either central conjugacy class would force a square root of the prime
to act on the same nonzero rational space of moments. -/
theorem finite_central_sums (F : J → C(Rot, ℂ)) (h : ∃ j x, F j x ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ s : SL(2, ℂ), (s = 1 ∨ s = -1) ∧
      RotationSum F p (satakeValue p s)}.Finite := by
  obtain ⟨d, hv⟩ := vector_nonzero F h
  apply (SO3Hecke.finite_half (vector F d) hv).subset
  rintro p ⟨hp, s, hs, he⟩
  obtain ⟨B, hB⟩ := he.matrix d
  exact ⟨hp, B, satakeValue p s, central_square p s hs, hB⟩

end
end SO3Transfer

/-! The finite variable lives in SO₃ over the finite adele ring of ℚ.
A diagonal point has the same rational entries at infinity and at the finite
places. No enumeration of the double cosets is part of the data. -/
namespace SO3Transfer
noncomputable section
open scoped MatrixGroups

abbrev FiniteRing := IsDedekindDomain.FiniteAdeleRing ℤ ℚ
abbrev Away := Matrix.specialOrthogonalGroup Axis FiniteRing
abbrev Family := Away → C(Rot, ℂ)

structure DiagonalPoint where
  realPart : RationalRotation
  finitePart : Away
  compatible : ∀ i j, finitePart.val i j = algebraMap ℚ FiniteRing (realPart.q i j)

def diagonalOne : DiagonalPoint where
  realPart := {
    g := 1
    q := fun i j => if i = j then 1 else 0
    rational := by
      intro i j
      change (((1 : Matrix Axis Axis ℝ) i j : ℝ) : ℂ) = _
      by_cases h : i = j <;> simp [Matrix.one_apply, h] }
  finitePart := 1
  compatible := by
    intro i j
    change (1 : Matrix Axis Axis FiniteRing) i j =
      algebraMap ℚ FiniteRing (if i = j then 1 else 0)
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

def Invariant (F : Family) : Prop :=
  ∀ (γ : DiagonalPoint) (x : Away) (R : Rot),
    F (γ.finitePart * x) (γ.realPart.g * R) = F x R

/-- A compact set of representatives for the entire rational quotient. -/
def CompactQuotient : Prop :=
  ∃ C : Set Away, IsCompact C ∧
    ∀ x : Away, ∃ (γ : DiagonalPoint) (y : Away), y ∈ C ∧ x = γ.finitePart * y

/-- Only the values of this family need compact representatives modulo
the diagonal action. This weaker property also holds for every constant. -/
def CompactValues (F : Family) : Prop :=
  ∃ C : Set Away, IsCompact C ∧
    ∀ x : Away, ∃ (γ : DiagonalPoint) (y : Away), y ∈ C ∧ F x = F (γ.finitePart * y)

theorem CompactQuotient.values (h : CompactQuotient) (F : Family) : CompactValues F := by
  obtain ⟨C, hc, hr⟩ := h
  refine ⟨C, hc, ?_⟩
  intro x
  obtain ⟨γ, y, hy, hx⟩ := hr x
  exact ⟨γ, y, hy, congrArg F hx⟩

/-- The arithmetic class-one input can use the integral subgroup for U. -/
theorem compactQuotient_of_class_one (U : Subgroup Away)
    (hc : IsCompact (U : Set Away))
    (h : ∀ x : Away, ∃ γ : DiagonalPoint, γ.finitePart⁻¹ * x ∈ U) :
    CompactQuotient := by
  refine ⟨U, hc, ?_⟩
  intro x
  obtain ⟨γ, hγ⟩ := h x
  exact ⟨γ, γ.finitePart⁻¹ * x, hγ, (mul_inv_cancel_left _ _).symm⟩

/-- A right level subgroup gives local constancy in the finite variable. -/
theorem locallyConstant_of_level (F : Family) (K : Subgroup Away)
    (ho : IsOpen (K : Set Away)) (hk : ∀ x : Away, ∀ k ∈ K, F (x * k) = F x) :
    IsLocallyConstant F := by
  apply (IsLocallyConstant.iff_exists_open F).2
  intro x
  have hc : Continuous (fun y : Away => x⁻¹ * y) := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    have ht : Continuous (fun y : Away => (y.val : Matrix Axis Axis FiniteRing)) :=
      continuous_subtype_val
    exact (continuous_const (y := (x⁻¹).val)).mul ht
  refine ⟨(fun y : Away => x⁻¹ * y) ⁻¹' (K : Set Away), ho.preimage hc, ?_, ?_⟩
  · change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  · intro y hy
    simpa only [mul_inv_cancel_left] using hk x (x⁻¹ * y) hy

/-- The p+1 right translates are allowed to be arbitrary adelic group elements.
This covers genuine Hecke sums once their geometric formulas are supplied. -/
def RightSum (F : Family) (p : ℕ) (l : ℂ) : Prop :=
  ∃ t : Fin (p+1) → Away, ∀ x : Away, ∑ k, F (x * t k) = l • F x

/-- Reduce the infinite finite-adele variable to a single finite range.
Only the values on the compact representative set need be retained. -/
theorem finite_charts (F : Family) (hi : Invariant F)
    (hl : IsLocallyConstant F) (hv : CompactValues F) :
    ∃ S : Set C(Rot, ℂ), S.Finite ∧ S ⊆ Set.range F ∧
      ∀ x : Away, ∃ (j : S) (u : RationalRotation), F x = shift u.g⁻¹ j.val := by
  obtain ⟨B, hc, h⟩ := hv
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hc
  let f : B → C(Rot, ℂ) := fun y => F y.val
  have hf : IsLocallyConstant f :=
    hl.comp_continuous (continuous_subtype_val : Continuous (fun y : B => y.val))
  refine ⟨Set.range f, hf.range_finite, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · intro x
    obtain ⟨γ, y, hy, hx⟩ := h x
    refine ⟨⟨F y, ⟨⟨y, hy⟩, rfl⟩⟩, γ.realPart, ?_⟩
    rw [hx]
    apply ContinuousMap.ext
    intro R
    simpa only [shift_apply, mul_inv_cancel_left] using hi γ y (γ.realPart.g⁻¹ * R)

theorem charts_preserve_sum (F : Family) {S : Set C(Rot, ℂ)}
    (hs : S ⊆ Set.range F)
    (hr : ∀ x : Away, ∃ (j : S) (u : RationalRotation), F x = shift u.g⁻¹ j.val)
    {p : ℕ} {l : ℂ} (ht : RightSum F p l) :
    RotationSum (fun j : S => j.val) p l := by
  obtain ⟨t, h⟩ := ht
  intro i
  obtain ⟨x, hx⟩ := hs i.property
  choose dest u hu using fun k => hr (x * t k)
  refine ⟨dest, u, ?_⟩
  change (∑ k, shift (u k).g⁻¹ (dest k).val) = l • i.val
  rw [← hx, ← h x]
  exact Finset.sum_congr rfl fun k _ => (hu k).symm

theorem finite_central_translates (F : Family) (hi : Invariant F)
    (hl : IsLocallyConstant F) (hv : CompactValues F)
    (hn : ∃ x R, F x R ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ s : SL(2, ℂ), (s = 1 ∨ s = -1) ∧
      RightSum F p (satakeValue p s)}.Finite := by
  classical
  obtain ⟨S, hfin, hs, hr⟩ := finite_charts F hi hl hv
  letI : Fintype S := hfin.fintype
  obtain ⟨x, R, hx⟩ := hn
  obtain ⟨j, u, he⟩ := hr x
  rw [he, shift_apply] at hx
  have nz : ∃ i : S, ∃ y : Rot, i.val y ≠ 0 := ⟨j, u.g⁻¹ * R, hx⟩
  apply (finite_central_sums (fun i : S => i.val) nz).subset
  rintro p ⟨hp, s, hcent, ht⟩
  exact ⟨hp, s, hcent, charts_preserve_sum F hs hr ht⟩

end
end SO3Transfer

/-! A class of functions and parameter systems defined before imposing
transfer. It includes the constant function. Membership of the parameter
system of a genuine representation uses the separate automorphic inputs. -/
namespace SO3Transfer
noncomputable section
open scoped MatrixGroups

abbrev Parameters := ℕ → SL(2, ℂ)

/-- Coefficients of an unnormalized degree p+1 eigenrelation.
No transfer condition and no restriction on central primes appear here. -/
structure CompactSystem where
  param : Parameters
  F : Family
  invariant : Invariant F
  locallyConstant : IsLocallyConstant F
  compactValues : CompactValues F
  nonzero : ∃ x R, F x R ≠ 0
  exc : Set ℕ
  finite_exc : exc.Finite
  eigen : ∀ p : ℕ, p.Prime → p ∉ exc → RightSum F p (satakeValue p (param p))

/-- The diagonal map applied to the trivial torus character, up to conjugacy. -/
def Matches (s : SL(2, ℂ)) : Prop :=
  ∃ g : SL(2, ℂ), s = g * dualMap 1 * g⁻¹

theorem matches_iff (s : SL(2, ℂ)) : Matches s ↔ s = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    simpa only [dualMap_one, mul_one, mul_inv_cancel] using hg
  · intro h
    exact ⟨1, by simp [h]⟩

def WeakTransfer (s : Parameters) : Prop :=
  ∃ S : Set ℕ, S.Finite ∧ ∀ p : ℕ, p.Prime → p ∉ S → Matches (s p)

theorem CompactSystem.finite_central (P : CompactSystem) :
    {p : ℕ | p.Prime ∧ (P.param p = 1 ∨ P.param p = -1)}.Finite := by
  have hf := finite_central_translates P.F P.invariant P.locallyConstant P.compactValues P.nonzero
  apply (P.finite_exc.union hf).subset
  rintro p ⟨hp, h⟩
  by_cases e : p ∈ P.exc
  · exact Or.inl e
  · exact Or.inr ⟨hp, P.param p, h, P.eigen p hp e⟩

theorem CompactSystem.finite_matches (P : CompactSystem) :
    {p : ℕ | p.Prime ∧ Matches (P.param p)}.Finite := by
  apply P.finite_central.subset
  rintro p ⟨hp, h⟩
  exact ⟨hp, Or.inl ((matches_iff _).mp h)⟩

theorem CompactSystem.no_transfer (P : CompactSystem) : ¬ WeakTransfer P.param := by
  rintro ⟨S, hS, h⟩
  apply Nat.infinite_setOfPred_prime
  apply (hS.union P.finite_matches).subset
  intro p hp
  by_cases e : p ∈ S
  · exact Or.inl e
  · exact Or.inr ⟨hp, h p hp e⟩

/-- A nonempty example with eigenvalue p+1, the constant eigenfunction.
The zero index is irrelevant to the prime quantifier. -/
def degreeParameter (p : ℕ) : SL(2, ℂ) :=
  if hp : 0 < p then
    dualMap (Units.mk0 (Real.sqrt (p : ℝ) : ℂ) (sqrt_cast_ne_zero p hp))
  else 1

theorem degreeParameter_value (p : ℕ) (hp : 0 < p) :
    satakeValue p (degreeParameter p) = (p : ℂ) + 1 := by
  rw [degreeParameter, dif_pos hp]
  exact trivial_target_value p hp

def constantSystem : CompactSystem where
  param := degreeParameter
  F := fun _ => 1
  invariant := by intro γ x R; rfl
  locallyConstant := IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  compactValues := by
    refine ⟨{1}, isCompact_singleton, ?_⟩
    intro x
    exact ⟨diagonalOne, 1, rfl, rfl⟩
  nonzero := ⟨1, 1, one_ne_zero⟩
  exc := ∅
  finite_exc := Set.finite_empty
  eigen := by
    intro p hp _
    refine ⟨fun _ => 1, ?_⟩
    intro x
    apply ContinuousMap.ext
    intro R
    rw [degreeParameter_value p hp.pos]
    simp [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- At every prime the trivial target differs from the requested transfer. -/
theorem constant_misses (p : ℕ) (hp : p.Prime) :
    ¬ Matches (constantSystem.param p) := by
  intro h
  have e : degreeParameter p = 1 := (matches_iff _).mp h
  exact central_ne_degree p hp.one_lt (degreeParameter p) (Or.inl e)
    (degreeParameter_value p hp.pos)

end
end SO3Transfer

/-! ## The witness in the imported Left to Solve structure -/

namespace SO3Transfer.Official
noncomputable section
open scoped MatrixGroups
open OMA.S_wpc_langlands_functoriality

abbrev PrimePlace := {p : ℕ // p.Prime}

/-- The source consists of the trivial character on the ideles of ℚ. -/
abbrev TrivialCharacter := {χ : (ℝ × FiniteRing)ˣ →* ℂˣ // ∀ x, χ x = 1}

def source : TrivialCharacter := ⟨1, fun _ => rfl⟩

def dataQ : FunctorialityData ℚ where
  Place := PrimePlace
  AutomorphicH := TrivialCharacter
  AutomorphicG := CompactSystem
  DualH := ℂˣ
  DualG := SL(2, ℂ)
  lHom := fun z => dualMap z
  unramifiedH := fun _ _ => True
  unramifiedG := fun v P => v.val ∉ P.exc
  satakeH := fun _ _ => 1
  satakeG := fun v P => P.param v.val

theorem dataQ_inhabited :
    Nonempty dataQ.AutomorphicH ∧ Nonempty dataQ.AutomorphicG :=
  ⟨⟨source⟩, ⟨constantSystem⟩⟩

theorem dataQ_no_transfer (P : CompactSystem) : ¬ IsTransfer dataQ source P := by
  rintro ⟨S, hS, h⟩
  apply P.no_transfer
  let prime : dataQ.Place → ℕ := fun v => (show PrimePlace from v).val
  refine ⟨prime '' S, hS.image prime, ?_⟩
  intro p hp hbad
  let v : dataQ.Place := (⟨p, hp⟩ : PrimePlace)
  have hv : v ∉ S := fun e => hbad ⟨v, e, rfl⟩
  have he : dualMap 1 = P.param p := (h v hv trivial).2
  exact (matches_iff _).mpr (he.symm.trans dualMap_one)

/-- Failure of the universal transfer predicate over the concrete SO(3)
system. The source and target are both inhabited by dataQ_inhabited.
The existential conclusion below unfolds IsTransfer definitionally. -/
theorem expanded_refutation :
    ¬ (∀ {L : Type} [Field L] [NumberField L]
        (D : FunctorialityData L)
        (π : D.AutomorphicH),
        ∃ P : D.AutomorphicG,
        ∃ S : Set D.Place, S.Finite ∧
          ∀ v : D.Place, v ∉ S →
            D.unramifiedH v π →
            D.unramifiedG v P ∧
            D.lHom (D.satakeH v π)
              = D.satakeG v P) := by
  intro h
  obtain ⟨P, hP⟩ := h dataQ source
  exact dataQ_no_transfer P hP

end
end SO3Transfer.Official

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) :=
  SO3Transfer.Official.expanded_refutation
