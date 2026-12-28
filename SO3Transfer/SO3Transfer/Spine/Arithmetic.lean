import Mathlib

/-!
# The rational matrix obstruction for the compact SO(3) example

PreLean source, prepared against Mathlib v4.33.0. No build is claimed.
A fixed nonzero complex vector can have eigenvalue ±√p for a rational
matrix at only finitely many primes p, even if the matrix varies with p.
For the geometric application the rational matrix represents Tₚ / 2 on
a fixed list of polynomial moments. The theorem `finite_half` accepts
the original matrix for Tₚ. The passage from adelic forms to these
matrices is outside this file.
-/

set_option autoImplicit false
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
