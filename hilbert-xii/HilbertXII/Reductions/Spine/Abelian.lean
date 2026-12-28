import HilbertXII.Dirichlet.Spine.Local

/-! BX114. In the retained abelian tower, all the local candidates
are equal. A direct coefficient comparison suffices for the boundary. -/

noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet Filter
open scoped IsMulCommutative

section Local

variable {K P W I : Type*} [Field K] [Field P] [Algebra K P]
  [FiniteDimensional K P] [IsAbelianGalois K P]
  {E : IntermediateField K P} {σ : P ≃ₐ[K] P} {y : P} {n r : ℕ}

/-- The cyclotomic action of σ cancels the Kummer multiplier. -/
theorem ratio_mem (hy : y ≠ 0) (ha : y ^ n ∈ E)
    (hσ : ∀ ξ : P, ξ ^ n = 1 → σ ξ = ξ ^ r) :
    σ y / y ^ r ∈ E := by
  have hm : σ y / y ^ r ∈ IntermediateField.fixedField E.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hτa := (IntermediateField.mem_fixingSubgroup_iff E τ).mp hτ _ ha
    have hξ : (τ y / y) ^ n = 1 := by
      rw [div_pow, ← map_pow, hτa, div_self (pow_ne_zero _ hy)]
    have hc : τ (σ y) = σ (τ y) :=
      DFunLike.congr_fun (mul_comm τ σ) y
    have he := hσ _ hξ
    rw [map_div₀, div_pow] at he
    have ht : τ y ≠ 0 := fun hh => hy (τ.injective (hh.trans (map_zero τ).symm))
    have hs : σ y ≠ 0 := fun hh => hy (σ.injective (hh.trans (map_zero σ).symm))
    rw [map_div₀, map_pow, hc]
    apply (div_eq_div_iff (pow_ne_zero r ht) (pow_ne_zero r hy)).mpr
    have hcross := (div_eq_div_iff hs (pow_ne_zero r hy)).mp he
    linear_combination hcross
  rwa [IsGalois.fixedField_fixingSubgroup] at hm

theorem single_place (D : FrobeniusData K P W I E σ y n r) (w : W) (i : I) :
    D.selected w = σ y / y ^ r := by
  have hc : D.rep w i * σ * (D.rep w i)⁻¹ = σ := by
    rw [mul_comm (D.rep w i) σ, mul_assoc, mul_inv_cancel, mul_one]
  have ha : y ^ n ∈ E := by rw [D.radical]; exact D.seed
  have hb : σ y / y ^ r ∈ E := ratio_mem D.nonzero ha D.cyclo
  have hd := D.same_delta w i
  rw [hc] at hd
  apply D.selected_unique
  refine ⟨hb, ?_, ?_⟩
  · rw [div_pow, ← map_pow, D.radical, hd, ← pow_mul, Nat.mul_comm r n,
      pow_mul, D.radical]
  · refine D.cancel_restrict w i _ (E.sub_mem hb (_root_.pow_mem D.seed D.k)) ?_
    have he : y ^ D.Q = D.a ^ D.k * y ^ r := by
      rw [D.divmod, pow_add, pow_mul, D.radical]
    have hf := D.frob w i
    rw [hc] at hf
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ D.nonzero), ← he]
    exact hf

theorem single_coefficient [CharZero P] [Fintype W] [Nonempty W]
    (D : FrobeniusData K P W I E σ y n r) (i : I) :
    D.coefficient = σ y / y ^ r := by
  have hn : (Fintype.card W : P) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold FrobeniusData.coefficient
  simp_rw [fun w => single_place D w i]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

end Local

section Compare
variable {G C : Type*} [CommGroup G] [Fintype G] [CommGroup C]

theorem abelian_invariant (f : G → ℂ) : ClassInvariant f := by
  intro τ σ
  rw [mul_comm τ σ, mul_assoc, mul_inv_cancel, mul_one]

theorem central_abelian (f : G → ℂ) (σ : G) : central f σ = f σ := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold central avg
  simp_rw [fun τ => abelian_invariant f τ σ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- At the abelian boundary one may supply just the root, size bound,
class labels and the single-place identity of (190). -/
structure SinglePlaceData (A : PrimeIndex) (cls : ℕ → C) (a : Seed)
    (π : G →* C) (σ : ℕ → G) (u : G → ℂ) (y : ℂ) : Prop where
  root : ∃ ζ, DominantRoot a.n a.a y ζ
  bounded : ∃ R : ℝ, ∀ p, ‖a.D p‖ ≤ R
  project : ∀ᶠ p in atTop, cls p = π (σ p)
  ratio : ∀ᶠ p in atTop, a.D p * y ^ (A.Q p % a.n) = u (σ p)

theorem SinglePlaceData.comparison {A : PrimeIndex} {cls : ℕ → C} {a : Seed}
    {π : G →* C} {σ : ℕ → G} {u : G → ℂ} {y : ℂ}
    (h : SinglePlaceData A cls a π σ u y) : A.Comparison cls a π σ u y := by
  refine ⟨h.root, h.bounded, h.project, ?_⟩
  filter_upwards [h.ratio] with p hp
  rw [central_abelian, hp]

theorem local_to_single {K P : Type*} [Field K] [Field P] [Algebra K P]
    [FiniteDimensional K P] [IsAbelianGalois K P] [CharZero P]
    {A : PrimeIndex} {cls : ℕ → C} {a : Seed} {π : (P ≃ₐ[K] P) →* C}
    {σ : ℕ → (P ≃ₐ[K] P)} {E : IntermediateField K P} {ι : P →+* ℂ} {y : P}
    (h : LocalData A cls a π σ E ι y) :
    SinglePlaceData A cls a π σ (fun τ => ι (τ y)) (ι y) := by
  refine ⟨h.root, h.bounded, h.project, ?_⟩
  filter_upwards [h.residues] with p hp
  obtain ⟨i, j, D, _, _, hD⟩ := hp
  rw [hD, single_coefficient D (0 : Fin (j+1)), ← map_pow, ← map_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ D.nonzero)]

end Compare
end HilbertXII.Reductions
end
