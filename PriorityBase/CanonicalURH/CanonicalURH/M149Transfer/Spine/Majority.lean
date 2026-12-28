import Mathlib

namespace UniversalRHTransfer

set_option autoImplicit false

/-! Finite algebra in BX57–58. The subset hypothesis below is an identity
test on a finite group. Converting a trace-density statement into this
hypothesis is a separate arithmetic and representation-theoretic step. -/

section Majority

variable {G : Type*} [Group G]

/-- Every translate of a strict majority meets the original set. -/
theorem majority_translate [Fintype G] (s : Finset G)
    (hs : Fintype.card G < 2 * s.card) (g : G) :
    ∃ a ∈ s, g * a ∈ s := by
  classical
  let t := s.image (fun a => g * a)
  have ht : t.card = s.card := by
    unfold t
    apply Finset.card_image_of_injective
    intro a b hab
    exact mul_left_cancel hab
  have hsum := Finset.card_union_add_card_inter s t
  have hmax := Finset.card_le_univ (s ∪ t)
  have hint : 0 < (s ∩ t).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hint
  obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
  change x ∈ s.image (fun a => g * a) at hxt
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hxt
  refine ⟨a, ha, ?_⟩
  rw [he]
  exact hxs

/-- A homomorphism equal to one on a strict majority is trivial. -/
theorem trivial_of_majority [Fintype G] {M : Type*} [Monoid M]
    (ρ : G →* M) (s : Finset G) (hs : Fintype.card G < 2 * s.card)
    (h : ∀ a ∈ s, ρ a = 1) : ∀ g, ρ g = 1 := by
  intro g
  obtain ⟨a, ha, hga⟩ := majority_translate s hs g
  have he := h (g * a) hga
  rw [map_mul, h a ha, mul_one] at he
  exact he

variable {D M : Type*} [Group D] [Monoid M]

/-- Descent along a surjective group homomorphism, with uniqueness. -/
theorem descend_of_kernel (π : G →* D) (ρ : G →* M)
    (hπ : Function.Surjective π) (hker : ∀ g, π g = 1 → ρ g = 1) :
    ∃! ψ : D →* M, ψ.comp π = ρ := by
  classical
  have hs : ∀ b : D, ∃ g : G, π g = b := hπ
  choose preimageOf hlift using hs
  have fiber (x y : G) (he : π x = π y) : ρ x = ρ y := by
    have hxy := hker (x * y⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
    calc
      ρ x = ρ ((x * y⁻¹) * y) := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = ρ y := by rw [map_mul, hxy, one_mul]
  let ψ : D →* M :=
    { toFun := fun b => ρ (preimageOf b)
      map_one' := hker _ (hlift 1)
      map_mul' := by
        intro b c
        change ρ (preimageOf (b * c)) = ρ (preimageOf b) * ρ (preimageOf c)
        rw [← map_mul]
        apply fiber
        rw [hlift, map_mul, hlift, hlift] }
  have hp (x : G) : ψ (π x) = ρ x := fiber (preimageOf (π x)) x (hlift (π x))
  refine ⟨ψ, ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    exact hp x
  · intro θ hθ
    apply MonoidHom.ext
    intro b
    obtain ⟨x, rfl⟩ := hπ b
    exact (DFunLike.congr_fun hθ x).trans (hp x).symm

/-- A finite kernel test suffices to construct the descended map. -/
theorem descend_of_kernel_majority (π : G →* D) (ρ : G →* M)
    (hπ : Function.Surjective π) [Fintype π.ker] (s : Finset π.ker)
    (hs : Fintype.card π.ker < 2 * s.card) (h : ∀ a ∈ s, ρ (a : G) = 1) :
    ∃! ψ : D →* M, ψ.comp π = ρ := by
  apply descend_of_kernel π ρ hπ
  intro g hg
  have tr := trivial_of_majority (ρ.comp π.ker.subtype) s hs h
  exact tr ⟨g, hg⟩

/-- The kernel itself may be infinite if the majority test takes place
on a finite subgroup containing its image. -/
theorem descend_of_image_majority {A : Type*} [Group A] (π : G →* D) (ρ : G →* A)
    (hπ : Function.Surjective π) (K : Subgroup A) [Fintype K]
    (hK : ∀ g, π g = 1 → ρ g ∈ K) (s : Finset K)
    (hs : Fintype.card K < 2 * s.card) (h : ∀ a ∈ s, a = 1) :
    ∃! ψ : D →* A, ψ.comp π = ρ := by
  apply descend_of_kernel π ρ hπ
  intro g hg
  let b : K := ⟨ρ g, hK g hg⟩
  obtain ⟨a, ha, hba⟩ := majority_translate s hs b
  have h1 := h (b * a) hba
  rw [h a ha, mul_one] at h1
  exact congrArg (fun x : K => (x : A)) h1

end Majority

section Multiplicities

variable {D I : Type*} [Group D] [Fintype D]

/-- Finite orthogonality for two distinct scalar characters. -/
theorem distinct_character_sum (χ ψ : D →* ℂ) (hne : χ ≠ ψ) :
    (∑ x : D, χ x * ψ (x⁻¹)) = 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ψ g := by
    by_contra! h
    exact hne (MonoidHom.ext h)
  let f : D → ℂ := fun x => χ x * ψ (x⁻¹)
  have hshift : (∑ x : D, f (g * x)) = ∑ x : D, f x :=
    Equiv.sum_comp (Equiv.mulLeft g) f
  have hmul : χ g * ψ (g⁻¹) ≠ 1 := by
    intro he
    apply hg
    calc
      χ g = χ g * (ψ (g⁻¹) * ψ g) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = ψ g := by rw [← mul_assoc, he, one_mul]
  have hz : (χ g * ψ (g⁻¹) - 1) * (∑ x : D, f x) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Eq.trans ?_ hshift
    apply Finset.sum_congr rfl
    intro x _
    dsimp [f]
    rw [map_mul, mul_inv_rev, map_mul]
    ring
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmul)

variable [Fintype I]

/-- Extract one coefficient of a linear combination of distinct characters. -/
theorem recover_character_coefficient (χ : I → D →* ℂ) (hinj : Function.Injective χ)
    (a : I → ℂ) (i : I) :
    (∑ x : D, (∑ j : I, a j * χ j x) * χ i (x⁻¹)) =
      a i * (Fintype.card D : ℂ) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · have hdiag (x : D) : a i * χ i x * χ i (x⁻¹) = a i := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    simp_rw [hdiag]
    simp [mul_comm]
  · intro j _ hj
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, distinct_character_sum (χ j) (χ i) (hinj.ne hj), mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The first logarithmic coefficients determine the signed exponents
after grouping equal characters. The trace identity is required on D. -/
theorem powered_multiplicity (χ : I → D →* ℂ) (hinj : Function.Injective χ)
    (k : ℕ) (e : I → ℤ) (m : I → ℕ)
    (htrace : ∀ x : D, (∑ i : I, (e i : ℂ) * χ i x) =
      (k : ℂ) * ∑ i : I, (m i : ℂ) * χ i x) :
    ∀ i : I, e i = (k : ℤ) * (m i : ℤ) := by
  intro i
  have hnat : Fintype.card D ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  have hc : (Fintype.card D : ℂ) ≠ 0 := by
    exact_mod_cast hnat
  have he : (e i : ℂ) = (k : ℂ) * (m i : ℂ) := by
    apply mul_right_cancel₀ hc
    calc
      (e i : ℂ) * (Fintype.card D : ℂ) =
          ∑ x : D, (∑ j : I, (e j : ℂ) * χ j x) * χ i (x⁻¹) :=
        (recover_character_coefficient χ hinj (fun j => (e j : ℂ)) i).symm
      _ = (k : ℂ) * (∑ x : D, (∑ j : I, (m j : ℂ) * χ j x) * χ i (x⁻¹)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [htrace, mul_assoc]
      _ = (k : ℂ) * (m i : ℂ) * (Fintype.card D : ℂ) := by
        rw [recover_character_coefficient χ hinj (fun j => (m j : ℂ)) i, mul_assoc]
  have he' : (e i : ℂ) = (((k : ℤ) * (m i : ℤ) : ℤ) : ℂ) := by
    push_cast
    exact he
  exact_mod_cast he'

theorem powered_divisibility (χ : I → D →* ℂ) (hinj : Function.Injective χ)
    (k : ℕ) (e : I → ℤ) (m : I → ℕ)
    (htrace : ∀ x : D, (∑ i : I, (e i : ℂ) * χ i x) =
      (k : ℂ) * ∑ i : I, (m i : ℂ) * χ i x) :
    ∀ i : I, (k : ℤ) ∣ e i ∧ 0 ≤ e i := by
  intro i
  have hi := powered_multiplicity χ hinj k e m htrace i
  refine ⟨⟨(m i : ℤ), hi⟩, ?_⟩
  rw [hi]
  positivity

end Multiplicities

end UniversalRHTransfer
