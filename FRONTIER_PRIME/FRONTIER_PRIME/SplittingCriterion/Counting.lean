import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! Count the distinct squares of the roots of the first binomial.
Each square, paired with a primitive root of unity, gives a distinct
automorphism. Squaring loses at most a factor of two. -/

set_option autoImplicit false

namespace FrontierPrime.SC

private theorem square_image_bound {K : Type} [Field K] [DecidableEq K] (B : Finset K) :
    B.card ≤ 2 * (B.image (fun b => b ^ 2)).card := by
  calc
    _ = ∑ y ∈ B.image (fun b => b ^ 2), (B.filter (fun b => b ^ 2 = y)).card :=
      Finset.card_eq_sum_card_image (fun b : K => b ^ 2) B
    _ ≤ ∑ _y ∈ B.image (fun b => b ^ 2), (2 : ℕ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hsub : B.filter (fun b => b ^ 2 = y) ⊆ Polynomial.nthRootsFinset 2 y := by
        intro b hb
        exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 2) y).mpr
          (Finset.mem_filter.mp hb).2
      refine (Finset.card_le_card hsub).trans ?_
      rw [Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 y)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_comm _ _

theorem card_lower_of_moves {K : Type} [Field K] [NumberField K] {m : ℕ}
    (hm : 0 < m) (a z : K) (hz : IsPrimitiveRoot z m)
    (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits)
    (hprim : ∀ w : K, IsPrimitiveRoot w m → ∃ σ : K ≃ₐ[ℚ] K, σ z = w)
    (hmov : ∀ b : K, b ^ m = 2 →
      ∃ ρ : K ≃ₐ[ℚ] K, ρ z = z ∧ ρ a * a = b ^ 2) :
    m * m.totient ≤ 2 * Nat.card (K ≃ₐ[ℚ] K) := by
  classical
  let B := Polynomial.nthRootsFinset m (2 : K)
  let S := B.image (fun b => b ^ 2)
  let W := primitiveRoots m K
  have hB : B.card = m := by
    have hnd := hz.nthRoots_nodup (by norm_num : (2 : K) ≠ 0)
    unfold B
    rw [Polynomial.nthRootsFinset_def, Multiset.toFinset_card_of_nodup hnd,
      Polynomial.nthRoots, ← hs.natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_C]
  have hW : W.card = m.totient := hz.card_primitiveRoots
  have hS : m ≤ 2 * S.card := by
    calc
      m = B.card := hB.symm
      _ ≤ 2 * S.card := square_image_bound B
  have moves (r : ↥S) : ∃ ρ : K ≃ₐ[ℚ] K, ρ z = z ∧ ρ a * a = (r : K) := by
    obtain ⟨b, hb, hbr⟩ := Finset.mem_image.mp r.property
    obtain ⟨ρ, hρz, hρa⟩ := hmov b ((Polynomial.mem_nthRootsFinset hm _).mp hb)
    exact ⟨ρ, hρz, hρa.trans hbr⟩
  have rotations (w : ↥W) : ∃ σ : K ≃ₐ[ℚ] K, σ z = (w : K) :=
    hprim w (isPrimitiveRoot_of_mem_primitiveRoots w.property)
  choose ρ hρ using moves
  choose σ hσ using rotations
  let f : (↥S × ↥W) → (K ≃ₐ[ℚ] K) := fun p => (ρ p.1).trans (σ p.2)
  have hinj : Function.Injective f := by
    rintro ⟨r, w⟩ ⟨s, v⟩ h
    have hw := congrArg (fun τ : K ≃ₐ[ℚ] K => τ z) h
    change σ w (ρ r z) = σ v (ρ s z) at hw
    rw [(hρ r).1, (hρ s).1, hσ w, hσ v] at hw
    have he : w = v := Subtype.ext hw
    subst v
    have hr := congrArg (fun τ : K ≃ₐ[ℚ] K => τ a) h
    change σ w (ρ r a) = σ w (ρ s a) at hr
    have hrs : r = s := by
      apply Subtype.ext
      rw [← (hρ r).2, ← (hρ s).2, (σ w).injective hr]
    rw [hrs]
  have hcard : S.card * W.card ≤ Nat.card (K ≃ₐ[ℚ] K) := by
    calc
      _ = Nat.card (↥S × ↥W) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      _ ≤ _ := Nat.card_le_card_of_injective f hinj
  calc
    m * m.totient ≤ (2 * S.card) * m.totient := Nat.mul_le_mul_right _ hS
    _ = 2 * (S.card * W.card) := by rw [hW, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left 2 hcard

end FrontierPrime.SC
