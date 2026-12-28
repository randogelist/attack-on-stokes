import HilbertXII.Dirichlet.Spine.Modes

/-! BX117. A common residue marker separates the summands in a Fourier block. -/

noncomputable section
namespace HilbertXII.Reductions

open HilbertXII.Dirichlet
open scoped Classical

variable {Δ J R κ : Type*} [CommRing R] [Field κ]

/-- Geometric progression in (195). The correction term vanishes at all
the selected places. Only the matching place sends the ratio to one. -/
theorem geometric_marker (red : Δ → R →+* κ) (z err : Δ → R) (D : R) (n : ℕ)
    (hn : (n : κ) ≠ 0) (hD : ∀ d, red d D ≠ 0)
    (herr : ∀ d e, red d (err e) = 0)
    (hp : ∀ d e, (red d (z e)) ^ n = 1)
    (hmatch : ∀ d e, red d (z e) = 1 ↔ d = e) (d e : Δ) :
    red d (D * ((∑ j ∈ Finset.range n, z e ^ j) + err e)) ≠ 0 ↔ d = e := by
  rw [map_mul, map_add, herr, add_zero, map_sum]
  simp only [map_pow]
  by_cases h : d = e
  · have hsum : (∑ j ∈ Finset.range n, red d (z e) ^ j) = (n : κ) := by
      simp [(hmatch d e).mpr h]
    rw [hsum]
    exact iff_of_true (mul_ne_zero (hD d) hn) h
  · have hne := mt (hmatch d e).mp h
    have hz := geom_sum_mul (red d (z e)) n
    rw [hp, sub_self] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne), mul_zero]
    simp [h]

variable [Fintype Δ] [CommGroup J] [Fintype J]

/-- A nonempty sub-sum survives reduction at any one of its indices. -/
theorem marked_sum_ne_zero (red : Δ → R →+* κ) (m u : Δ → R)
    (hm : ∀ d e, red d (m e) ≠ 0 ↔ d = e) (hu : ∀ d, red d (u d) ≠ 0)
    (p : Δ → Prop) (hp : ∃ d, p d) :
    (∑ e, if p e then m e * u e else 0) ≠ 0 := by
  obtain ⟨d, hd⟩ := hp
  intro hz
  have he := congrArg (red d) hz
  rw [map_zero, map_sum, Finset.sum_eq_single d] at he
  · rw [if_pos hd, map_mul] at he
    exact mul_ne_zero ((hm d d).mpr rfl) (hu d) he
  · intro e _ hne
    have he' : red d (m e) = 0 := by
      by_contra h
      exact hne ((hm d e).mp h).symm
    split_ifs <;> simp [he']
  · simp

/-- Arbitrary seeds, without the marker, still have support contained
in the set of blocks with a matching restricted character. -/
theorem block_support_upper (η : Δ → J →* ℂˣ) (z : Δ → ℂ)
    (h : (∑ d, (∑ j, (η d j : ℂ)) * z d) ≠ 0) : ∃ d, η d = 1 := by
  by_contra! hne
  apply h
  refine Finset.sum_eq_zero fun d _ => ?_
  have hz : (∑ j, (η d j : ℂ)) = 0 := by
    simpa [mode] using mode_const (hne d) (1 : ℂ)
  rw [hz, zero_mul]

/-- Character orthogonality followed by diagonal reduction. -/
theorem marked_block_iff (ι : R →+* ℂ) (hι : Function.Injective ι)
    (red : Δ → R →+* κ) (m u : Δ → R)
    (hm : ∀ d e, red d (m e) ≠ 0 ↔ d = e) (hu : ∀ d, red d (u d) ≠ 0)
    (η : Δ → J →* ℂˣ) :
    (∑ d, (∑ j, (η d j : ℂ)) * ι (m d * u d)) ≠ 0 ↔ ∃ d, η d = 1 := by
  refine ⟨block_support_upper η _, fun hex => ?_⟩
  have hsum : (∑ d, (∑ j, (η d j : ℂ)) * ι (m d * u d)) =
      (Fintype.card J : ℂ) * ι (∑ d, @ite R (η d = 1) (Classical.propDecidable _)
        (m d * u d) 0) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : η d = 1
    · simp [h]
    · have hz : (∑ j, (η d j : ℂ)) = 0 := by
        simpa [mode] using mode_const h (1 : ℂ)
      rw [hz, if_neg h, map_zero, mul_zero, zero_mul]
  rw [hsum]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ?_
  intro h
  exact marked_sum_ne_zero red m u hm hu (fun d => η d = 1) hex
    (hι (h.trans (map_zero ι).symm))

variable {l : ℕ} {G Ω : Type*} [CommGroup G] [Fintype G]

/-- Arithmetic attachment for (194). The trace is indexed by a lift of each
cyclotomic automorphism and the elements of J. The label test is a statement
about characters alone. The ring R may be localized at the places over p. -/
structure MarkerData (U : Fin l → G → ℂ) (label : (G →* ℂˣ) → Ω)
    (seed : Fin l → Ω) (Δ J R κ : Type*) [Fintype Δ] [CommGroup J] [Fintype J]
    [CommRing R] [Field κ] where
  ι : R →+* ℂ
  injective : Function.Injective ι
  red : Δ → R →+* κ
  mark : Δ → R
  diagonal : ∀ d e, red d (mark e) ≠ 0 ↔ d = e
  b : Fin l → Δ → R
  b_unit : ∀ i d, red d (b i d) ≠ 0
  lift : Δ → G
  incl : J →* G
  phase : Fin l → Δ → J →* ℂˣ
  root : (G →* ℂˣ) → Δ → R
  root_val : ∀ χ d, ι (root χ d) = (χ (lift d) : ℂ)
  root_unit : ∀ χ d, red d (root χ d) ≠ 0
  scale : ℂ
  scale_ne : scale ≠ 0
  fiber : ∀ i g, scale * U i g =
    ∑ d, ∑ j, if lift d * incl j = g then
      (phase i d j : ℂ) * ι (mark d * b i d) else 0
  orbit : ∀ i (χ : G →* ℂˣ), (∃ d, χ.comp incl * phase i d = 1) ↔ label χ = seed i

namespace MarkerData

variable {U : Fin l → G → ℂ} {label : (G →* ℂˣ) → Ω} {seed : Fin l → Ω}
    (A : MarkerData U label seed Δ J R κ)

/-- The fiber identity before testing the character on J. -/
theorem grouped (i : Fin l) (χ : G →* ℂˣ) :
    A.scale * mode χ (U i) =
      ∑ d, (∑ j, ((χ.comp A.incl * A.phase i d) j : ℂ)) *
        A.ι (A.mark d * (A.root χ d * A.b i d)) := by
  unfold mode
  rw [Finset.mul_sum]
  calc
    _ = ∑ g, ∑ d, ∑ j, if A.lift d * A.incl j = g then
          (χ g : ℂ) * ((A.phase i d j : ℂ) * A.ι (A.mark d * A.b i d)) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_left_comm, A.fiber]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul,
        Units.val_mul, MonoidHom.mul_apply, MonoidHom.comp_apply, A.root_val]
      ring

include A in
/-- BX117. The same residue marker gives exact support in every row. -/
theorem support (i : Fin l) (χ : G →* ℂˣ) :
    mode χ (U i) ≠ 0 ↔ label χ = seed i := by
  have h := marked_block_iff A.ι A.injective A.red A.mark
    (fun d => A.root χ d * A.b i d) A.diagonal
    (fun d => by rw [map_mul]; exact mul_ne_zero (A.root_unit χ d) (A.b_unit i d))
    (fun d => χ.comp A.incl * A.phase i d)
  rw [← A.grouped, A.orbit] at h
  exact (show mode χ (U i) ≠ 0 ↔ A.scale * mode χ (U i) ≠ 0 from
    ⟨mul_ne_zero A.scale_ne, fun hne he => hne (by rw [he, mul_zero])⟩).trans h

end MarkerData
end HilbertXII.Reductions
end
