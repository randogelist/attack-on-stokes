import HilbertXII.Reductions.Spine.Abelian

/-! BX123–124. Moving absolute mean errors suffice for the ordinary
value. No analytic continuation is inferred from this error condition. -/

noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet Filter
open scoped Topology Classical

namespace Tables
variable {G : Type*} [CommGroup G] [Fintype G]
  {A : PrimeIndex} {σ : ℕ → G} {w : ℕ → ℂ} {L : G → ℂ}

def error (A : PrimeIndex) (σ : ℕ → G) (w : ℕ → ℂ) (L : G → ℂ) (X : ℕ) : ℝ :=
  ∑ p ∈ A.places X \ A.places (Nat.sqrt X), ‖(w p - L (σ p)) / (A.Q p : ℂ)‖

def twist (φ : G → ℂ) (σ : ℕ → G) (w : ℕ → ℂ) (p : ℕ) := φ (σ p) * w p

def value (φ L : G → ℂ) : ℂ := avg (fun g => φ g * L g)

def probe (g : G) (t : G) : ℂ := if g = t then 1 else 0

theorem error_bound (φ : G → ℂ) (X : ℕ) :
    ‖A.moving (twist φ σ w) X - A.moving ((fun g => φ g * L g) ∘ σ) X‖ ≤
      (∑ g, ‖φ g‖) * error A σ w L X := by
  unfold PrimeIndex.moving error
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hp : ‖φ (σ p)‖ ≤ ∑ g, ‖φ g‖ :=
    Finset.single_le_sum (f := fun g => ‖φ g‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)
  simp only [twist, Function.comp_apply, ← sub_div, ← mul_sub, mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

theorem twisted_moving (law : A.PrimeLaw σ)
    (he : Tendsto (error A σ w L) atTop (𝓝 0)) (φ : G → ℂ) :
    Tendsto (A.moving (twist φ σ w)) atTop (𝓝 (value φ L * logTwo)) := by
  let f := fun g => φ g * L g
  have ht := law.moving_mean f (abelian_invariant f)
  have hz : Tendsto (fun X => A.moving (twist φ σ w) X - A.moving (f ∘ σ) X)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu := he.const_mul (∑ g, ‖φ g‖)
    rw [mul_zero] at hu
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun X => error_bound (A := A) (σ := σ) (w := w) (L := L) φ X) hu
  have hh := hz.add ht
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

theorem ordinary_value (law : A.PrimeLaw σ)
    (hb : HasSum dyadic logTwo⁻¹) (he : Tendsto (error A σ w L) atTop (𝓝 0))
    (φ : G → ℂ) :
    Tendsto (A.ordinary dyadic (twist φ σ w)) atTop (𝓝 (value φ L)) := by
  have hz : Summable (fun p => (twist φ σ w p - twist φ σ w p) / (A.Q p : ℂ)) := by
    simp
  have ht := A.ordinary_limit hb (twisted_moving law he φ) hz
  rwa [mul_comm (value φ L) logTwo, inv_mul_cancel_left₀ logTwo_ne] at ht

theorem recover (L : G → ℂ) (g : G) :
    (Fintype.card G : ℂ) * value (probe g) L = L g := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold value avg
  rw [mul_inv_cancel_left₀ hn]
  simp [probe, ite_mul]

theorem unique (law : A.PrimeLaw σ) (hb : HasSum dyadic logTwo⁻¹)
    {B : G → ℂ} (hL : Tendsto (error A σ w L) atTop (𝓝 0))
    (hB : Tendsto (error A σ w B) atTop (𝓝 0)) : L = B := by
  funext g
  have hv := tendsto_nhds_unique (ordinary_value law hb hL (probe g))
    (ordinary_value law hb hB (probe g))
  exact (recover L g).symm.trans ((congrArg (fun z => (Fintype.card G : ℂ) * z) hv).trans
    (recover B g))

variable {K : Type*} [Field K] [Algebra K ℂ]

theorem value_mem (F : IntermediateField K ℂ) {φ : G → ℂ}
    (hφ : ∀ g, φ g ∈ F) (hL : ∀ g, L g ∈ F) : value φ L ∈ F := by
  have hn : (Fintype.card G : ℂ) ∈ F := F.natCast_mem _
  apply F.mul_mem (F.inv_mem hn)
  apply F.sum_mem
  intro g _
  exact F.mul_mem (hφ g) (hL g)

theorem probe_field (K : Type*) [Field K] [Algebra K ℂ] (L : G → ℂ) :
    IntermediateField.adjoin K (Set.range (fun g => value (probe g) L)) =
      IntermediateField.adjoin K (Set.range L) := by
  let F := IntermediateField.adjoin K (Set.range L)
  let B := IntermediateField.adjoin K (Set.range (fun g => value (probe g) L))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨g, rfl⟩
    refine value_mem F ?_ ?_
    · intro t
      by_cases h : g = t <;> simp [probe, h]
    · intro t
      exact IntermediateField.subset_adjoin K (Set.range L) ⟨t, rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨g, rfl⟩
    have hv : value (probe g) L ∈ B :=
      IntermediateField.subset_adjoin K (Set.range (fun t => value (probe t) L)) ⟨g, rfl⟩
    rw [← recover L g]
    exact B.mul_mem (B.natCast_mem _) hv

end Tables
end HilbertXII.Reductions
end
