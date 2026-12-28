import HilbertXII.Spine.Ray
import HilbertXII.Spine.Precision
import HilbertXII.Spine.SuppliedBasis

/-! Common-point identification and trace descent.
This is the theorem with the external factors and prime data supplied.
It does not assert that every ray modulus has been equipped with these inputs. -/

namespace HilbertXII.RayIdentification

/-- Executable rational filter given a finite candidate list and the certified centers. -/
def matchesAt {I : Type*} (pool : Finset I) (ε : ℚ) (c : I → ℚ) (q : ℚ) : Finset I :=
  pool.filter fun b => |q - c b| < 3 * ε

theorem matchesAt_singleton {I : Type*} {x : I → ℝ} {ε : ℚ} {c : I → ℚ}
    (w : Windows x ε c) (pool : Finset I) {a : I} (ha : a ∈ pool)
    {y : ℝ} {q : ℚ} (hy : |y - x a| ≤ (ε : ℝ))
    (hq : |(q : ℝ) - y| < (ε : ℝ) / 2) :
    matchesAt pool ε c q = {a} := by
  ext b
  rw [matchesAt, Finset.mem_filter, Finset.mem_singleton, w.rational_decode hy hq]
  exact ⟨And.right, fun he => ⟨he.symm ▸ ha, he⟩⟩

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [FiniteDimensional K F] [IsAbelianGalois K F]

/-- The arithmetic output is a relative trace, independent of the analytic family. -/
def descended (E : IntermediateField K F) : F :=
  algebraMap E F (Algebra.trace E F (rayNormal K F))

/-- The trace, the actual field equality and the entire normal orbit. -/
def Realizes (E : IntermediateField K F) : Prop :=
  IntermediateField.adjoin K ({descended E} : Set F) = E ∧
  Algebra.trace K E (Algebra.trace E F (rayNormal K F)) = 1 ∧
  ∃ b : Module.Basis (E ≃ₐ[K] E) K E,
    ∀ σ : E ≃ₐ[K] E, b σ = σ (Algebra.trace E F (rayNormal K F))

theorem realizes_all (E : IntermediateField K F) : Realizes E :=
  ⟨trace_normalBasis_adjoin E, rayTrace_trace E, rayTraceBasis E, rayTraceBasis_apply E⟩

theorem descended_eq_sum (E : IntermediateField K F) :
    descended E = ∑ σ : F ≃ₐ[E] F, σ (rayNormal K F) :=
  trace_eq_sum_automorphisms _

/-- Finiteness of the dual is available independently of any enumeration. -/
def rayCharFintype (K F : Type*) [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [IsAbelianGalois K F] : Fintype (RayChar K F) :=
  Fintype.ofFinite _

variable {H V : Type*} [Group H] [Fintype H] [Fintype (RayChar K F)]

/-- In the ray application, s is the number of archimedean places and k is
the degree of the base. Both are arbitrary natural numbers in the proof.
No effectiveness of the eventual cutoff N is asserted. -/
theorem near_zero_trace_of_rayData (D : RayData K F H V) (s k : ℕ) :
    Function.Bijective (rayField (K := K) (F := F)) ∧
    Algebra.trace K F (rayNormal K F) = 1 ∧
    LinearIndependent K (fun σ : F ≃ₐ[K] F => σ (rayNormal K F)) ∧
    ∃ N : ℕ, k < N ∧ ∀ n ≥ N, ∃ ε : ℚ, ∃ c : Subgroup (RayChar K F) → ℚ,
      Windows (D.family.sample s n) ε c ∧
      ∀ (A : Subgroup (RayChar K F)) (y : ℝ),
        |y - D.family.sample s n A| ≤ (ε : ℝ) →
        (∀ B, |y - (c B : ℝ)| ≤ 2 * (ε : ℝ) ↔ B = A) ∧
        (∀ q : ℚ, |(q : ℝ) - y| < (ε : ℝ) / 2 →
          ∀ B, |q - c B| < 3 * ε ↔ B = A) ∧
        (∀ B, |y - (c B : ℝ)| ≤ 2 * (ε : ℝ) →
          IntermediateField.adjoin K ({descended (rayField B)} : Set F) = rayField A) ∧
        Realizes (rayField A) := by
  obtain ⟨N, hN, hw⟩ := D.family.common_windows s k
  refine ⟨rayField_bijective K F, rayNormal_trace K F, rayNormal_linearIndependent K F,
    N, hN, ?_⟩
  intro n hn
  obtain ⟨ε, c, w⟩ := hw n hn
  refine ⟨ε, c, w, ?_⟩
  intro A y hy
  refine ⟨fun B => w.decode hy, fun q hq B => w.rational_decode hy hq, ?_,
    realizes_all (rayField A)⟩
  intro B hB
  have he : B = A := (w.decode hy).mp hB
  subst B
  exact (realizes_all (rayField A)).1

end
end HilbertXII.RayIdentification
