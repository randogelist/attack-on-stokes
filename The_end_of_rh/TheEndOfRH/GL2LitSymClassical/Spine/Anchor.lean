import TheEndOfRH.GL2LitSym.main
import TheEndOfRH.GL2AdjointMismatch.Spine.Hecke

/-!
A tempered spherical place after any finite deletion.

We need the mass and the first self-pair trace mean of one system.
The native tail estimate removes higher powers and higher residue degrees.
No isobaric multiplicity, pair eligibility or density hypothesis occurs.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic GL2Mismatch Filter
open scoped Topology NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- The two simple-pole Abel means, with the same arbitrary finite deletions.
The second row is the trace of the self-pair at every good prime power. -/
def AbelSelfPair (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (π : CuspTwo K) (S : Finset (PrimePlace K)), (representative π).bad ⊆ S →
    Mean (𝓝[>] (1 : ℝ)) (dirichletWeights S) (fun _ => 1) 1 ∧
    Mean (𝓝[>] (1 : ℝ)) (dirichletWeights S) (traceRow π S) 1

/-- Only the small-trace direction of the spherical classification is used. -/
def SphericalTempered (D : Parameters K) : Prop :=
  ∀ (π : CuspTwo K) (w : PrimePlace K), w ∉ (representative π).bad →
    ‖hecke π w‖ < 2 → D.theta π (.inl w) = 0

def TemperedPrimes (D : Parameters K) : Prop :=
  ∀ (π : CuspTwo K) (E : Finset (PrimePlace K)),
    ∃ w, w ∉ E ∧ D.theta π (.inl w) = 0

/-- If every degree-one first power had norm at least two, its contribution
would be at least four times the retained mass. All discarded traces are
nonnegative, and the discarded mass tends to zero. -/
theorem AbelSelfPair.small_prime (means : AbelSelfPair K) (π : CuspTwo K)
    (S : Finset (PrimePlace K)) (hS : (representative π).bad ⊆ S) :
    ∃ w : Good S, (q w.val).Prime ∧ ‖hecke π w.val‖ < 2 := by
  by_contra hn
  obtain ⟨⟨m, hm, tm⟩, ⟨f, hf, tf⟩⟩ := means π S hS
  let d (s : ℝ) := ∑' i : Row S, if Discard S i then dirichletWeights S s i else 0
  have td : Tendsto d (𝓝[>] (1 : ℝ)) (𝓝 0) := dirichlet_discard S
  have hle : ∀ᶠ s in 𝓝[>] (1 : ℝ), 4 * m s ≤ f s + 4 * d s := by
    filter_upwards [hm, hf, abel_nonneg (GL2Mismatch.size S) (power S)] with s h₁ h₂ hw
    have hw' : ∀ i, 0 ≤ dirichletWeights S s i := hw
    have h₀ : HasSum (dirichletWeights S s) (m s) := by
      simpa only [mul_one] using h₁
    have hs : Summable (fun i : Row S => if Discard S i then dirichletWeights S s i else 0) := by
      refine Summable.of_nonneg_of_le ?_ ?_ h₀.summable
      · intro i
        split
        · exact hw' i
        · exact le_rfl
      · intro i
        split
        · exact le_rfl
        · exact hw' i
    refine hasSum_le ?_ (h₀.mul_left 4) (h₂.add (hs.hasSum.mul_left 4))
    intro i
    by_cases hi : Discard S i
    · simp only [if_pos hi]
      have htrace : 0 ≤ traceRow π S i := tensor_nonneg _ _
      exact le_add_of_nonneg_left (mul_nonneg (hw' i) htrace)
    · have hfirst : i.2 = 0 ∧ (q i.1.val).Prime := Classical.byContradiction hi
      have ha : 2 ≤ ‖hecke π i.1.val‖ :=
        le_of_not_gt fun h => hn ⟨i.1, hfirst.2, h⟩
      have htrace : 4 ≤ traceRow π S i := by
        have hi' : i = (i.1, 0) := Prod.ext rfl hfirst.1
        have he : traceRow π S i = ‖hecke π i.1.val‖ ^ 2 :=
          (congrArg (traceRow π S) hi').trans (traceRow_one π S i.1)
        rw [he]
        linarith only [ha, sq_nonneg (‖hecke π i.1.val‖ - 2)]
      simp only [if_neg hi, mul_zero, add_zero]
      rw [mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left htrace (hw' i)
  have he := le_of_tendsto_of_tendsto (tm.const_mul (4 : ℝ))
    (tf.add (td.const_mul (4 : ℝ))) hle
  norm_num at he

theorem temperedPrimes_of_abel {D : Parameters K}
    (means : AbelSelfPair K) (hs : SphericalTempered D) : TemperedPrimes D := by
  intro π E
  obtain ⟨w, _, ha⟩ := means.small_prime π ((representative π).bad ∪ E)
    (fun _ h => Finset.mem_union.mpr (Or.inl h))
  have h₁ : w.val ∉ (representative π).bad :=
    fun h => w.property (Finset.mem_union.mpr (Or.inl h))
  have h₂ : w.val ∉ E := fun h => w.property (Finset.mem_union.mpr (Or.inr h))
  exact ⟨w.val, h₂, hs π w.val h₁ ha⟩

theorem TemperedPrimes.frequently {D : Parameters K} (h : TemperedPrimes D)
    (π : CuspTwo K) :
    ∃ᶠ w in (Filter.cofinite : Filter (PrimePlace K)), D.theta π (.inl w) = 0 := by
  apply Filter.frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨w, hw, hθ⟩ := h π hfin.toFinset
  exact hw (hfin.mem_toFinset.mpr hθ)

end R07GL2.LitSym
end
