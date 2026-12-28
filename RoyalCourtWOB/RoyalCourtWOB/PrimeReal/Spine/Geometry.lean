import RoyalCourtWOB.PrimeReal.Spine.Separation

/-! Compactness and the quantitative prefix covers for BX32. -/
namespace RoyalCourtWOB.PrimeReal

noncomputable section
set_option autoImplicit false
open scoped Classical

variable {b : ℕ → ℚ}

def bitsOf (a : Vertex) : Set ℕ := {i | a i = true}

theorem bitsOf_inj : Function.Injective bitsOf := by
  intro a c h
  funext n
  have hn : a n = true ↔ c n = true := Set.ext_iff.mp h n
  cases h₁ : a n <;> cases h₂ : c n <;> simp [h₁,h₂] at hn ⊢

theorem MarkerGap.continuous (h : MarkerGap b) :
    Continuous (fun x : Vertex => z b (bitsOf x)) := by
  let f : ℕ → Vertex → ℝ := fun i x => (digit (bitsOf x) i : ℝ) * (b i : ℝ)
  have hc : ∀ i, Continuous (f i) := by
    intro i
    let g : Bool → ℝ := fun d => if d = true then (b i : ℝ) else 0
    have hg : Continuous g := continuous_of_discreteTopology
    have he : f i = g ∘ (fun x : Vertex => x i) := by
      funext x
      by_cases hx : x i = true <;> simp [f, g, bitsOf, digit, hx]
    rw [he]
    exact hg.comp (continuous_apply i)
  apply continuous_tsum hc h.summable
  intro i x
  have hp := (h.pos_real i).le
  by_cases hx : i ∈ bitsOf x <;> simp [f, digit, hx, Real.norm_eq_abs, abs_of_nonneg hp, hp]

theorem BX32_compact (h : MarkerGap b) :
    IsCompact (Set.range (z b)) ∧
      Topology.IsClosedEmbedding (fun x : Vertex => z b (bitsOf x)) := by
  have he : Set.range (z b) = Set.range (fun x : Vertex => z b (bitsOf x)) := by
    ext x
    constructor
    · rintro ⟨A,rfl⟩
      refine ⟨fun i => decide (i ∈ A), congrArg (z b) ?_⟩
      ext i
      simp [bitsOf]
    · rintro ⟨a,rfl⟩
      exact ⟨bitsOf a,rfl⟩
  constructor
  · rw [he]
    exact isCompact_range h.continuous
  · exact h.continuous.isClosedEmbedding (fun _ _ heq => bitsOf_inj ((BX32 h).1 heq))

theorem fast_step (h : MarkerGap b) (hs : Fast b (commonDen b)) (n : ℕ) :
    (2 : ℝ)^(n+4) * (b (n+1) : ℝ) ≤ (b n : ℝ) := by
  obtain ⟨hl,hd⟩ := commonDen_clears b n
  obtain ⟨k,hk⟩ := hd n le_rfl
  have hp : (0 : ℝ) < commonDen b n := by exact_mod_cast hl
  have hkpos : (0 : ℝ) < k := by rw [← hk]; exact mul_pos hp (h.pos_real n)
  have hki : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  apply le_of_mul_le_mul_left _ hp
  rw [hk]
  refine le_trans ?_ hk1
  linarith only [hs n]

/-- Each prefix of length n+1 has diameter at most b_n/3. The widths
decrease faster than every fixed exponential in the prefix length. -/
theorem BX32_shrink (h : MarkerGap b) (hs : Fast b (commonDen b)) (k m : ℕ) :
    ((2 : ℝ)^k)^m * (b (k+m) : ℝ) ≤ (b k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : (2 : ℝ)^k ≤ (2 : ℝ)^(k+m+4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hstep := (mul_le_mul_of_nonneg_right hp (h.pos_real (k+m+1)).le).trans
      (fast_step h hs (k+m))
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans ih

end
end RoyalCourtWOB.PrimeReal
