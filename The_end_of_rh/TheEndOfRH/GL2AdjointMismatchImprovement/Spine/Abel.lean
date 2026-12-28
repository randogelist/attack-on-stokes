import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Transport

/-!
# Regularity from positivity, total mass and fixed-coordinate decay

The maps below act on all real sequences. In particular these hypotheses
apply to positive finite sums without any boundedness hypothesis on the input.
-/

set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology

structure AbelKernel {α : Type*} (l : Filter α) where
  K : α → (ℕ → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ᶠ z in l, Monotone (K z)
  mass : Tendsto (fun z => K z (fun _ => 1)) l (𝓝 1)
  single : ∀ n : ℕ, Tendsto (fun z => K z (fun k => if k = n then 1 else 0)) l (𝓝 0)

namespace AbelKernel
variable {α : Type*} {l : Filter α}

def applyTo (A : AbelKernel l) (g : ℝ → ℝ) (z : α) : ℝ :=
  A.K z (fun n => g n)

/-- Keep the first N terms and replace the tail by a scalar. -/
private def fixedTail (g : ℕ → ℝ) (b : ℝ) (N n : ℕ) : ℝ :=
  if n < N then g n else b

private theorem fixedTail_zero (g : ℕ → ℝ) (b : ℝ) :
    fixedTail g b 0 = b • (fun _ : ℕ => (1 : ℝ)) := by
  funext n
  simp [fixedTail, smul_eq_mul]

private theorem fixedTail_succ (g : ℕ → ℝ) (b : ℝ) (N : ℕ) :
    fixedTail g b N.succ =
      fixedTail g b N + (g N - b) • (fun n : ℕ => if n = N then (1 : ℝ) else 0) := by
  funext n
  by_cases hn : n = N
  · subst n
    simp [fixedTail, smul_eq_mul] <;> ring
  · have hlt : n < N.succ ↔ n < N := by omega
    simp only [fixedTail, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlt,
      if_neg hn, mul_zero, add_zero]

private theorem tendsto_fixedTail (A : AbelKernel l) (g : ℕ → ℝ) (b : ℝ) (N : ℕ) :
    Tendsto (fun z => A.K z (fixedTail g b N)) l (𝓝 b) := by
  induction N with
  | zero =>
    have hb : Tendsto (fun _ : α => b) l (𝓝 b) := tendsto_const_nhds
    simp only [fixedTail_zero, map_smul, smul_eq_mul]
    simpa only [mul_one] using hb.mul A.mass
  | succ N ih =>
    have hb : Tendsto (fun _ : α => g N - b) l (𝓝 (g N - b)) := tendsto_const_nhds
    simp only [fixedTail_succ, map_add, map_smul, smul_eq_mul]
    simpa only [mul_zero, add_zero] using ih.add (hb.mul (A.single N))

/-- Lower and upper comparisons are exact on the same initial segment.
Their tails can be chosen arbitrarily close to the given limit. -/
theorem regular (A : AbelKernel l) : Regular l A.applyTo := by
  constructor
  · intro u v huv
    filter_upwards [A.mono] with z hz
    exact hz (show (fun n : ℕ => u n) ≤ (fun n : ℕ => v n) from fun n => huv n)
  · intro u c hu
    let g : ℕ → ℝ := fun n => u n
    have hg : Tendsto g atTop (𝓝 c) := hu.comp tendsto_natCast_atTop_atTop
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨b, hab, hbc⟩ := exists_between ha
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hg).1 b hbc)
      have hlo : fixedTail g b N ≤ g := by
        intro n
        unfold fixedTail
        split
        · exact le_rfl
        · rename_i hn
          exact (hN n (not_lt.mp hn)).le
      have hlim := tendsto_fixedTail A g b N
      filter_upwards [A.mono, (tendsto_order.1 hlim).1 a hab] with z hz hlow
      exact lt_of_lt_of_le hlow (hz hlo)
    · intro a ha
      obtain ⟨b, hcb, hba⟩ := exists_between ha
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hg).2 b hcb)
      have hhi : g ≤ fixedTail g b N := by
        intro n
        unfold fixedTail
        split
        · exact le_rfl
        · rename_i hn
          exact (hN n (not_lt.mp hn)).le
      have hlim := tendsto_fixedTail A g b N
      filter_upwards [A.mono, (tendsto_order.1 hlim).2 a hba] with z hz hhigh
      exact lt_of_le_of_lt (hz hhi) hhigh

end AbelKernel
end GL2Improvement
end
