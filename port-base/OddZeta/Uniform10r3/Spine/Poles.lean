import OddZeta.Uniform10r3.Spine.Hankel

/-! Exact summation of a rational pole expansion with integral shifts.
The cancellation conditions apply only to the total coefficient at a given
exponent. No claim is made that individual poles have the same cancellation.
-/
noncomputable section
namespace UniformOddZeta

def reciprocal (s m : ℕ) : ℝ := 1 / ((m : ℝ) + 1) ^ s

def harmonic (s p : ℕ) : ℚ :=
  ∑ m ∈ Finset.range p, 1 / ((m : ℚ) + 1) ^ s

theorem tail_sum (s p : ℕ) (hs : 1 < s) :
    HasSum (fun m => reciprocal s (m + p))
      (OddZeta.zetaR s - (harmonic s p : ℝ)) := by
  have ha : Summable (reciprocal s) := by
    have hh := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hs)
    change Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ s)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hb : (harmonic s p : ℝ) = ∑ m ∈ Finset.range p, reciprocal s m := by
    simp [harmonic, reciprocal]
  rw [hasSum_nat_add_iff p, hb, sub_add_cancel]
  exact ha.hasSum

theorem sum_poles (s : ℕ) (hs : 1 < s) (P : Finset ℕ) (b : ℕ → ℚ) :
    HasSum (fun m => ∑ p ∈ P, (b p : ℝ) * reciprocal s (m + p))
      (((∑ p ∈ P, b p : ℚ) : ℝ) * OddZeta.zetaR s -
        ((∑ p ∈ P, b p * harmonic s p : ℚ) : ℝ)) := by
  have hh : HasSum (fun m => ∑ p ∈ P, (b p : ℝ) * reciprocal s (m + p))
      (∑ p ∈ P, (b p : ℝ) * (OddZeta.zetaR s - (harmonic s p : ℝ))) :=
    hasSum_sum fun p _ => (tail_sum s p hs).mul_left (b p : ℝ)
  simpa only [Rat.cast_sum, Rat.cast_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul] using hh

/-- Pre-summation identity for a single monomial. The pole index p is M-j.
Both the simple-pole cancellation and even-order cancellation are recorded
as the vanishing of the total coefficient away from the target indices. -/
def PoleIdentity (r t e : ℕ) : Prop :=
  ∃ (S P : Finset ℕ) (b : ℕ → ℕ → ℚ),
    Indices r ⊆ S ∧ (∀ s ∈ S, 1 < s) ∧
    (∀ s ∈ S, s ∉ Indices r → ∑ p ∈ P, b s p = 0) ∧
    ∀ m : ℕ, iteratedDeriv (r - 1) (fun x : ℝ => weight r t x * (x ^ 2) ^ e)
      (↑(M t + 1 + m) : ℝ) / (Nat.factorial (r - 1) : ℝ) =
      ∑ s ∈ S, ∑ p ∈ P, (b s p : ℝ) * reciprocal s (m + p)

theorem form_of_poles {r t e : ℕ} (h : PoleIdentity r t e) :
    IsForm r (moment r t e) := by
  obtain ⟨S, P, b, sub, hs, van, he⟩ := h
  let B := fun s => ∑ p ∈ P, b s p
  let A := fun s => ∑ p ∈ P, b s p * harmonic s p
  have hh : HasSum (fun m : ℕ => ∑ s ∈ S, ∑ p ∈ P,
      (b s p : ℝ) * reciprocal s (m + p))
      (∑ s ∈ S, ((B s : ℝ) * OddZeta.zetaR s - (A s : ℝ))) :=
    hasSum_sum fun s hS => sum_poles s (hs s hS) P (b s)
  have heq : (∑ s ∈ Indices r, (B s : ℝ) * OddZeta.zetaR s) =
      ∑ s ∈ S, (B s : ℝ) * OddZeta.zetaR s := by
    apply Finset.sum_subset sub
    intro s hS hn
    have hz : B s = 0 := van s hS hn
    rw [hz, Rat.cast_zero, zero_mul]
  refine ⟨-(∑ s ∈ S, A s), B, ?_⟩
  unfold moment
  simp_rw [he]
  rw [hh.tsum_eq, Finset.sum_sub_distrib, heq, Rat.cast_neg, Rat.cast_sum]
  abel

end UniformOddZeta
