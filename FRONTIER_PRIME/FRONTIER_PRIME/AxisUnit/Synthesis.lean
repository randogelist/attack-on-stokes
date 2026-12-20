import FRONTIER_PRIME.AxisUnit.Series
import FRONTIER_PRIME.AxisUnit.PrimeRead
import FRONTIER_PRIME.AxisUnit.PrimeMoment
import FRONTIER_PRIME.AxisUnit.ZeroRead
import FRONTIER_PRIME.AxisUnit.ZeroMoment
import FRONTIER_PRIME.AxisUnit.ZeroEnvelope

/-! Add the zero and prime profiles before identifying the compact moments.
The remaining two zero sums are real parts and converge separately. -/

noncomputable section
namespace FrontierPrime.AU
open TheEndOfRH UC
set_option autoImplicit false
variable {m n : ℕ} {F : DedekindContinuation (ES.KField m n)}

private theorem prime_dominated (hm : 2 ≤ m) (hn : 1 ≤ n) (p : ℕ × ℕ)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |primeProfile m n p t| ≤ primeSample m n 1 p := by
  rcases p with ⟨q,l⟩
  by_cases hq : q.Prime
  · have ha : 1 ≤ normPower m n (q,l) := hq.pos.trans_le (normPower_ge hm hn hq l)
    rw [primeProfile, abs_mul, abs_of_nonneg (weight_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (ramp_bound ha ht) (weight_nonneg _ _ _)
  · simp [primeProfile, primeSample, weight, hq]

def sampledAxis (m n k : ℕ) : ℝ :=
  axis (rCount m n) (cCount m n) (k+2) (ES.logDiscK m n)

theorem synthesis (hm : 2 ≤ m) (hn : 1 ≤ n) (h : AxisIdentity F) :
    ∃ (G : ℝ → ℝ) (a b : ℝ), ContinuousOn G (Set.Icc 0 1) ∧
      (∀ k, scale k * moment k G =
        sampledAxis m n k + (s k + 1) * a + s k * b) ∧
      ∀ v, 2 ≤ v → HasSum (fun i : ZeroIndex F => (kernel v (zeroValue F i)).re)
        (readout v G - psi m n v) := by
  let z := zeroValue F
  let Z : ℝ → ℝ := fun t => ∑' i : ZeroIndex F, zeroProfile (z i) t
  let P : ℝ → ℝ := fun t => ∑' p, primeProfile m n p t
  obtain ⟨henv,ha,hb⟩ := zero_envelope h
  obtain ⟨cz,mz,rz⟩ := profile_sum (fun i => zeroProfile (z i)) henv
    (fun i => (zero_cont i.1.property.1).continuousOn)
    (fun i _ ht => zero_bound i.1.property.1 ht)
  obtain ⟨E₁,he₁,_⟩ := h 1 le_rfl
  have cp₀ (p : ℕ × ℕ) : ContinuousOn (primeProfile m n p) (Set.Icc 0 1) := by
    unfold primeProfile ramp
    fun_prop
  obtain ⟨cp,mp,rp⟩ := profile_sum (primeProfile m n)
    (sample_sum hm hn le_rfl he₁).summable cp₀ (prime_dominated hm hn)
  let a := ∑' i : ZeroIndex F, (1 / z i).re
  let b := ∑' i : ZeroIndex F, (1 / (z i + 1)).re
  refine ⟨fun t => Z t + P t, a, -b, cz.add cp, ?_, ?_⟩
  · intro k
    obtain ⟨E,he,hp⟩ := h (k+2) (by omega)
    have hZ : scale k * moment k Z =
        sampledAxis m n k - E + (s k + 1) * a - s k * b := by
      apply (mz k).unique
      refine ((hp.add (ha.hasSum.mul_left (s k + 1))).sub
        (hb.hasSum.mul_left (s k))).congr_fun ?_
      intro i
      exact zero_moment k i.1.property.1
    have hP : scale k * moment k P = E := by
      apply (mp k).unique
      exact (sample_sum hm hn (by omega : 1 ≤ k+2) he).congr_fun (prime_moment hm hn k)
    rw [moment_add (P := Z) (Q := P) k cz cp, mul_add, hZ, hP]
    ring
  · intro v hv
    have hP : readout v P = psi m n v := (rp v hv).unique (prime_read_sum hm hn hv)
    rw [read_add, hP, add_sub_cancel_right]
    exact (rz v hv).congr_fun (fun i => (zero_read v hv i.1.property.1).symm)

end FrontierPrime.AU
end
